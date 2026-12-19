"""Reproduce the exact factors and compare fixed-input stability certificates. Python 3, no dependencies."""
from pathlib import Path
from hashlib import sha256
from itertools import product
from collections import Counter
import argparse, json, subprocess
P=Path(__file__).resolve().parent
OLD=P.parent/'astra-A'
N=(7,7,9)
def original(rank):
    if rank==313:
        f=OLD/'FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json'
        assert sha256(f.read_bytes()).hexdigest()=='3d628b407fbbae4dc43d768b86972fe7025342fc3dbd6e45d110894dcaff4eef'
        s=json.loads(f.read_text());return [s[k] for k in ('u','v','w')]
    if rank!=314:raise ValueError(rank)
    f=OLD/'FMM-A257-native313-ternary-add-only-DAG.json'
    s=json.loads(f.read_text())['schemes'][0]
    assert s['multiplications']==314
    def expand(c):
        n=c['source_inputs']
        d=[(0,)*n]+[tuple(int(i==j) for i in range(n)) for j in range(n)]
        def v(x):return d[x] if x>0 else tuple(-t for t in d[-x])
        for a,b in c['gates_signed_binary_adds']:
            assert 0<abs(a)<len(d) and 0<abs(b)<len(d)
            d.append(tuple(x+y for x,y in zip(v(a),v(b))))
        return [list(v(x)) for x in c['outputs_signed_refs']]
    u,v,w=map(expand,s['stages'])
    return [u,v,[list(t) for t in zip(*w)]]
def reflect(T):
    def tr(rows,n,m):return [[a[j*m+i] for i in range(m) for j in range(n)] for a in rows]
    return [tr(T[0],7,7),tr(T[2],9,7),tr(T[1],7,9)]
def act(T,m):
    h,k,i,j,t=m
    assert t in (1,-1) and i!=j
    p,x=(k+2)%3,(k+1)%3
    if not h:
        for B,C in zip(T[k],T[p]):
            for b in range(N[x]):B[i*N[x]+b]+=t*B[j*N[x]+b]
            for a in range(N[p]):C[a*N[k]+j]-=t*C[a*N[k]+i]
    else:
        sg=next((d for d in (1,-1) if all(a==d*b for a,b in zip(T[k][i],T[k][j]))),None)
        assert sg is not None
        T[x][i]=[a+t*b for a,b in zip(T[x][i],T[x][j])]
        T[p][j]=[a-t*sg*b for a,b in zip(T[p][j],T[p][i])]
def metrics(T):
    def one(f):
        g,h=(f+1)%3,(f+2)%3
        b=[sum(map(abs,s))*sum(map(abs,t)) for s,t in zip(T[g],T[h])]
        v=[sum(abs(y)*x for x,y in zip(b,col)) for col in zip(*T[f])]
        return {'max':max(v),'sum':sum(v),'map':v}
    lens=[sum(x!=0 for x in v) for u in T[:2] for v in u]
    direct=[sum(x!=0 for col in u for x in col) for u in T]
    add=[direct[i]-(len(T[0]) if i<2 else N[0]*N[2]) for i in range(3)]
    def ceil_log(n):return (n-1).bit_length()
    input_depth=[ceil_log(sum(t!=0 for t in u))+ceil_log(sum(t!=0 for t in v)) for u,v in zip(*T[:2])]
    depth=[ceil_log(sum(bool(w) for w in col))+max(d for d,w in zip(input_depth,col) if w) for col in zip(*T[2])]
    return {'growth':one(2),'growth_other_output_max':[one(0)['max'],one(1)['max']],'direct_adds':add,'balanced_tree_depth_prefactor':max(depth),'max_coefficient':max(abs(i) for t in T for r in t for i in r)}
def brent(T):
    D=Counter()
    for a,b,c in zip(*T):
        U,V,W=([(i,x) for i,x in enumerate(z) if x] for z in (a,b,c))
        assert U and V and W
        for (i,u),(j,v),(k,w) in product(U,V,W):D[i,j,k]+=u*v*w
    for i,j,k in product(range(7),range(7),range(9)):D[i*7+j,j*9+k,k*7+i]-=1
    assert not any(D.values()),'tensor mismatch'
    return 49*63*63
def h(T):
    return sha256(json.dumps(T,separators=(',',':')).encode()).hexdigest()
def inp(T):
    return str(len(T[0]))+' '+' '.join(str(x) for m in T for row in m for x in row)+'\n'
def main():
    a=argparse.ArgumentParser()
    a.add_argument('--minsum',action='store_true');a.add_argument('--reflect',action='store_true');a.add_argument('--search',type=int,choices=[313,314]);a.add_argument('--verify',type=Path);a.add_argument('--output',type=Path);a.add_argument('--seed',type=int,default=11);a.add_argument('--div',type=int,default=0);a.add_argument('--ternary',type=int,default=1);a.add_argument('--steps',type=int,default=300)
    z=a.parse_args()
    if z.search:
        T=original(z.search);T=reflect(T) if z.reflect else T;m0=metrics(T); initial=h(T)
        proc=subprocess.run([str(P/'campaign'),str(z.ternary),str(z.steps),str(z.div),str(z.seed),str(int(z.minsum))],input=inp(T),text=True,capture_output=True,check=True)
        moves=[]
        for line in proc.stdout.splitlines():
            h_,k,i,j,t,e,adds=map(int,line.split());m=[h_,k,i,j,t];moves.append(m);act(T,m)
            M=metrics(T);assert M['growth']['max']==e and sum(M['direct_adds'])==adds
        M=metrics(T)
        out={'rank':z.search,'minsum':z.minsum,'reflected':z.reflect,'start_digest':initial,'initial':m0,'moves':moves,'final':M,'end_digest':h(T),'equations':brent(T),'rng_seed':z.seed,'diversification':z.div,'ternary_only':z.ternary}
        if z.output:z.output.write_text(json.dumps(out,indent=2)+'\n')
        print(z.search,len(moves),m0['growth']['max'],M['growth']['max'],sum(M['direct_adds']),M['max_coefficient'])
    else:
        d=json.loads(z.verify.read_text());T=original(d['rank']);T=reflect(T) if d.get('reflected') else T;assert h(T)==d['start_digest'] and metrics(T)==d['initial']
        for m in d['moves']:act(T,m)
        assert metrics(T)==d['final'] and h(T)==d['end_digest'] and brent(T)==d['equations']
        print('verified',d['rank'],d['final']['growth']['max'],d['equations'])
if __name__=='__main__':main()
