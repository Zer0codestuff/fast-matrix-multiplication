"""Find new exact integer rank-313 seeds in the width-five binary archive."""
import argparse,collections,itertools,json,time
from pathlib import Path
import z3
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=45);a=p.parse_args()
t0=time.monotonic();D=json.load(open('FMM-A939-residual-binary-packet-export.json'))
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
K=iter(map(int,Path('FMM-A939-residual-binary-packet-archive.txt').read_text().split()));assert next(K)==len(D)
def support(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def XOR(A):
    a=0
    for b in A:a^=b
    return a
def tensor(Z):
    S=collections.Counter()
    for q in Z:
        X=[[(i,x)for i,x in enumerate(v)if x]for v in q]
        for (i,u),(j,v),(k,w) in itertools.product(*X):S[i,j,k]+=u*v*w
    return {i:x for i,x in S.items()if x}
def bits(v):return sum((int(x)&1)<<i for i,x in enumerate(v))
C=[]
for k,r in enumerate(D):
    N=next(K);G=set()
    P=[tuple(F[s][j]for s in 'uvw')for j in r['physical_slots']]
    Z0=tensor(P);dim=(49,63,63)
    base={tuple(bits(w)for w in q)for q in P}
    for _ in range(N):
        S=[tuple(next(K)for _ in range(3))for _ in range(next(K))]
        S=[z for z in S if all(z)]
        if len(S)!=19:continue
        X=tuple(sorted(tuple(XOR(r['inverse'][i][j]for j in support(z))for i,z in enumerate(t))for t in S))
        if set(X)==base or X in G:continue
        G.add(X)
        weight=sum(x.bit_count()for t in X for x in t)
        C.append((weight,len(set(X)&base),k,X))
    r['expected']=Z0
C.sort();done=[];seeds=[];visited={}
truth={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
for cost,overlap,k,T in C:
    if len(done)>=a.limit or time.monotonic()-t0>=a.seconds:break
    if visited.get(k,0)>=4:continue
    V=[[list(support(x))for x in t]for t in T];L=collections.defaultdict(list)
    for i,xyz in enumerate(V):
        for p,q,r in itertools.product(*xyz):
            L[p,q,r].append((i,p,q,r))
    expected=D[k]['expected']
    if any((len(L[x])-expected.get(x,0))%2 or abs(expected.get(x,0))>len(L[x])for x in set(L)|set(expected)):continue
    S=z3.Solver();S.set(timeout=max(10,int(1000*min(2.2,a.seconds+t0-time.monotonic()))))
    B={}
    for i,xyz in enumerate(V):
        for k0,J in enumerate(xyz):
            for j in J:
                B[i,k0,j]=z3.Bool(f'x{i}_{k0}_{j}')if j!=J[0]or k0==2 else z3.BoolVal(False)
    for (p0,q,r),X in L.items():
        K0=(len(X)-expected.get((p0,q,r),0))//2
        W=[z3.Xor(z3.Xor(B[i,0,p0],B[i,1,q]),B[i,2,r])for i,p0,q,r in X]
        S.add(z3.PbEq([(b,1)for b in W],K0))
    y=S.check();visited[k]=visited.get(k,0)+1
    R=dict(packet=k,helpers=D[k]['slots'],support=cost,overlap=overlap,answer=str(y))
    if y==z3.sat:
        m=S.model();d=(49,63,63)
        Z=[]
        for i,xyz in enumerate(V):
            z=[[0]*d[k]for k in range(3)]
            for k0,J in enumerate(xyz):
                for j in J:z[k0][j]=-1 if z3.is_true(m.eval(B[i,k0,j],model_completion=True))else 1
            Z.append(z)
        assert tensor(Z)==expected
        h=set(D[k]['physical_slots']);Y=[tuple(F[s][j]for s in 'uvw')for j in range(313)if j not in h]+Z
        assert tensor(Y)==truth
        file=Path(f'FMM-A946-exact-Z313-packet{k}-seed{len(seeds)}.json')
        with file.open('x')as f:json.dump(dict(n=F['n'],m=313,**{s:A for s,A in zip('uvw',zip(*Y))}),f,separators=(',',':'));f.write('\n')
        R['file']=str(file);seeds.append(R)
    done.append(R);print(k,cost,overlap,y,flush=True)
with Path('FMM-A946-widthfive-exact-integer-sign-lift.json').open('x')as f:
    json.dump(dict(tested=done,new_exact=seeds,pool=len(C)),f,indent=2);f.write('\n')
print('TOTAL',len(done),'new exact',len(seeds),'candidate patterns',len(C),flush=True)
