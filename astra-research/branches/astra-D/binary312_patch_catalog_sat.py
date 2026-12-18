from binary312_trade_census import *
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from itertools import chain
import subprocess,sys
import binary312_trade_census as Census

def systematic(C):
    E={};K=[];F=[]
    for j,c in enumerate(C):
        b=1<<j
        while c:
            i=c.bit_length()-1
            q=E.get(i)
            if q is None:E[i]=(c,b);break
            c^=q[0];b^=q[1]
        else:
            K.append(b);F.append(j)
    assert all(f==b.bit_length()-1 for f,b in zip(F,K))
    assert all(sum(1 for g in F if b>>g&1)==1 for b in K)
    return K,F

def solve_group(C,B,cap,stem):
    n=len(C);W,F=systematic(C);D=defaultdict(list)
    for h,v in zip(F,W):
        for j in bits(v):
            if j!=h:D[j].append(h)
    Fset=set(F)
    assert n-len(F)==len([j for j in range(n) if j not in Fset])
    xors=[];units=[];choice=0
    for j in range(n):
        if j in Fset:continue
        X=[j]+D[j];d=(B>>j&1)^sum(B>>h&1 for h in D[j])%2
        if len(X)==1:
            units.append([j+1 if d else -j-1]);choice+=d
        else:xors.append((X,d))
    spin=[k[0] for k in units];avoid={abs(k) for k in spin}
    B0=cap-choice
    assert B0>=0 or units
    actual=[j for j in range(1,n+1) if j not in avoid]
    cvs=CardEnc.atmost(lits=actual,bound=B0,top_id=n,encoding=EncType.seqcounter).clauses if 0<=B0<len(actual) else ([[]] if B0<0 else [])
    cls=units+cvs
    with open(stem+'.xcnf','w') as f:
        print('p cnf',max(n,max((abs(i)for row in cls for i in row),default=0)),len(cls)+len(xors),file=f)
        for r in cls:print(*r,0,file=f)
        for X,d in xors:print('x'+str((1 if d else -1)*(X[0]+1)),*[j+1 for j in X[1:]],0,file=f)
    cms='../astra-F/sat-local/cms/build/cryptominisat5'
    with open(stem+'.log','w') as f:
        try:
            print(dict(n=n,kernel=len(F),B=B.bit_count(),cap=cap,forced_true=choice,clauses=len(cls)),flush=True)
            q=subprocess.run([cms,'--maxtime','40','--verb','0',stem+'.xcnf'],text=True,stdout=f,stderr=f,timeout=44)
        except subprocess.TimeoutExpired:return None,None
    if q.returncode==20:return False,None
    if q.returncode!=10:return None,None
    sol=sum(1<<(int(j)-1) for row in Path(stem+'.log').read_text().splitlines() if row.startswith('v ') for j in row.split()[1:] if 0<int(j)<=n)
    assert sol.bit_count()<=cap
    assert all((sum(sol>>j&1 for j in X)&1)==d for X,d in xors)
    return True,sol

def do(P,output):
    T=load_all();A=T[0];assert exact(A)==target
    Q=list(dict.fromkeys(t for s in T[:7] for t in s));Q+=sorted(set(P)-set(Q));C=[col(t) for t in Q]
    r,G,H=rref_kernel(C)
    L=[];new=0
    for p,K in G.items():
        I=H[p];s=sum(1<<j for j in I if j<313)
        b=sum(1<<k for k,j in enumerate(I) if j<313)
        assert s.bit_count()==b.bit_count()
        if len(K)<=16:
            lo,v,_,_=optimize([C[i]for i in I],b,16)
            L.append(dict(group_cols=len(I),nullity=len(K),exact=True,min=lo,baseline=b.bit_count()))
        else:
            ok,v=solve_group([C[i]for i in I],b,b.bit_count()-1,output.stem+f'_{min(I)}_{len(I)}_{len(K)}')
            L.append(dict(group_cols=len(I),nullity=len(K),exact=ok is False,status=ok,baseline=b.bit_count()))
            lo=b.bit_count() if v is None else v.bit_count()
        if lo<b.bit_count():
            v0=(set(A)-{Q[j]for j in I if j<313})|{Q[I[j]] for j in bits(v)}
            if exact(v0)!=target:
                print('projected spurious',len(v0),flush=True);continue
            print('FOUND:',len(v0),flush=True);output.with_name(output.stem+'_WIN.json').write_text(json.dumps(sorted(v0)))
            break
    output.write_text(json.dumps(dict(columns=len(C),rank=r,components=L),indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path)
    p.add_argument('--projection-bits',type=int,default=704)
    p.add_argument('--catalog',type=Path,default=Path('binary312_patch_relations_result.json'))
    opt=p.parse_args()
    if opt.projection_bits!=704:
        rng=random.Random(173019)
        Census.P=[rng.getrandbits(opt.projection_bits) for _ in range(D[0]*D[1]*D[2])]
    Q=json.loads(opt.catalog.read_bytes())['new_pool']
    do([tuple(r)for r in Q],opt.output)
