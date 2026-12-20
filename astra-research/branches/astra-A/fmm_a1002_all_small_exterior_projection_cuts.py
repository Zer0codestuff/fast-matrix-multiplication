"""Projection families and graded Koszul bounds on every native support union."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=2)
p.add_argument('--seconds',type=int,default=70);p.add_argument('--sample-five',type=int,default=2000)
p.add_argument('--external',type=int,default=3);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
D0=json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))
def rk(A):
    return flint.nmod_mat((A%101).tolist(),101).rank()
def recipe(d,p):
    U=list(itertools.combinations(range(d),p+1));V=list(itertools.combinations(range(d),p))
    W=[]
    for i,x in enumerate(U):
        for j,y in enumerate(V):
            if all(k in x for k in y):
                c=next(k for k in x if k not in y)
                W.append((i,j,c,(-1)**list(x).index(c)))
    return len(U),len(V),W,math.comb(d-1,p)
def run(E):
    ax=E['axis'];u,v=[k for k in range(3)if k!=ax];T=compact(I+E['helpers'])
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);assert W.rank()==W.cols
    Z=np.zeros((n,len(T[0][u]),len(T[0][v])),dtype=np.int64)
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*np.outer(t[u],t[v])
    D=E['cuts'];F=[]
    for i,z in enumerate(D):
        M=sum((c*Z[j]for c,j in zip(z['y'],z['J'])),np.zeros(Z.shape[1:],dtype=np.int64))
        assert rk(M)==z['rank']
        F.append(M%101)
    C={};trials=collections.Counter();ranks=collections.Counter();report=collections.Counter()
    rec={(d,p):recipe(d,p)for d,p in ((3,1),(4,1),(5,2))}
    du=Z.shape[1];dv=Z.shape[2]
    def proj(J,fmt=None):
        d=len(J);sup=tuple(sorted(set.union(*(set(D[j]['J'])for j in J))));trials[d]+=1
        if C.get(sup,{}).get('rank',0)>=sum(len(D[j]['J'])for j in J)+3:return
        A=np.array([F[j]for j in J]);q=[]
        for i in range(3):q.append((rk(np.moveaxis(A,i,0).reshape(A.shape[i],-1)),f'flatten{i}'))
        r,typ=max(q)
        if d>=3:
            p=d//2 if d!=4 else 1
            r0,c0,W0,den=rec[d,p];B=np.zeros((r0*du,c0*dv),dtype=np.int64)
            for i,j,c,s in W0:B[i*du:(i+1)*du,j*dv:(j+1)*dv]=s*A[c]
            w=rk(B);v=(w+den-1)//den
            if v>r:r,typ=v,f'koszul{p}'
        if r>C.get(sup,{}).get('rank',0):
            C[sup]=dict(J=J,rank=r,method=typ);report[d]+=1
    complete=1
    for d in (1,2,3):
        for J in itertools.combinations(range(len(D)),d):
            if time.monotonic()>deadline:break
            proj(J)
        else:complete=d;continue
        break
    if complete==3:
        for i in range(a.sample_five):
            if time.monotonic()>deadline:break
            d=4+i%2;J=tuple(sorted(rng.sample(range(len(D)),d)))
            proj(J)
    Y=[z3.Int('m'+str(i))for i in range(n)];S0=z3.Solver()
    S0.add(z3.Sum(*Y)<=18-a.external,*[y>=0 for y in Y])
    for K,z in C.items():S0.add(z3.Sum(*[Y[k]for k in K])>=z['rank']-a.external)
    S0.set(timeout=4000);result=str(S0.check());m=None
    if result=='sat':m=[S0.model().eval(y).as_long()for y in Y]
    H=dict(helpers=E['helpers'],axis=ax,complete_through=complete,ranktests=dict(trials),kept=dict(report),
           external=a.external,result=result,example=m,cuts=[dict(sup=k,**v)for k,v in C.items()])
    print(E['helpers'],complete,dict(trials),len(C),result,m,flush=True)
    return H
out=[]
for E in D0:
    if time.monotonic()>deadline:break
    if E['helpers']in R:out.append(run(E))
with Path(f'FMM-A1002-projection-koszul-cuts-e{a.external}-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),collections.Counter(x['result']for x in out),flush=True)
