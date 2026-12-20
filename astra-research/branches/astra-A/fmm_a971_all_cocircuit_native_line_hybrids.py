"""Small-kernel exhaustive dual cocircuits, native and one-arbitrary-factor budgets."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser()
p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=8)
p.add_argument('--axes',default='012');p.add_argument('--external',type=int,choices=(0,1),default=0)
p.add_argument('--seconds',type=int,default=100);p.add_argument('--models',type=int,default=100)
a=p.parse_args();deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
def prim(v):
    D=math.lcm(*(int(sp.denom(x))for x in v))
    v=[int(x*D)for x in v];g=math.gcd(*v)
    return tuple(int(x//(g if next(x for x in v if x)>0 else -g))for x in v)
def mat(A):return flint.fmpq_mat([[str(x)for x in r]for r in A.tolist()])
def rk(A):return mat(A).rref()[1]
def inter(A,B):
    if not A or not B:return []
    A=sp.Matrix.hstack(*A);B=sp.Matrix.hstack(*B)
    X=A.row_join(-B).nullspace()
    return (A*sp.Matrix.hstack(*X)[:A.cols,:]).columnspace()if X else []
def run(h,ax):
    T=compact(I+h);u,v=[k for k in range(3)if k!=ax]
    L=list(dict.fromkeys(prim(t[ax])for t in T));n=len(L)
    W=sp.Matrix(L);q=n-W.rank()
    N=sp.Matrix.hstack(*W.T.nullspace()).T if q else sp.zeros(0,n)
    N=[prim(r)for r in N.tolist()]
    Z=[sp.zeros(len(T[0][u]),len(T[0][v]))for j in L]
    for t in T:
        g=prim(t[ax]);i=next(i for i,x in enumerate(g)if x)
        j=L.index(g);Z[j]+=sp.Rational(t[ax][i],g[i])*sp.Matrix(t[u])*sp.Matrix(t[v]).T
    D=[];complete=True;probes=0
    for m in range(1,q+2):
        for J in itertools.combinations(range(n),m):
            probes+=1
            if (probes&63)==0 and time.monotonic()>deadline:complete=False;break
            X=flint.fmpz_mat([[r[i]for i in J]for r in N]) if N else flint.fmpz_mat(0,m)
            C,e=X.nullspace()
            if e!=1 or any(not C[i,0]for i in range(m)):continue
            y=prim([int(C[i,0])for i in range(m)])
            g=sum((Z[i]*x for i,x in zip(J,y)),sp.zeros(*Z[0].shape));r=rk(g)
            if r:D.append((J,y,r,g))
        if not complete:break
    Y=[z3.Int('m'+str(i))for i in range(n)]
    S=z3.Solver();S.add(z3.Sum(*Y)<=18-a.external,*[y>=0 for y in Y])
    for J,_,r,_ in D:
        if r>a.external:S.add(z3.Sum(*[Y[i]for i in J])>=r-a.external)
    result='deadline';profiles=[];removed=0;unknown=0
    for it in range(a.models):
        if time.monotonic()>deadline:break
        S.set(timeout=max(50,int(1000*min(3,deadline-time.monotonic()))))
        result=str(S.check())
        if result!='sat' or not a.external:break
        p=[S.model().eval(y).as_long()for y in Y]
        C=None;E=None;cuts=[];obs=False
        for cid,(J,y,r,g)in sorted(enumerate(D),key=lambda j:j[1][2]):
            if sum(p[j]for j in J)+1!=r:continue
            c,b=g.columnspace(),g.T.columnspace()
            C=c if C is None else inter(C,c);E=b if E is None else inter(E,b)
            cuts.append(cid)
            if not C or not E:obs=True;break
        if obs:
            removed+=1
            # At least one of the contractions in this contradictory chain
            # cannot be tight.  All its capacities already have a lower bound.
            S.add(z3.Or(*[z3.Sum(*[Y[j]for j in D[k][0]])>=D[k][2]for k in cuts]))
        else:
            unknown+=1;S.add(z3.Or(*[y!=t for y,t in zip(Y,p)]))
        profiles.append(dict(m=p,obstruction=obs,saturated_indices=cuts,
                        surviving_dimensions=None if obs or C is None else [len(C),len(E)]))
    R=dict(helpers=h,axis=ax,lines=L,chart_dimensions=[W.rank(),*Z[0].shape],
           kernel_dim=q,cocircuits_complete=complete,probes=probes,result=result,
           cuts=[dict(J=J,y=y,rank=r)for J,y,r,_ in D],profiles=profiles,
           rejected=removed,speculative_blocks=unknown,external=a.external)
    if result=='sat' and not a.external:R['m']=[S.model().eval(y).as_long()for y in Y]
    return R
out=[]
for h in R:
    for s in a.axes:
        if time.monotonic()>deadline:break
        r=run(h,int(s));out.append(r)
        print(h,s,r['chart_dimensions'],r['kernel_dim'],len(r['cuts']),r['result'],r['rejected'],r['speculative_blocks'],flush=True)
    if time.monotonic()>deadline:break
with Path(f'FMM-A971-cocircuit-native-line-hybrids-e{a.external}-axis{a.axes}-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),collections.Counter(x['result']for x in out),flush=True)
