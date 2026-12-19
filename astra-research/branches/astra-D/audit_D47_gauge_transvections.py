"""Exact dyadic gauge local search at fixed per-term effective leaf shapes."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from sympy import Matrix,eye
from collections import defaultdict
from math import prod
import json,time,sys
from audit_D38_multilevel_outer_flags import read_atom,E,D0

def run(goal):
 J=json.loads(Path('audit_D41_retarget_unbalanced_expanded_astra_d5_s12-14-19-20_result.json').read_text());W=next(z for z in J['winners']if z['shape']==list(goal))
 C=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())[W['source_id']]['source'];Q=tuple(C['shape']);assert W['permutation']==[0,1,2]
 D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 T=read_atom(Q,D[C['file']]);U=[Matrix(g)for g in W['axis_gauges']];I=[G.inv()for G in U];P=W['partitions']
 T0=[[tuple(tuple(F(str(v))for v in R)for R in (I[j]*Z[j]*U[(j+1)%3]).tolist())for j in range(3)]for Z in T]
 def ext(A,B,j,n):
    x=max(P[j][a]for a in range(Q[j])if any(A[a]))
    y=max(P[j][a]for a in range(Q[j])if any(R[a]for R in B))
    return min(x,y)
 dims=[[ext(Z[j],Z[(j-1)%3],j,Q[j])for j in range(3)]for Z in T0]
 def matcost(V,j,K):
    k=(j+1)%3;occ=[0]*K[j];u=0;nn=sc=h=0
    for a,S in enumerate(V):
       for b,c in enumerate(S):
        if not c:continue
        x=min(P[j][a],K[j]);y=min(P[k][b],K[k])
        u+=x*y;nn+=1
        h=max(h,abs(c.numerator).bit_length(),c.denominator.bit_length())
        if abs(c)!=1:sc+=x*y
        for z in range(x):occ[z]=max(occ[z],y)
    return u-sum(occ),sc,u,nn,h
 def total(A):
    return tuple(map(sum,zip(*(matcost(Z[j],j,dims[r])for r,Z in enumerate(A)for j in range(3)),strict=True)))
 C0=total(T0);print('baseline',C0,flush=True)
 V=[Z[:]for Z in T0];H=[q.copy()for q in U]
 t0=time.perf_counter();steps=[]
 for _ in range(30):
    top=None
    for j,d in enumerate(Q):
       b=(j-1)%3
       before=tuple(map(sum,zip(*(matcost(Z[k],k,Q0)for Z,Q0 in zip(V,dims,strict=True)for k in (j,b)),strict=True)))
       for v,w in product(range(d),repeat=2):
          if v==w:continue
          for n in (F(-4),F(-2),F(-1),F(-1,2),F(-1,4),F(1,4),F(1,2),F(1),F(2),F(4)):
             T1=[];valid=True
             for Z,K0 in zip(V,dims,strict=True):
                X=list(Z[j]);X[v]=tuple(a+n*b for a,b in zip(X[v],X[w],strict=True));X=tuple(X)
                Y=tuple(tuple(a if h!=w else a-n*Q1[v] for h,a in enumerate(Q1))for Q1 in Z[b])
                if P[j][v]!=P[j][w] and ext(X,Y,j,Q[j])!=K0[j]:valid=False;break
                T1.append((X,Y,K0))
             if not valid:continue
             after=tuple(map(sum,zip(*(matcost(X,j,K0)for X,Y,K0 in T1),*(matcost(Y,b,K0)for X,Y,K0 in T1),strict=True)))
             delta=tuple(a-b for a,b in zip(after,before,strict=True))
             if delta>=(0,)*len(delta)or(top is not None and delta>=top[0]):continue
             top=delta,j,v,w,n,T1
    if top is None:break
    delta,j,v,w,n,T1=top;b=(j-1)%3
    for q,(X,Y,K0) in zip(V,T1,strict=True):q[j],q[b]=X,Y
    L=eye(Q[j]);L[v,w]=-n;H[j]=H[j]*L
    result=total(V);steps.append([j,v,w,str(n),delta,result]);print(len(steps),steps[-1],time.perf_counter()-t0,flush=True)
 assert [[ext(Z[j],Z[(j-1)%3],j,Q[j])for j in range(3)]for Z in V]==dims
 Ii=[G.inv()for G in H]
 assert all(G==Ii[j]*Z[j]*H[(j+1)%3]for Z,W0 in zip(T,V,strict=True)for j,G0 in enumerate(W0)for G in [Matrix(G0)])
 K1=defaultdict(F)
 for Z in V:
   O=[[(p,c)for p,c in enumerate(z for row in A for z in row)if c]for A in Z]
   for (a,x),(b,y),(c,z)in product(*O):K1[a,b,c]+=x*y*z
 assert {k:v for k,v in K1.items()if v}=={(i*Q[1]+j,j*Q[2]+k,k*Q[0]+i):1 for i,j,k in product(*map(range,Q))}
 S=dict(shape=goal,baseline=C0,best=total(V),steps=steps,outer_checks=prod(Q)**2,rank_or_per_term_effective_leaf_unchanged=True,metric_order=['local overlap additions','nonunit coefficient cells','weighted support cells','nonzero raw coefficients','sum of per-factor peak coefficient bit lengths'],partitions=P,gauges=[[[str(v)for v in r]for r in G.tolist()]for G in H])
 Path('audit_D47_'+'x'.join(map(str,goal))+'_gauge_transvections_result.json').write_text(json.dumps(S,indent=2)+'\n');print({k:v for k,v in S.items()if k not in ('steps','gauges')},flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1].split(','))))
