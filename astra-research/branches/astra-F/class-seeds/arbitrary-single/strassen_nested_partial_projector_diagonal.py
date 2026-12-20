#!/usr/bin/env python3
"""Exact termwise dyadic contents over finite physical diagonal gauges."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import sys,json,time
P=Path(__file__).resolve().parent
S={"__file__":str(Path(__file__).resolve())}
src=P/'strassen_nested_partial_projector_dyadic.py';base=src.read_text().split('e0={}; witnesses={}')[0]
exec(compile(base,str(src),'exec'),S)
M=S['M'];D=S['D'];v2=S['v2']
Z=[x for x in product(range(3),repeat=4) if min(x)==0];assert len(Z)==65
O={p:[] for p in (5,7,9)}
N=[]
def order(q):return 10**8 if not q else v2(q)
for v in range(-4,5):
 for u in (1,) if v!=0 else (1,-1,3):
  t=F(2)**v*u
  F0=[[tuple(sum(F(Q[j])*t**e for e,Q in A.items())/D for j in range(16)) for A in T] for T in M]
  R=tuple(tuple([(a,b,order(X[4*a+b])) for a,b in product(range(4),repeat=2) if X[4*a+b]] for X in T) for T in F0)
  V0=sum(sum(min(c for a,b,c in X) for X in R[i])>=0 for i in range(48))
  C=[]
  for k in range(3):
   C.append([[tuple(min(c+p[a]-q[b] for a,b,c in R[i][k]) for i in range(48)) for q in Z] for p in Z])
  (A,B,C)=C
  best=-1;n=0;wit=None
  for i,j in product(range(len(Z)),repeat=2):
   x=A[i][j]
   for k in range(len(Z)):
    z=sum(a+b+c>=0 for a,b,c in zip(x,B[j][k],C[k][i]))
    if z>best:best=z;wit=(i,j,k);n=1
    elif z==best:n+=1
  P0,Q0,S0=(Z[j] for j in wit)
  ind=[i for i in range(48) if sum(min(c+p[a]-q[b] for a,b,c in R[i][j]) for j,(p,q) in enumerate(((P0,Q0),(Q0,S0),(S0,P0))))>=0]
  assert len(ind)==best
  V={'t':str(t),'valuation':v,'original_integral':V0,'best_integral':best,'n_optima':n,'gauges':(P0,Q0,S0),'integral_indices':ind}
  N.append(V);print(V,flush=True)
(P/'strassen_nested_partial_projector_diagonal_m0.json').write_text(json.dumps(N,indent=1)+'\n')
