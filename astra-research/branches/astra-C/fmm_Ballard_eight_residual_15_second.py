"""Audit scouting after the forced line in C243."""
import sys,argparse
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
from sympy import symbols,Poly, groebner, Matrix
import numpy as np
import json,math
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--source',required=True)
a=P.parse_args()
sys.argv=[__file__,'--source',a.source,'--out',a.out,'--max-dim','6']
from fmm_Ballard_eight_uniform import make,matrix,cases as lastcases,solve,charts,mrank
sys.argv=[__file__,'--out',a.out,'--cases','0','--candidates','unused']
from fmm_Ballard_split_reallocation_unit import solve as solve_unit
ids,goal=lastcases[15];assert ids==(1,2,3,5,10,11,13,18) and goal==7
T,B=make(ids,0,1);K=(4,);V=(0,1,2,3,5);p=2
S=T[list(V)].copy();S[1]-=T[4]
def transform(S,R):
    Q=[]
    for j in range(3):
        q=S.shape[j];R0=np.moveaxis(S,j,0).reshape(q,-1)
        E=Matrix(R0.tolist())
        ids=list(E.rref()[1]);X=E[:,ids];I=list(X.T.rref()[1])
        if R==0:
            D=Matrix.eye(q)[I,:]
        else:
            D=X[I,:].inv()*Matrix.eye(q)[I,:]
        den=math.lcm(*[int(v.q) for v in D]);D=D*den
        Q.append(np.array(D.tolist(),dtype=np.int64))
    S=np.einsum('ai,bj,ck,ijk->abc',*Q,S)
    return S,Q
o=[]
for m in range(3):
 for R in range(2):
    H,Q=transform(np.moveaxis(S,[0,1,2],[(i-m)%3 for i in range(3)]),R)
    A=H.shape[0]
    for k,d in product((0,1,2,3),(5,3)):
     if k+d>A:continue
     p=(d-1)//2;limit=(6-k)*math.comb(d-1,p)+1
     for K,V in charts(A,k,d):
      cap=mrank(matrix(H,K,V,True,p))
      if cap<limit:continue
      cert,rank,*_=solve_unit(*matrix(H,K,V,False,p),seed=244,limit=limit,method=1)
      z=dict(mode=m,gauge=R,nc=H.shape,chart=K,kept=V,p=p,rank_uniform=rank,target=limit,rank_at_zero=cap)
      if rank>=limit:z.update(transforms=[A.tolist() for A in Q],pivot_ops=cert)
      o.append(z);print(z if rank<limit else dict(z,transforms=None,pivot_ops=None),flush=True)
      Path(a.out).write_text(json.dumps(o,default=int,indent=2))
      if rank>=limit:sys.exit(0)
