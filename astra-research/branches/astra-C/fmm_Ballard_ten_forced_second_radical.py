"""Audit scouting after the forced line in C243."""
import sys,argparse
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
from sympy import symbols,Poly, groebner, Matrix, Rational
import numpy as np
import json,math
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--source',required=True);P.add_argument('--residual',required=True);P.add_argument('--max-try',type=int,default=5);P.add_argument('--max-dim',type=int,default=7)
a=P.parse_args()
sys.argv=[__file__,'--source',a.source,'--out',a.out,'--max-dim',str(a.max_dim)]
from fmm_Ballard_eight_uniform import make,matrix,cases as lastcases,solve,charts,mrank
sys.argv=[__file__,'--out',a.out,'--cases','0','--candidates','unused']
from fmm_Ballard_split_reallocation_unit import solve as solve_unit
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

O={};data=json.loads(Path(a.residual).read_text())
for ix,rr in data.items():
 if not rr:continue
 r=rr[-1]
 if 'forced_value' not in r:continue
 ids,goal=lastcases[int(ix)];assert list(ids)==r['ids']
 T,base=make(ids,r['mode'],r['kind']);K0=list(r['chart']);V0=list(r['kept'])
 x=symbols('a:'+str(len(K0)*len(V0)))
 J0=Matrix([[Poly(g,*x).coeff_monomial(u) for u in x] for g in r['groebner']])
 h=Matrix([-Poly(g,*x).coeff_monomial(1) for g in r['groebner']])
 val=Matrix([Rational(v) for v in r['forced_value']]) if 'forced_value' in r else J0.inv()*h
 den=math.lcm(*[int(v.q) for v in val]);W=np.asarray([int(v*den) for v in val],dtype=np.int64).reshape(len(V0),len(K0))
 S=den*T[V0]-np.einsum('ij,jbc->ibc',W,T[K0])
 need=goal-len(K0)
 R0=[];done=False
 for m in range(3):
  for R in range(2):
    H,Q=transform(np.moveaxis(S,[0,1,2],[(i-m)%3 for i in range(3)]),R)
    A=H.shape[0]
    for k,d in product((0,1,2,3),(7,5,3)):
     if k+d>A:continue
     p=(d-1)//2;limit=(need-k)*math.comb(d-1,p)+1
     cand=[]
     for K,V in charts(A,k,d):
      cap=mrank(matrix(H,K,V,True,p))
      if cap>=limit:cand.append((int(np.sum(H[list(K)]!=0)),cap,K,V))
     cand.sort()
     for i,(_,cap,K,V) in enumerate(cand[:a.max_try]):
      cert,rank,*_=solve_unit(*matrix(H,K,V,False,p),seed=299+i,limit=limit,method=1)
      z=dict(ids=ids,mode=m,gauge=R,nc=H.shape,chart=K,kept=V,p=p,rank_uniform=rank,target=limit,rank_at_zero=cap,
         first_projected_value=list(map(str,val)))
      if rank>=limit:z.update(transforms=[A.tolist() for A in Q],pivot_ops=cert)
      R0.append(z)
      if rank>=limit:done=True;break
     if done:break
    if done:break
  if done:break
 O[ix]=R0
 print(ix,'forced',list(val),'proved',done,flush=True)
 Path(a.out).write_text(json.dumps(O,default=int,indent=2))
