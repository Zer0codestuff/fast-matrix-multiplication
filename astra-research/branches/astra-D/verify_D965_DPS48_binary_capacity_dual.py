#!/usr/bin/env python3
"""Elementary slice/quotient incidence lower bounds for the D961 residual."""
from pathlib import Path
import numpy as np,json
from itertools import product,combinations
from flint import nmod_mat
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm
import hashlib
import scipy.sparse as sp

def nm(A):return nmod_mat(*A.shape,A.reshape(-1).tolist(),2)
def main():
 D=json.loads(Path('verify-D961-DPS48-universal-binary-residual.json').read_bytes())
 T=np.zeros(4096,np.int64)
 for i,v in D['full_integral_nonzero_residual']:T[i]=v
 T=T.reshape(16,16,16)%2
 J=np.zeros((8,8,8),np.int64)
 for i,j,k in D['binary_concise_support']:J[i,j,k]=1
 for a in range(3):
  B,n=nm(T.swapaxes(0,a).reshape(16,256).T.copy()).rref();assert n==8
  Z=np.array(B.tolist(),np.int64)[:8]
  K=np.array([[k>>i&1 for i in range(8)]for k in range(256)],np.int64)
  P=K@Z%2
  F=[i for i in range(1,256)if nm(P[i].reshape(4,4)).rank()<=2]
  assert len(F)==73
  Q=J.swapaxes(0,a).reshape(8,64).copy()
  S=(K@Q%2).reshape(256,8,8)
  H=[nm(M).rank()for M in S]
  L=np.array(K@K[F].T%2,np.bool_)
  cous={}
  def add(z,r):
   key=np.packbits(z).tobytes()
   if r>cous.get(key,(0,0))[1]:cous[key]=(z,r)
  for i in range(1,256):add(L[i],H[i])
  for i,j in combinations(range(1,256),2):
   k=i^j
   if k<j:continue
   v=(H[i]+H[j]+H[k]+1)//2
   z=L[i]|L[j]
   v=max(v,nm(np.concatenate([S[i],S[j]])).rank(),nm(np.concatenate([S[i],S[j]],axis=1)).rank())
   add(z,v)
  print(a,'constraints',len(cous),'physical alphabet 73',flush=True)
  A=np.stack([z for z,r in cous.values()]);C=np.array([r for z,r in cous.values()])
  x=linprog(np.ones(73), A_ub=sp.csr_matrix(-A.astype(np.int64)),b_ub=-C,bounds=(0,None),method='highs')
  print(a,'LP',x.status,x.fun,flush=True)
  lam=[Fraction(str(-v)).limit_denominator(10**7)for v in x.ineqlin.marginals]
  N=lcm(*(q.denominator for q in lam))
  L=np.array([int(n*N)for n in lam],dtype=object)
  assert all(q>=0 for q in L)
  mx=max(A.T@L)
  if mx>N:
   print('scaling safe dual',mx,'vs',N,flush=True)
   N=int(mx)
  r=int(C@L)
  print('certified dual',r,N,'=',Fraction(r,N),flush=True)
  out=dict(mode=a,binary_physical_rank_at_most_2=True,dual_objective_numerator=r,
      dual_feasible_denominator=N,allowed_factor_bitmasks=F,weighted_constraints=[
          dict(coefficients=list(map(int,np.flatnonzero(A[j]))),rhs=int(C[j]),weight=int(L[j]))
          for j in np.flatnonzero(L)])
  f=Path('verify-D965-DPS48-binary-capacity-dual-axis'+str(a)+'.json')
  s=json.dumps(out,indent=2)+'\n';f.write_text(s);print(hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
