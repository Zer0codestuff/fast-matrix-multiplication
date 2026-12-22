#!/usr/bin/env python3
"""Mixed exact family through Strassen square but outside either full one-sided component."""
import numpy as np,json,hashlib
from pathlib import Path
from itertools import product
from verify_D873_DPS48_full_tangent import mod
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
from scout_D1079_Strassen_squared_one_sided_component import make
def M(a,b):
 return np.array([[1+a*b,a],[b,1]],np.int64),np.array([[1,-a],[-b,1+a*b]],np.int64)
def main():
 P=1009;X,_=standard();X=X.reshape(7,3,2,2)
 E=np.zeros((16,16,16),np.int64)
 for i,j,k in product(range(4),repeat=3):E[4*i+j,4*j+k,4*k+i]=1
 for trials in (0,1,2):
  rng=np.random.default_rng(108212+trials)
  Outer=X.copy()
  for a in range(3):
   u,v=rng.integers(-2,3,2)if trials else (int(a==0),0)
   T,R=M(u,v);Outer[:,a]=T@Outer[:,a];Outer[:,(a-1)%3]=Outer[:,(a-1)%3]@R
  Q=[]
  for i in range(7):
   s,t=rng.integers(-2,3,2)if trials else (int(i==1),0)
   T,R=M(s,t)
   for j in range(7):
    Q.append([np.kron(Outer[i,a]if j==0 else X[i,a],T@X[j,a]@R)for a in range(3)])
  Q=np.stack(Q)
  assert np.array_equal(E,np.einsum('ti,tj,tk->ijk',*Q.reshape(49,3,16).transpose(1,0,2)))
  A=Q.reshape(7,7,3,4,4)
  U=A[1,:,0].transpose(1,0,2).reshape(4,28);V=A[:,1,0].transpose(1,0,2).reshape(4,28)
  u=mod(U%P,P).rank();v=mod(V%P,P).rank()
  print(trials,'cohort ranks',u,v,flush=True)
  J=make(Q)
  z=mod(J%P,P).rank()
  if not trials:assert u>=3 and v>=3
  print(trials,'Jacobian',z,'null',2352-z,flush=True)
  f=Path(f'scout-D1082-Strassen-square-mixed-component-{trials}.json')
  s=json.dumps(dict(cohort_ranks=[u,v],jacobian_mod1009=z,full_terms=Q.tolist()),separators=(',',':'))+'\n'
  f.write_text(s);print(hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
