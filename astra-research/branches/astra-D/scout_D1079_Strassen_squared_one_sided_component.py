#!/usr/bin/env python3
"""Check generic member of one-sided conditional-gauge component at rank 49."""
from pathlib import Path
from itertools import product
import numpy as np,json,hashlib
from verify_D873_DPS48_full_tangent import mod
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
def make(Q):
 J=np.zeros((49,48,16,16,16),np.int64)
 for h,U in enumerate(Q.reshape(49,3,16)):
  a,b,c=U
  for i in range(16):
   J[h,i,i,:,:]=np.outer(b,c)
   J[h,16+i,:,i,:]=np.outer(a,c)
   J[h,32+i,:,:,i]=np.outer(a,b)
 return J.reshape(2352,4096)
def transform(P,Q):
 return np.stack([[np.kron(P[t,a],Q[t,i,a])for a in range(3)]for t,i in product(range(7),repeat=2)])
def gauged(seed):
 X=seed
 rng=np.random.default_rng(107931)
 Y=np.repeat(X[None],7,axis=0)
 opts=[]
 for i,a in product(range(7),range(3)):
  U=np.array([[1,int(rng.integers(-2,3))],[0,1]],np.int64)
  L=np.array([[1,0],[int(rng.integers(-2,3)),1]],np.int64)
  M=U@L;N=np.array([[M[1,1],-M[0,1]],[-M[1,0],M[0,0]]],np.int64)
  assert np.array_equal(M@N,np.eye(2,dtype=np.int64))
  Y[i,:,a]=M@Y[i,:,a];Y[i,:,(a-1)%3]=Y[i,:,(a-1)%3]@N
  opts.append((i,a,M.tolist()))
 return Y,opts
def main():
 P=1009;X,_=standard();X=X.reshape(7,3,2,2)
 Y,T=gauged(X)
 Q=transform(X,Y)
 E=np.zeros((16,16,16),np.int64)
 for i,j,k in product(range(4),repeat=3):E[4*i+j,4*j+k,4*k+i]=1
 assert np.array_equal(E,np.einsum('ti,tj,tk->ijk',*Q.reshape(49,3,16).transpose(1,0,2)))
 J=make(Q)
 for p in (2,3,5,7,1009,1013):
  z=mod(J%p,p).rank()
  print(p,z,2352-z,flush=True)
 f=Path('scout-D1079-Strassen-squared-one-sided-component.json')
 s=json.dumps(dict(factor_tape=Q.tolist(),coordinate_gauges=T),indent=2)+'\n';f.write_text(s);print(hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':main()
