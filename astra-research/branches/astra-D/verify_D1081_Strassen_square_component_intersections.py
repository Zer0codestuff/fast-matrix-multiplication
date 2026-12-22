#!/usr/bin/env python3
"""Tangent ranks of the two one-sided closed cohort varieties at Strassen square."""
from pathlib import Path
from itertools import product
import json,hashlib
import numpy as np
from verify_D873_DPS48_full_tangent import mod
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
from scout_D1079_Strassen_squared_one_sided_component import transform
# Importing D1080 defines only gauge constructors; no second replay is launched.
from verify_D1080_Strassen_square_two_components import gauges
def sortopp(A):
 return A.reshape(-1,7,7,3,2,2,2,2).transpose(0,2,1,3,5,4,7,6).reshape(-1,2352)
def pref(A,p):
 G,r=mod(A.T%p,p).rref()
 I=[next(i for i in range(A.shape[0])if G[j,i])for j in range(r)]
 return A[I]
def null(A,p):
 Q,r=mod(A%p,p).nullspace()
 return np.array(Q.entries(),np.int64).reshape(A.shape[1],-1)[:,:r]
def gradients(T,B,p,axis):
 T=T.reshape(-1,7,7,3,4,4);B=B.reshape(7,7,3,4,4)
 if axis:
  T=T.transpose(0,2,1,3,4,5);B=B.transpose(1,0,2,3,4)
 O=[]
 for i,a,s in product(range(7),range(3),range(2)):
   if i==0:continue
   U=B[i,:,a];V=T[:,i,:,a]
   if s:U=U.transpose(0,2,1);V=V.transpose(0,1,3,2)
   U=U.transpose(1,0,2).reshape(4,28)
   V=V.transpose(0,2,1,3).reshape(len(T),4,28)
   G,H=null(U.T,p),null(U,p)
   assert G.shape==(4,2)and H.shape==(28,26)
   O.append((G.T@V@H%p).reshape(len(T),-1))
 return np.concatenate(O,axis=1).T
def main():
 P=1009;X,_=standard();X=X.reshape(7,3,2,2);Y=np.repeat(X[None],7,axis=0);Q=transform(X,Y)
 R0=gauges(X,Y,Q);R1=sortopp(R0)
 O=[]
 for p in (2,3,5,1009):
  T=pref(np.r_[R0,R1],p);assert len(T)==251
  A,B=(gradients(T,Q,p,i)for i in (0,1))
  h=[mod(A%p,p).rank(),mod(B%p,p).rank(),mod(np.r_[A,B]%p,p).rank()]
  g=mod(R0%p,p).rank()
  print(p,'base one-sided param rank',g,'reverse tangent dims', [251-x for x in h],flush=True)
  O.append((p,g,h))
 path=Path('verify-D1081-Strassen-square-component-intersections.json');s=json.dumps(O,indent=2)+'\n';path.write_text(s)
 print(hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':main()
