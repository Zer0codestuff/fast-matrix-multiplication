#!/usr/bin/env python3
"""Check whether core supports are simultaneous block graphs and compute slice invariants."""
from itertools import product
import numpy as np
from random import Random
from flint import nmod_mat
from scout_D935_DPS48_short_palette_kernel import prepare,plan

def nm(A,p):return nmod_mat(*A.shape,A.reshape(-1).tolist(),p)
def arr(A):return np.array(A.tolist(),np.int64)
def main():
 P0=1009;Y,_,_,_,_,_,_=prepare()
 X=[plan(U,P0) for U in Y]
 cases=[(0,0,0,0,0,0),(1,2,-2,3,5,-4),(2,3,4,2,-1,3)]
 E=np.eye(16,dtype=np.int64).reshape(16,4,4)
 for A in cases:
  U,V,W=[f(x,y).reshape(33,4,4)for f,x,y in zip(X,A[::2],A[1::2])]
  U[1:]*=-1
  K=np.einsum('hij,hkl,hmn->ilknmj',U,V,W).reshape(16,16,16)%P0
  C=[]
  for a in range(3):
   T=K.swapaxes(0,a).reshape(16,256)
   L,r=nm(T.T.copy(),P0).rref();assert r==8
   R=arr(L)[:8]
   Q=np.r_[np.einsum('hij,ajk->haki',E,R.reshape(8,4,4)), -np.einsum('aij,hjk->haki',R.reshape(8,4,4),E)].reshape(32,-1).T
   s=32-nm(Q.copy()%P0,P0).rank()
   print('support',A,a,'block commutant',s,flush=True)
   C.append([next(j for j in range(16)if L[i,j])for i in range(8)])
  S=K[np.ix_(*C)]
  rng=Random(471)
  for a in range(3):
   W=S.swapaxes(0,a);q0=[]
   for b in range(20):
    k=np.einsum('i,ijk->jk',np.array([rng.randrange(P0)for _ in range(8)]),W)%P0
    q0.append(nm(k,P0))
   Z=next(M.inv()for M in q0 if M.rank()==8)
   M=[arr(nm(z,P0)*Z)for z in W]
   I=np.eye(64,dtype=np.int64).reshape(64,8,8)
   J=np.array([(A@B-B@A).reshape(-1) for A in I for B in M]).reshape(64,-1).T
   Cc,nd=nm(J.copy()%P0,P0).nullspace()
   R=[arr(Cc)[:,j].reshape(8,8)for j in range(nd)]
   print('simultaneous slice COMMUTANT',A,a,nd,[(nm(r,P0).charpoly().factor(),nm(r,P0).rank())for r in R],flush=True)
   def mr(X0):
    return nm(np.stack([v.reshape(-1)for v in X0])%P0,P0).rank()
   R=[A@B-B@A for A,B in product(M[:8],repeat=2)]
   s=mr(R)
   print('tensor slice',A,a,'directional ranks',sorted({m.rank()for m in q0}),'dim commutators',s,'max comm rank',max(nm(a%P0,P0).rank()for a in R),flush=True)
if __name__=='__main__':main()
