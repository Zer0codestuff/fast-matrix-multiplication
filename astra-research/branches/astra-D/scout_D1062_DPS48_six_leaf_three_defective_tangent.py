#!/usr/bin/env python3
from pathlib import Path
from collections import defaultdict
from itertools import product,combinations
import numpy as np,json,hashlib
from verify_D873_DPS48_full_tangent import mod
from sympy import Matrix
def mr(A,p):return mod(A%p,p).rank()
def run():
 p=251
 Q=Path('verify-D1046-DPS48-all-ring-336-Eisenstein.json')
 E=np.array(json.loads(Q.read_text())['term_factors'],np.int64).reshape(48,7,3,64)
 mp=defaultdict(set)
 for line in open('D1061-macro6.out'):
  a,k,mask=map(int,line.split());
  if k==6:mp[mask].add(a)
 R=[]
 for mask,ax in sorted(mp.items()):
  if len(ax)<3:continue
  K=[i for i in range(48)if mask>>i&1]
  L=E[K].reshape(42,3,64)
  U=[]
  for a in range(3):
   X=Matrix(L[:,a,:].tolist())
   piv=list(X.rref()[1])
   W=L[:,a,piv]
   assert mr(W,p)==len(piv)
   U.append(W)
  N=[X.shape[1]for X in U]
  dp=[mr((U[a][:,:,None]*U[b][:,None,:]).reshape(42,-1),p)for a,b in combinations(range(3),2)]
  u,v,w=N
  J=np.zeros((42,u+v+w,u,v,w),np.int16)
  for t in range(42):
    a,b,c=(X[t]for X in U)
    for k in range(u):J[t,k,k,:,:]=np.outer(b,c)
    for k in range(v):J[t,u+k,:,k,:]=np.outer(a,c)
    for k in range(w):J[t,u+v+k,:,:,k]=np.outer(a,b)
  d=mr(J.reshape(42*(u+v+w),u*v*w),p)
  null=42*(u+v+w)-d
  print(K,N,dp,d,null,flush=True)
  R.append(dict(slots=K,mode_ranks=N,pair_ranks=dp,variables=42*(u+v+w),tangent_rank_mod251=d,nullity=null))
  Path('scout-D1062-DPS48-six-leaf-three-defective-tangent.json').write_text(json.dumps(dict(source_sha=hashlib.sha256(Q.read_bytes()).hexdigest(),results=R),indent=2)+'\n')
if __name__=='__main__':run()
