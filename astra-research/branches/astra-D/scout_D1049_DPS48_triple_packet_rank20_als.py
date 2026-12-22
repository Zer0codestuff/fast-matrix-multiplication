#!/usr/bin/env python3
"""Exploratory falsification scout for the common-output three-MM2 packet."""
import numpy as np
from pathlib import Path
import json
from itertools import product
from scipy.linalg import solve

def main():
 L=Path('verify-D1046-DPS48-all-ring-336-Eisenstein.json')
 A=np.array([[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],np.float64)
 B=np.array([[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],np.float64)
 C=np.array([[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]],np.float64)
 shape=[12,12,8]
 Z=[np.zeros((21,k))for k in shape]
 for i in range(3):
   Z[0][7*i:7*i+7,4*i:4*i+4]=A
   Z[1][7*i:7*i+7,4*i:4*i+4]=B
   if i!=1:Z[2][7*i:7*i+7,:4]=C
   if i!=0:Z[2][7*i:7*i+7,4:]=C
 T=np.einsum('ti,tj,tk->ijk',*Z)
 rng=np.random.default_rng(72260)
 Q=[np.moveaxis(T,j,0).reshape(shape[j],-1)for j in range(3)]
 best=1e6;r=20
 try:
  for i in range(64):
   if i<36:
      j=i%21;k=0.005 if i<21 else 0.08
      F=[np.delete(M,j,axis=0)+k*rng.normal(size=(20,M.shape[1]))for M in Z]
   else:F=[rng.normal(size=(r,n))/np.sqrt(n)for n in shape]
   for it in range(3200):
      lam=max(1e-10,1e-5*0.999**it)
      for a in range(3):
         b,c=sorted([j for j in range(3)if j!=a])
         D=np.einsum('ti,tj->tij',F[b],F[c]).reshape(r,-1)
         K=D@D.T;K[np.diag_indices(r)]+=lam
         F[a]=solve(K,D@Q[a].T,assume_a='pos',check_finite=False)
      N=np.maximum(np.stack([np.linalg.norm(M,axis=1)for M in F]),1e-30)
      d=np.prod(N,axis=0)**(1/3)
      F=[M*(d/n)[:,None]for M,n in zip(F,N)]
      if it%100==0 or it==3199:
         err=np.linalg.norm(np.einsum('ti,tj,tk->ijk',*F)-T)
         if err<best:
            best=err;np.savez('scout-D1049-DPS48-three-packet-rank20-best.npz',A=F[0],B=F[1],C=F[2],residual=err)
            print('best',i,it,err,np.max(d),flush=True)
         if err<1e-10:raise StopIteration()
 except StopIteration:pass
 Path('scout-D1049-DPS48-three-packet-rank20-ALS.json').write_text(json.dumps(dict(seed=72260,best_error=best,exact_claim=False),indent=2)+'\n')
if __name__=='__main__':main()
