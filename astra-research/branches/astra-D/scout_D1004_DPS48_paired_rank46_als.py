#!/usr/bin/env python3
"""Numerical falsification/search only for 23 simultaneous graded product representatives."""
from pathlib import Path
import numpy as np,json
from itertools import product
from fractions import Fraction
from time import perf_counter
par=[p for p in product(range(2),repeat=3)if sum(p)%2==0]
def init():
 E=json.loads(Path('scout-D1003-DPS48-paired-graded-pencils.json').read_bytes())
 A=np.array([float(Fraction(v))for t in E['transformed_factor_matrices']for u in t for v in u]).reshape(24,3,4,4).transpose(1,0,2,3)
 B=np.stack([A.reshape(3,24,16)[:,:,[4*i+j for i in range(4)for j in range(4)if (i>=2)^(j>=2)==q]]for q in range(2)],axis=1)
 T=np.stack([np.einsum('ti,tj,tk->ijk',*(B[a,q]for a,q in enumerate(p)))for p in par])
 return B,T
def norm(X):
 v=np.linalg.norm(X.reshape(3,2,X.shape[2],8).transpose(0,2,1,3).reshape(3,X.shape[2],16),axis=2)
 h=np.prod(np.maximum(v,1e-50),axis=0)**(1/3)
 return X*(h/np.maximum(v,1e-50))[:,None,:,None]
def pred(X):
 return np.stack([np.einsum('ti,tj,tk->ijk',*(X[a,q]for a,q in enumerate(p)))for p in par])
def run(omit,rng,noi,n,T,B):
 X=np.delete(B,omit,axis=2).copy()
 if noi:X+=rng.normal(0,noi,X.shape)
 X=norm(X);t=perf_counter();N=np.linalg.norm(T);best=np.linalg.norm(pred(X)-T)/N
 H=X.copy()
 for it in range(n):
  # Update + and − blocks in each axis by their two exact linear least-squares subproblems.
  for a in range(3):
   b,c=[i for i in range(3)if i!=a]
   for q in range(2):
    K=[];W=[]
    for i,p in enumerate(par):
     if p[a]!=q:continue
     K.append(np.einsum('ti,tj->ijt',X[b,p[b]],X[c,p[c]]).reshape(64,-1))
     W.append(T[i].transpose(b,c,a).reshape(64,8))
    J=np.vstack(K);E=np.vstack(W)
    # The ridge is only to choose a stable local step, not part of the tensor objective.
    D=J.T@J;s=1e-9*max(float(np.trace(D))/len(D),1e-12)
    C=np.linalg.solve(D+s*np.eye(len(D)),J.T@E+s*X[a,q])
    X[a,q]=C
  X=norm(X)
  err=np.linalg.norm(pred(X)-T)/N
  if err<best:best=err;H=X.copy()
  if it%1000==0 or it+1==n or best<1e-12:print(omit,noi,it,best,'coeff',np.max(np.abs(X)),flush=True)
  if best<1e-12:break
 return best,H,X,float(perf_counter()-t)

if __name__=='__main__':
 import argparse
 P=argparse.ArgumentParser()
 P.add_argument('--omit',type=int,nargs='+',default=[0,5,16,19,23]);P.add_argument('--iterations',type=int,default=3000);P.add_argument('--noise',type=float,default=0.0)
 U=P.parse_args();B,T=init();out=[];r=np.random.default_rng(92);best=10
 for i in U.omit:
  e,H,X,seconds=run(i,r,U.noise,U.iterations,T,B)
  print('checkpoint',i,e,seconds,flush=True)
  out.append([i,e,seconds])
  if e<best:
   best=e
   np.savez_compressed('scout-D1004-DPS48-paired-rank46-best.npz',factors=H,residual=pred(H)-T,residual_relative=e)
  Path('scout-D1004-DPS48-paired-rank46-als.json').write_text(json.dumps(dict(runs=out,noise=U.noise,iters=U.iterations),indent=2)+'\n')
