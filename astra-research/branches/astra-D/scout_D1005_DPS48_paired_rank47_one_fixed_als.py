#!/usr/bin/env python3
"""Numerical 47-product test: 23 pairs plus one parity-fixed product."""
from pathlib import Path
import numpy as np,json
from time import perf_counter
from scout_D1004_DPS48_paired_rank46_als import norm,pred,init,par

def run(omit,pp,rng,noi,n,T,B):
 X=np.delete(B,omit,axis=2).copy()
 Y=np.stack([B[a,q,omit]for a,q in enumerate(pp)])
 if noi:X+=rng.normal(0,noi,X.shape);Y+=rng.normal(0,noi,Y.shape)
 X=norm(X);t=perf_counter();N=np.linalg.norm(T);bidx=par.index(pp)
 def residual(X,Y):
  V=pred(X);V[bidx]+=np.einsum('i,j,k->ijk',*Y)
  return V-T
 best=np.linalg.norm(residual(X,Y))/N
 H=X.copy();K0=Y.copy()
 for it in range(n):
  for a in range(3):
   b,c=[i for i in range(3)if i!=a]
   for q in range(2):
    K=[];W=[];Z=[]
    for i,p in enumerate(par):
     if p[a]!=q:continue
     K.append(np.einsum('ti,tj->ijt',X[b,p[b]],X[c,p[c]]).reshape(64,-1))
     W.append(T[i].transpose(b,c,a).reshape(64,8))
     if q==pp[a]:Z.append(np.outer(Y[b],Y[c]).reshape(64)if p==pp else np.zeros(64))
    J=np.vstack(K);E=np.vstack(W)
    if q==pp[a]:J=np.c_[J,np.concatenate(Z)]
    D=J.T@J;s=1e-10*max(float(np.trace(D))/len(D),1e-12)
    C=np.linalg.solve(D+s*np.eye(len(D)),J.T@E+s*(np.vstack([X[a,q],Y[a]])if q==pp[a]else X[a,q]))
    if q==pp[a]:X[a,q]=C[:-1];Y[a]=C[-1]
    else:X[a,q]=C
  X=norm(X)
  v=np.maximum(np.linalg.norm(Y,axis=1),1e-50);Y*=((np.prod(v)**(1/3))/v)[:,None]
  err=np.linalg.norm(residual(X,Y))/N
  if err<best:best=err;H=X.copy();K0=Y.copy()
  if it%1000==0 or it+1==n or best<1e-11:print(omit,pp,noi,it,best,'coeff',np.max(np.abs(X)),flush=True)
  if best<1e-11:break
 return best,H,K0,float(perf_counter()-t)

if __name__=='__main__':
 import argparse
 P=argparse.ArgumentParser()
 P.add_argument('--omit',type=int,nargs='+',default=[0,5,16,19,23]);P.add_argument('--iterations',type=int,default=3000);P.add_argument('--noise',type=float,default=0.0)
 U=P.parse_args();B,T=init();out=[];r=np.random.default_rng(92);best=10
 for i in U.omit:
  for p0 in par:
   e,H,Y,seconds=run(i,p0,r,U.noise,U.iterations,T,B)
   print('checkpoint',i,p0,e,seconds,flush=True)
   out.append([i,p0,e,seconds])
   if e<best:
    best=e
    np.savez_compressed('scout-D1005-DPS48-paired-rank47-best.npz',factors=H,fixed=Y,fixed_parity=p0,residual_relative=e)
   Path('scout-D1005-DPS48-paired-rank47-als.json').write_text(json.dumps(dict(runs=out,noise=U.noise,iters=U.iterations),indent=2)+'\n')
