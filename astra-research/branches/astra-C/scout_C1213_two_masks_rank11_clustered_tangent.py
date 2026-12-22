#!/usr/bin/env python3
"""Numerical 11-border chart: three shared-B/C polar terms plus eight exact dyads."""
from itertools import product,combinations
import argparse,json,time
from pathlib import Path
import numpy as np
from scout_C1211_two_ranktwo_masks_exact12_and_numeric_11 import start

N=(4,7,7); n=11
ind=np.array([(0,1,0),(0,0,1),(1,2,0),(1,0,2),(2,0,0)]+[(j,j,j) for j in range(3,n)],dtype=np.int64)

def val(X):
 return np.einsum('ir,jr,kr->ijk',*(q[:,ind[:,i]] for i,q in enumerate(X)),optimize=False).reshape(-1)

def jac(X):
 A,B,C=(x[:,ind[:,i]] for i,x in enumerate(X));
 QQ=[np.einsum('ip,jr,kr->ijkpr',np.eye(N[0]),B,C,optimize=False).reshape(np.prod(N),N[0],len(ind)),
     np.einsum('ir,jp,kr->ijkpr',A,np.eye(N[1]),C,optimize=False).reshape(np.prod(N),N[1],len(ind)),
     np.einsum('ir,jr,kp->ijkpr',A,B,np.eye(N[2]),optimize=False).reshape(np.prod(N),N[2],len(ind))];
 return np.concatenate([(q@(ind[:,i,None]==np.arange(n)[None,:])).reshape(np.prod(N),-1) for i,q in enumerate(QQ)],axis=1)

def step(X,u):
 Y=[];j=0
 for Q in X:Y.append(Q+u[j:j+Q.size].reshape(Q.shape));j+=Q.size
 return Y

def fit(X,T,n):
 r=val(X)-T;e=np.linalg.norm(r);J=jac(X);G=J@J.T;Id=np.eye(len(T));lam=max(1e-14,e*.01);a=0
 for k in range(n):
    z=-(J.T@np.linalg.solve(G+lam*Id,r));Y=step(X,z);s=val(Y)-T;f=np.linalg.norm(s)
    if f<e and max(abs(y).max() for y in Y)<1e4:
        X=Y;r=s;e=f;a+=1;lam=max(1e-15,lam*.69)
        if e<1e-11:break
        J=jac(X);G=J@J.T
    else:lam*=3.2
 return X,float(e),a

def seed(Y,R):
 X=[np.zeros((u,n)) for u in N];reg=sorted(set(range(n))-set(R));A,B,C=[q[:,R].copy() for q in Y];bb=int(np.argmax(np.sum(abs(B),axis=1)));cc=int(np.argmax(np.sum(abs(C),axis=1)));
 s=B[bb,:].copy();t=C[cc,:].copy();B/=s;C/=t;A*=s*t
 K=np.max(np.linalg.norm(A,axis=0));d=K**.5 if K else 1
 X[0][:,:2]=A[:,:2]/K;X[0][:,2]=A.sum(axis=1)
 X[1][:,0]=B[:,2];X[2][:,0]=C[:,2];X[1][:,1:3]=K*(B[:,:2]-B[:,2,None]);X[2][:,1:3]=K*(C[:,:2]-C[:,2,None]);
 for q,V in zip(X,Y):q[:,3:]=V[:,reg]
 return X

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--loops',type=int,default=5);a=pa.parse_args()
 _,t0=start();T=t0.reshape(-1);z=np.load('C-FMM-1211-WIP-BEST-MASKED.npz');Y=[z[k] for k in 'ABC'];assert Y[0].shape[1]==11
 R=(4,8,9);rng=np.random.default_rng(1213);out=[];best=10
 for trial in range(a.loops):
    L=tuple(R[i] for i in sorted(range(3),key=lambda j:rng.random())) if trial else R;X=seed(Y,L);
    if trial>1:X=[q+.005*(trial-1)*rng.normal(size=q.shape) for q in X]
    ei=np.linalg.norm(val(X)-T);G,e,k=fit(X,T,1400)
    out.append(dict(trial=trial,R=L,initial=float(ei),residual=e,scale=max(abs(x).max() for x in G),accepted=k));print(out[-1],flush=True)
    if e<best:best=e;np.savez('C-FMM-1213-WIP-TWO-MASK-RANK11-CLUSTERED.npz',A=G[0],B=G[1],C=G[2],residual=e)
    Path('C-FMM-1213-WIP-TWO-MASK-RANK11-CLUSTERED.json').write_text(json.dumps(out,indent=2)+'\n')
    if e<1e-11:break
