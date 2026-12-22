"""Numerical search only on three-row masks with one full output row and two isolated outputs."""
import json
import numpy as np
from itertools import product
from time import time
rng=np.random.default_rng(945)
def make(p,q):
    T=np.zeros((4,4,4))
    for k,j in product(range(2),repeat=2):T[k,2*k+j,j]=1
    T[2,2*p[0]+p[1],2]=1
    T[3,2*q[0]+q[1],3]=1
    return T
def balance(X):
    s=np.linalg.norm(X,axis=1)
    g=(np.prod(s,axis=0))**(1/3)
    X*=np.divide(g,s,out=np.ones_like(s),where=s>1e-14)[:,None,:]
    return X
def run(T,n=15,m=450):
    dims=range(3)
    best=[]
    for h in range(n):
        X=balance(rng.standard_normal((3,4,5)))
        f=(np.einsum('ir,jr,kr->ijk',*X)-T).ravel()
        lam=1e-2
        for t in range(m):
            A,B,C=X
            J=np.hstack([np.einsum('ix,jr,kr->ijkxr',np.eye(4),B,C).reshape(64,20),
                 np.einsum('ir,jx,kr->ijkxr',A,np.eye(4),C).reshape(64,20),
                 np.einsum('ir,jr,kx->ijkxr',A,B,np.eye(4)).reshape(64,20)])
            G=J.T@J
            rhs=J.T@f
            f0=f@f
            good=False
            for z in range(10):
                H=G+lam*np.diag(1+np.diag(G))
                delta=np.linalg.solve(H,rhs).reshape(3,4,5)
                X1=balance(X-delta)
                f1=(np.einsum('ir,jr,kr->ijk',*X1)-T).ravel()
                if f1@f1<f0:
                    X,f=X1,f1;lam=max(1e-16,lam*.35);good=True;break
                else:lam*=3
            if f0<1e-22 or not good:break
        row=dict(r=float(np.linalg.norm(f)),norm=float(np.linalg.norm(X)),iters=t,seed=h)
        best.append((row,X.tolist()))
    best.sort(key=lambda i:i[0]['r'])
    return dict(reports=[x[0] for x in best],factors=best[0][1])
out={}
for p,q in [((0,0),(0,0)),((0,0),(0,1)),((0,0),(1,0)),((0,0),(1,1))]:
    out[str((p,q))]=run(make(p,q))
    print(p,q,out[str((p,q))]['reports'][:2],flush=True)
with open('F686_SMALL_MASK_CP_NUMERICAL.json','w') as f:json.dump(out,f,indent=2)
