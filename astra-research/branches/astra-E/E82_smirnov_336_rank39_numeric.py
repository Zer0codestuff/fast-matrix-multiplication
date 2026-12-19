"""Exploratory nonlocal 39-term scout; never reports numerical data as an algorithm."""
from pathlib import Path
from time import perf_counter
from fractions import Fraction as F
import sys,json
import numpy as np
from scipy.linalg import solve
from E80_smirnov_336_exact_flip import native
p=Path(__file__).resolve().parent
def run(reps,cap):
  Q,T,src=native(22);dim=tuple(Q[j]*Q[(j+1)%3]for j in range(3));r=len(T)-1
  Z=[np.array([[float(z)for z in t[k+1]]for t in T]).T for k in range(3)]
  W=np.array([float(w)for w,*L in T]);s=np.abs(W)**(1/3);Z=[x*s for x in Z];Z[2]*=np.sign(W)
  F0=np.einsum('ir,jr,kr->ijk',*Z,optimize=True);norm=np.linalg.norm(F0)
  flat=[np.moveaxis(F0,k,0).reshape(dim[k],-1)for k in range(3)]
  def renorm(X):
     N=[np.linalg.norm(U,axis=0).clip(1e-14,None)for U in X];c=np.prod(np.stack(N),axis=0)**(1/3)
     return [U*(c/L)for U,L in zip(X,N,strict=True)]
  def val(X):return np.linalg.norm(np.einsum('ir,jr,kr->ijk',*X,optimize=True)-F0)/norm
  rg=np.random.default_rng(907101)
  t0=perf_counter();best=1;D=[]
  for i in range(reps):
     u=i%40 if i<40 else rg.integers(40)
     U=[np.delete(L,u,axis=1)for L in Z]
     v=.015 if i<40 else min(.03+.01*(i-40),.22)
     U=renorm([L+rg.normal(0,v,L.shape)for L in U])
     curr=val(U);prev=curr;good=curr;ss=0
     for it in range(cap):
         V=[x.copy()for x in U]
         for k in range(3):
             a,b=tuple(j for j in range(3)if j!=k)
             A,B=U[a],U[b];G=(A.T@A)*(B.T@B)
             C=flat[k]@np.einsum('ar,br->abr',A,B).reshape(dim[a]*dim[b],r)
             eps=max(1e-13,np.trace(G)*1e-13/r);U[k]=solve(G+eps*np.eye(r),C.T,assume_a='pos',check_finite=False).T
         U=renorm(U)
         if it%11==0:
            rv=val(U)
            if rv<good:good=rv
            if prev-rv<1e-12:ss+=1
            else:ss=0
            prev=rv
            if rv<1e-10 or ss>15:break
            if it>0:
               for α in (1.2,1.55,2.0):
                  E=renorm([β+α*(β-γ)for β,γ in zip(U,V,strict=True)]);z=val(E)
                  if z<rv:
                     U=E;rv=z
                     if rv<good:good=rv
                     break
     q=dict(rep=i,drop=int(u),residual=float(val(U)),iterations=it+1,elapsed=perf_counter()-t0);D.append(q)
     print(q,flush=True)
     if q['residual']<best:
         best=q['residual'];np.savez(p/'E82-smirnov-336-rank39-best.npz',U=U[0],V=U[1],W=U[2],relative_error=best)
     (p/'E82-smirnov-336-rank39-reps.json').write_text(json.dumps(D,indent=2)+'\n')
     if best<1e-10:print('floating candidate only, rational reconstruction not yet attempted',flush=True);return
if __name__=='__main__':run(*map(int,sys.argv[1:]))
