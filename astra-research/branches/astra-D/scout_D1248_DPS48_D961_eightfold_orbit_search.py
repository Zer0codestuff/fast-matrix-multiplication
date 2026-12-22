#!/usr/bin/env python3
"""Check if an index-two split of the finite latent symmetry group gives an orbit CP16."""
from pathlib import Path
src=Path('scout_D1235_DPS48_boundary_normalized_even_mod3.py').read_text()
exec(src[:src.index('for x in T.flat:')]);T=np.array(T,dtype=float)
import numpy as np
from itertools import combinations
from scipy.optimize import least_squares
from fractions import Fraction
Q=json.loads(Path('verify-D1247-DPS48-D961-even-target-compact-symmetries.json').read_text())
G=np.array([[[[float(Fraction(t))for t in row]for row in q]for q in x['latent']]for x in Q],float)
qI=np.array([np.linalg.inv(M).T for row in G for M in row]).reshape(8,3,2,2)
def signnorm(X):
 Y=X.copy();h=np.ravel(Y)[next(i for i,t in enumerate(Y.ravel())if abs(t)>1e-10)]
 return Y/h
def gkey(X):return tuple(tuple(np.round(signnorm(x).ravel(),10))for x in X)
index={gkey(x):i for i,x in enumerate(G)}
table=[[index[gkey(G[i]@G[j])]for j in range(8)]for i in range(8)]
Hs=[]
for J in combinations(range(1,8),3):
  S=(0,*J)
  if all(table[i][j]in S for i in S for j in S):Hs.append((S,tuple(i for i in range(8)if i not in S)))
print('subgroups',Hs,flush=True)
rng=np.random.default_rng(1248)
def fun(X,L,piv):
 F=np.array([[1,x] if p==0 else [x,1]for x,p in zip(X,piv)]).astype(X.dtype)
 out=[]
 for U in L:
    V=np.transpose(qI[list(U)]@F[None,:,:,None],(1,2,0,3))[:,:,:,0]
    W=[]
    try:
       for a in range(3):
          b,c=[i for i in range(3)if i!=a]
          M=(V[b][:,None,:]*V[c][None,:,:]).reshape(4,4)
          W.append(np.linalg.inv(M).T)
       Y=np.einsum('ir,jr,kr->ijk',*W)
    except np.linalg.LinAlgError:return (np.ones(64)*1e10).astype(X.dtype),0
    out.append(Y)
 S=out[0]+out[1]
 # Target scalar factor optimized analytically over the real or complex slice.
 w=(np.sum(S*T)/np.sum(S*S))
 return (w*S-T).reshape(64),w
ans=[]
for h,L in enumerate(Hs):
  best=1e10
  for k in range(30):
    piv=[int(v)for v in rng.integers(0,2,size=3)]
    y=rng.uniform(-1.5,1.5,size=3)
    def f(X):return fun(X,L,piv)[0]
    def jac(X):return np.stack([np.imag(f(X+1j*1e-27*np.eye(3)[i]))/1e-27 for i in range(3)],axis=1)
    if np.linalg.norm(f(y))>1e8:continue
    Z=least_squares(f,y,jac=jac,max_nfev=150,ftol=1e-12,gtol=1e-12,xtol=1e-12)
    z=np.linalg.norm(Z.fun)
    if z<best:
       best=z;w=fun(Z.x,L,piv)[1];bestrow=[h,piv,Z.x.tolist(),float(w),float(z)]
       print(bestrow,flush=True)
    if z<1e-9:break
  if best<1e9:ans.append(bestrow)
p=Path('scout-D1248-DPS48-D961-eightfold-orbit-search.json');p.write_text(json.dumps(ans,indent=2)+'\n');print(sha256(p.read_bytes()).hexdigest())
