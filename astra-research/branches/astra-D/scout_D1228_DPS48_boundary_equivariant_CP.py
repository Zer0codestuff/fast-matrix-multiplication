#!/usr/bin/env python3
"""Real/complex exploratory equivariant coupled CP rank16/rank15."""
import numpy as np
from itertools import product
from pathlib import Path
from fractions import Fraction
import json,sys
from scipy.linalg import lstsq
P=Path('scout-D1227-DPS48-boundary-involution-blocks.json')
D=json.loads(P.read_text())
T=np.array([[[float(Fraction(t))for t in r]for r in p]for p in D['target']])
U0=[(np.array(x)[:,:,0]+1j*np.array(x)[:,:,1]).T for x in D['numerical_reps']]
target=T.copy();S=np.array([0]*4+[1]*4)
g0=int(sys.argv[1])if len(sys.argv)>1 else 0
family=sys.argv[2]if len(sys.argv)>2 else '16'
r=int(family)//2 # 8 pairs, or 7 pairs plus one sign-fixed product.
fixed=(0,0,0)if '--fixed000'in sys.argv else (0,1,1)if '--fixed011'in sys.argv else (1,0,1)if '--fixed101'in sys.argv else (1,1,0)
Masks=[np.ones(8,bool)for _ in range(3)]if r==8 else [S==fixed[j]for j in range(3)]
Allowed=np.fromfunction(lambda i,j,k:((i//4+j//4+k//4)%2)==0,(8,8,8),dtype=int)
e0=[np.stack([S==e for e in range(2)])for a in range(3)]
e1=[np.stack([((S[:,None]+S[None,:])%2).ravel()==e for e in range(2)])for a in range(3)]
def F(U):return np.einsum('ir,jr,kr->ijk',*U)
def solve(U,steps,unit='real'):
 nd=U[0].shape[1]
 amp=np.ones(nd);amp[:r]=2
 C=Allowed.astype(float)
 V=[np.moveaxis(T,j,0).reshape(8,64)for j in range(3)]
 best=1e9;bestU=None
 for it in range(steps):
    for a in range(3):
       q=[i for i in range(3)if i!=a];b,c=[U[j]for j in q]
       A=(b[:,None,:]*c[None,:,:]).reshape(64,nd)*amp
       U[a]=np.zeros((8,nd),dtype=b.dtype)
       for z in range(2):
          B=A[e1[a][z]]
          m=nd if nd==r or fixed[a]==z else r
          U[a][np.ix_(e0[a][z],np.arange(m))]=np.linalg.lstsq(B[:,:m],V[a][np.ix_(e0[a][z],e1[a][z])].T,rcond=1e-12)[0].T
    scales=[np.linalg.norm(x,axis=0)for x in U]
    w=np.exp(np.sum(np.log(np.maximum(scales,1e-30)),axis=0)/3)
    for a in range(3):U[a]*=(w/np.maximum(scales[a],1e-30))
    if it%20==0 or it+1==steps:
       E=np.linalg.norm(C*F([U[0]*amp,*U[1:]])-T)
       if E<best:best=E;bestU=[x.copy()for x in U]
       if E<1e-11:break
 return best,bestU,it
def refine(U,num=140):
 nd=U[0].shape[1]
 amp=np.ones(nd);amp[:r]=2
 fit=[np.ones((8,nd),bool)for _ in range(3)]
 if nd>r:
    for a in range(3):fit[a][:,-1]=Masks[a]
 for a in [1,2]:
    J=np.argmax(np.abs(U[a]),axis=0);p=U[a][J,np.arange(nd)].copy()
    if any(abs(p)<1e-14):return 1e9,U,0
    U[a]/=p;U[0]*=p;fit[a][J,np.arange(nd)]=False
 ii=[np.nonzero(x)for x in fit]
 M=[]
 for a,(ih,ip) in enumerate(ii):
    E=np.zeros((8,8,8,len(ih)),dtype=U[0].dtype)
    for j,i in enumerate(ih):
       h=[slice(None)]*4;h[a]=i;h[-1]=j;E[tuple(h)]=amp[ip[j]]
    M.append(E)
 f=lambda V:(F([V[0]*amp,*V[1:]])-T)[Allowed]
 z=1.
 for it in range(num):
    R=f(U);old=np.linalg.norm(R)
    if old<1e-11:break
    C=[]
    for a in range(3):
       W=M[a].copy()
       for b in range(3):
          if b==a:continue
          s=[1]*4;s[b]=8;s[-1]=W.shape[-1]
          W*=U[b][:,ii[a][1]].reshape(s)
       C.append(W[Allowed])
    K=np.concatenate(C,axis=1);v,_,rr,_=lstsq(K,-R,cond=1e-9,lapack_driver='gelsy')
    j=0;E=[]
    for a,gg in enumerate(fit):
       w=np.zeros_like(U[a]);n=int(gg.sum());w[gg]=v[j:j+n];j+=n;E.append(w)
    z=min(1.,z*2);ok=False
    while z>1e-12:
       W=[x+z*y for x,y in zip(U,E)]
       if np.linalg.norm(f(W))<old:U=W;ok=True;break
       z*=.5
    if not ok:break
 return np.linalg.norm(f(U)),U,it

rng=np.random.default_rng(122801+g0)
for k in range(40):
 if '--complex'in sys.argv:
    if r==8:U=[x*(1+.04*(rng.normal(size=x.shape)+1j*rng.normal(size=x.shape)))for x in U0]
    else:
       j=(g0*40+k)%8;U=[x.copy()for x in U0]
       for a in range(3):
          U[a]=np.c_[np.delete(x:=U[a],j,axis=1),x[:,j]*Masks[a]]
 else:
    if k<20:
       U=[np.real(x*np.exp(1j*.7*rng.normal(size=x.shape[-1])))for x in U0]
       if r==7:
          j=(g0*40+k)%8
          for a in range(3):U[a]=np.c_[np.delete(x:=U[a],j,axis=1),x[:,j]*Masks[a]]
    else:U=[rng.standard_normal((8,r+(r<8)))for _ in range(3)]
 if r==7:
    for a in range(3):U[a][:,-1]*=Masks[a]
 e,X,i=solve(U,3600)
 er,X,j=refine(X)
 print(g0,family,k,e,er,i,j,flush=True)
 if er<1e-9:
    np.savez(f'scout-D1228-r{family}-group{g0}-seed{k}-cx{int(np.iscomplexobj(X[0]))}.npz',*X)
    if er<1e-11:break
