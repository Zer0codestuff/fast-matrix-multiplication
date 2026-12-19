"""Find nontrivial one-term reallocations between the two Ballard subtargets."""
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse,json,math
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--prime',type=int,default=65521)
P.add_argument('--min-size',type=int,default=4);P.add_argument('--projections',type=int,default=3);P.add_argument('--max-move',type=int,default=1);a=P.parse_args();p=a.prime
def kosz(T,d):
 m,b,c=T.shape;J=list(combinations(range(m),d));K={z:i for i,z in enumerate(combinations(range(m),d+1))}
 X=np.zeros((len(K)*c,len(J)*b),dtype=np.int64)
 for j,u in enumerate(J):
    for i in range(m):
        if i in u:continue
        k=K[tuple(sorted(u+(i,)))]
        X[k*c:k*c+c,j*b:j*b+b]=(-1)**sum(v<i for v in u)*T[i].T
 return X%p
def rank(X):
 X=X.copy()%p;r=0;inds=[]
 for j in range(X.shape[1]):
    ids=np.flatnonzero(X[r:,j])
    if len(ids)==0:continue
    i=r+ids[0];X[[i,r],j:]=X[[r,i],j:]
    v=X[r,j:]*pow(int(X[r,j]),-1,p)%p
    X[r+1:,j:]=(X[r+1:,j:]-X[r+1:,j,None]*v[None,:])%p
    r+=1;inds.append(j)
    if r==X.shape[0]:break
 return r,inds
F,U=seed()
T1=np.concatenate([np.repeat(F[:,None,:],3,axis=1)]+[np.roll(U[:3],i,axis=1) for i in range(3)])
T2=np.concatenate([np.roll(U[3:],i,axis=1) for i in range(3)])
fac=np.concatenate((T1,T2))
terms=np.einsum('ia,ib,ic->iabc',fac[:,0],fac[:,1],fac[:,2])
S1=tuple(range(len(T1)));S2=tuple(range(len(T1),len(T1)+len(T2)))
def rot(i,j):
 if i<2:return i
 if i<len(T1):
    d,r=divmod(i-2,3);return 2+((d+j)%3)*3+r
 d,r=divmod(i-len(T1),4);return len(T1)+((d+j)%3)*4+r
rng=np.random.default_rng(196)
def scout(T,stop):
  I=[]
  for j in range(3):
    R,V=rank(np.moveaxis(T,j,0).reshape(9,81).T)
    I.append(V)
  bound=max(map(len,I))
  O=dict(dims=list(map(len,I)),flatten_lower_bound=bound)
  if bound>stop:return O
  T=T[np.ix_(*I)]
  Ks=[]
  for m in range(3):
    X=np.moveaxis(T,m,0)
    for d in sorted({min(len(X),j) for j in (3,5,7,9)},reverse=True):
      if d<3:continue
      z=(d-1)//2
      R=0
      for k in range(a.projections if d<len(X) else 1):
        Y=(np.einsum('ia,abc->ibc',rng.integers(-2,3,size=(d,len(X)),dtype=np.int64),X) if d<len(X) else X)
        v,_=rank(kosz(Y,z));r=math.ceil(v/math.comb(d-1,z));R=max(R,v);bound=max(bound,r)
        if bound>stop:break
      Ks.append((m,d,z,R))
      if bound>stop:break
    if bound>stop:break
  O.update(Koszul=Ks,lower_bound=max(bound,O['flatten_lower_bound']))
  return O

out=[];cnt={}
d=json.loads(Path('C-FMM-222-Ballard-cross-four-scout.json').read_text())
for l in Path('C-FMM-223-Ballard-matroid-corank-four-to-nine.txt').read_text().splitlines():
 n,mask,*rr=map(int,l.split())
 if n>a.max_move or n<a.min_size:continue
 V=tuple(i for i in range(23) if (mask>>i)&1)
 assert len(V)==n
 goal=n-1
 D=scout(terms[list(V)].sum(axis=0),goal)
 k=(n,D.get('lower_bound',D['flatten_lower_bound']))
 cnt[k]=cnt.get(k,0)+1
 if k[1]<n:
    out.append(dict(ids=V,goal=goal,result=D));print(V,k,D['dims'],flush=True)
 if sum(cnt.values())%250==0:print('processed',sum(cnt.values()),'hist',cnt,flush=True)
Path(a.out).write_text(json.dumps(dict(hist=[(list(k),v) for k,v in sorted(cnt.items())],survivors=out),indent=2))
