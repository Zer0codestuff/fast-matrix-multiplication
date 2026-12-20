"""Arbitrary exact integer rank-one slice exchange, not just seed coloops."""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
from math import comb
import argparse,json,numpy as np
from flint import nmod_mat,fmpq_mat
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--rows',type=int,default=10);P.add_argument('--offset',type=int,default=0);P.add_argument('--depth',type=int,default=3);P.add_argument('--budget',type=int,default=250);a=P.parse_args();MOD=65521
Z=np.loadtxt('C-FMM-223-Ballard-matroid-seed.txt',dtype='int64');rot=Z[:,0];Z=Z[:,1:];A0=np.stack([Z,Z[rot[rot]],Z[rot]],axis=1)
SKIP=set()
for i in [692,693,697,699,700]:
 f=next(Path('.').glob(f'C-FMM-{i}-Ballard-eleven-*-quotient.txt'))
 SKIP.update(int(x.split()[0]) for x in f.read_text().splitlines())
I=[int(s.split()[1]) for s in Path('C-FMM-688-Ballard-eleven-post-koszul.txt').read_text().splitlines() if int(s.split()[1]) not in SKIP];assert len(I)==104

def rank(M):
 return nmod_mat(M.shape[0],M.shape[1],(M.ravel()%MOD).tolist(),MOD).rank()

def prim(T):
 g=int(np.gcd.reduce(T.ravel()));return T//max(g,1)

def concise(T):
 for m in range(3):
  S=np.moveaxis(T,m,0);d=len(S);M=S.reshape(d,-1)
  Q=nmod_mat(d,M.shape[1],(M.ravel()%MOD).tolist(),MOD).transpose();R,r=Q.rref()
  # It suffices to project, even in case the mod-rank underestimates exact rank.
  J=[next(j for j in range(d) if R[ii,j]) for ii in range(r)]
  if not J:return None
  T=np.take(T,J,axis=m)
 return T

@lru_cache(None)
def wedge(d,p):
 I=list(combinations(range(d),p));J={v:i for i,v in enumerate(combinations(range(d),p+1))};out=[]
 for h,S in enumerate(I):
  for i in set(range(d))-set(S):out.append((J[tuple(sorted(S+(i,)))],h,i,(-1)**sum(j<i for j in S)))
 return out

def square_lower(S):
 d,b,c=S.shape
 ii,jj=np.triu_indices(d);off=ii!=jj;R=[]
 for i,j in combinations(range(b),2):
  for k,l in combinations(range(c),2):
   x,y,z,w=S[:,i,k],S[:,j,l],S[:,i,l],S[:,j,k]
   t=x[ii]*y[jj]-z[ii]*w[jj];t[off]+=x[jj[off]]*y[ii[off]]-z[jj[off]]*w[ii[off]]
   if np.any(t):R.append(t)
 if not R:return None
 M=nmod_mat(len(R),len(ii),(np.array(R).ravel()%MOD).tolist(),MOD);N,r=M.nullspace()
 # Search small linear forms killed on the common rank-one scheme. Verified over Q below.
 W=covectors(d,1);WW=W[:,ii]*W[:,jj];WW[:,off]*=2
 Z=np.array([[N[i,j] for j in range(r)] for i in range(len(ii))],dtype='int64').reshape(len(ii),r)
 sels=np.flatnonzero(np.all((WW@Z)%MOD==0,axis=1))
 if not len(sels):return None
 A=fmpq_mat([x.tolist() for x in R]);H,rr=A.rref();width=len(ii)
 piv=[next(j for j in range(width) if H[i,j]) for i in range(rr)]
 for w in sels:
  x=WW[w].tolist()
  for i,j in enumerate(piv):
   h=x[j]
   if h:x=[u-h*v for u,v in zip(x,[H[i,l] for l in range(width)])]
  if not any(x):return dict(square=W[w].tolist(),quadratic_rank=rr)
 return None

def lower(T,g,rng):
 for m in range(3):
  S=np.moveaxis(T,m,0)
  if len(S)>=g:return dict(mode=m,flat=len(S),bound=g)
  if len(S)==g-1:
   assert np.max(np.abs(S))<10**7
   R=square_lower(S)
   if R:return dict(mode=m,test='saturated-square',**R,bound=g)

 for m in range(3):
  S=np.moveaxis(T,m,0);D,b,c=S.shape
  for d in range(D,2,-1):
   p=(d-1)//2;cap=comb(d-1,p);s=(g-1)*cap
   if min(comb(d,p)*b,comb(d,p+1)*c)<=s:continue
   M=np.zeros((comb(d,p+1),c,comb(d,p),b),dtype='int64')
   for trial in range(1+(d!=D)):
    P0=None if d==D else rng.integers(-2,3,(d,D));SS=S if d==D else np.einsum('ij,jbc->ibc',P0,S)
    for i,j,z,f in wedge(d,p):M[i,:,j,:]=f*SS[z].T
    r=rank(M.reshape(M.shape[0]*c,-1))
    if r>s:return dict(mode=m,degree=p,projected=d,test=trial,rank=r,cap=cap,bound=g,projection=None if d==D else P0.tolist())
 return None

@lru_cache(None)
def covectors(d,depth):
 X=[]
 for n in range(1,(d if depth==0 else min(3,d))+1):
  for sub in combinations(range(d),n):
   for signs in product((-1,1),repeat=n-1):
    x=[0]*d
    for i,y in zip(sub,(1,*signs)):x[i]=y
    X.append(x)
 return np.array(X,dtype='int64')

def paircan(V):
 T=prim(V);v=T.ravel();return tuple(v*(1 if v[np.flatnonzero(v)[0]]>0 else -1))

def find(T,m,depth):
 S=np.moveaxis(T,m,0);d,b,c=S.shape;C=covectors(d,depth);M=S.reshape(d,-1)
 assert np.max(np.abs(T))<10**7 # products with d<=9 remain below signed int64
 SS=(C@M).reshape(len(C),b,c);F=SS.reshape(len(C),-1);P=np.argmax(F!=0,axis=1);R=P//c;Q=P%c;I=np.arange(len(C));u=SS[I,:,Q];v=SS[I,R,:];p=F[I,P];
 mask=(p!=0)&np.all(u[:,:,None]*v[:,None,:]==p[:,None,None]*SS,axis=(1,2));O={}
 for i in np.flatnonzero(mask):
  q=paircan(SS[i]);O.setdefault(q,(C[i],prim(u[i]),prim(v[i])))
 return list(O.items())

def proj(T,ax,z):
 pivot=int(np.flatnonzero(z)[0]);S=np.moveaxis(T,ax,0);S=z[pivot]*S-z[:,None,None]*S[pivot];S=np.delete(S,pivot,axis=0)
 return prim(np.moveaxis(S,0,ax))

def solve(T,g,d,mask,native):
 rng=np.random.default_rng(mask);seen=set();cnt=[0,0,0]
 def dfs(T,g,dep):
  if cnt[0]>=a.budget:return None
  T=concise(T)
  if T is None:return None
  ky=(g,T.shape,T.tobytes());
  if ky in seen:return None
  seen.add(ky);cnt[0]+=1
  if True:
   h=lower(T,g,rng)
   if h:return {'test':h,'tensor_shape':T.shape,'path':[]}
  if dep==d:return None
  for m in range(3):
   Q=find(T,m,dep);cnt[1]+=len(Q)
   for dy,(w,u,v) in Q:
    for ax,z in zip([j for j in range(3) if j!=m],(u,v)):
     TT=proj(T,ax,z);cnt[2]+=1;res=dfs(TT,g-1,dep+1)
     if res is not None:
      res['path'].insert(0,dict(contract=m,covector=w.tolist(),kill=ax,vector=z.tolist(),shape=T.shape));return res
  return None
 return dfs(T,g,0),cnt

J=[]
for j,mask in enumerate(I[a.offset:a.offset+a.rows],a.offset):
 ids=[i for i in range(23) if mask>>i&1];U=A0[ids];T=np.einsum('ia,ib,ic->abc',U[:,0],U[:,1],U[:,2]);s,c=solve(T,11,a.depth,mask,U)
 J.append(dict(index=j,mask=mask,ids=ids,certificate=s,counts=c));Path(a.out).write_text(json.dumps(J,indent=2));print('case',j,mask,'certificate',bool(s),'counts',c,flush=True)
