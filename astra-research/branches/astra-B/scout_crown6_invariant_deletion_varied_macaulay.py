"""Average exact one-duplicate deletion equations over S6 and color swap.
The output is a modular coefficient notebook, not a Q conclusion until
upper-space membership or a rational row certificate is supplied.
"""
from functools import lru_cache
from itertools import product,combinations
from pathlib import Path
import numpy as np
from flint import nmod_mat
import sys,time,json
from certify_crown6_two_exception_deletion_macaulay import C,V,L,N,rcols,build
p=65521;n=12;tt=time.monotonic()
@lru_cache(None)
def mon(d,n=n):
 if n==1:return ((d,),)
 return tuple((i,*q)for i in range(d+1)for q in mon(d-i,n-1))
def encode(x):return sum(int(q)<<(4*i)for i,q in enumerate(x))
@lru_cache(None)
def codes(d):
 U=np.asarray([encode(e)for e in mon(d)],dtype=np.uint64)
 return U
def make_dest(a,b):
 A,B=codes(a),codes(b);D=codes(a+b);I=np.argsort(D)
 U=np.add.outer(A,B)
 z=I[np.searchsorted(D[I],U)]
 assert np.array_equal(D[z],U)
 return z.astype(np.int32)
def canon(z):
 z=z[:,None];A=((z>>np.arange(0,48,8,dtype=np.uint64))&np.uint64(255))
 P=np.sort(A,axis=1);Q=np.sort(((A&15)<<4)|(A>>4),axis=1)
 return np.minimum(np.sum(P<<np.arange(0,48,8,dtype=np.uint64),axis=1),np.sum(Q<<np.arange(0,48,8,dtype=np.uint64),axis=1))
D=d1,d2,d4,d8=[codes(i)for i in (1,2,4,8)]
I11=make_dest(1,1);I22=make_dest(2,2);I44=make_dest(4,4);I21=make_dest(2,1)
@lru_cache(None)
def orbits(d,n=6,j=0):
 L=sorted((a,b)for a in range(13)for b in range(13-a))
 if n==0:return ((),) if d==0 else ()
 return tuple(((a,b),*g)for i,(a,b)in enumerate(L[j:],j)if a+b<=d for g in orbits(d-a-b,n-1,i))
orb=np.unique(canon(np.array([encode(tuple(v for r in X for v in r))for X in orbits(12)],dtype=np.uint64)))
d3=codes(4)
R83={}
def mul(A,B,ind,n):
 Z0=np.bincount(ind.ravel(),weights=np.multiply.outer(A,B).ravel(),minlength=n)
 return Z0.astype(np.int64)%p
Z=np.eye(12,dtype=np.int64)*12
balance=np.asarray([1,-1]*6,dtype=np.int64)
Gm=np.stack([Z[2*i]-balance for i in range(6)]+[Z[2*i+1]+balance for i in range(6)])%p
def trunk(seed):
 rows,_,X0=build(6,seed); F=np.array([[a*x for x in rows[j]]for j,a in C],dtype=np.int64)%p
 cols=rcols(F,p)
 if len(cols)!=101:return None
 M=np.asarray(nmod_mat(F[np.ix_(cols,cols)].tolist(),p).inv().tolist(),dtype=np.int64)
 Z=Gm[:,::-1];X=np.asarray(X0,dtype=np.int64)
 W=X@Z%p; A=X[:,:L].sum(axis=1)%p;B=X[:,L:].sum(axis=1)%p
 H=np.stack((L*X[:,0]-A,L*X[:,L]+A,A+B))%p
 U0=np.stack((X[:,0],X[:,L],A,B)).tolist()
 HH,n0=nmod_mat(U0,p).nullspace()
 if n0!=1:return
 h=(np.array([HH[i,0]for i in range(5)],dtype=np.int64)@W)%p
 E=[]
 for e,f in combinations(H,2):
  T=[]
  for i,j,k in V:
   T.append(((e[j]*f[k]-e[k]*f[j])*W[i]+(e[k]*f[i]-e[i]*f[k])*W[j]+(e[i]*f[j]-e[j]*f[i])*W[k])%p)
  E.append(np.asarray([a*mul(T[j//N],Z[j%N],I11,len(d2))%p for i in cols for j,a in [C[i]]],dtype=np.int64))
 S={}
 for i in range(3):
  B0=E[i].T@M%p
  for j in range(i,3):
   X0=B0@E[j]%p
   S[i,j]=S[j,i]=np.bincount(I22.ravel(),weights=X0.ravel(),minlength=len(d4)).astype(np.int64)%p
 Y=[]
 S0=[]
 for a,b in combinations(range(3),2):
  for c,d in combinations(range(3),2):
   if (a,b)>(c,d):continue
   S0.append((mul(S[a,c],S[b,d],I44,len(d8))-mul(S[a,d],S[b,c],I44,len(d8)))%p)
 for q in (Z[0]-Z[1],Z[6]-Z[7]):
  u0=mul(q%p,q%p,I11,len(d2))
  for j0 in (*range(3,6),*range(9,12)):
   k0=2 if j0<6 else 8
   h0=mul(h,(Z[j0]-Z[k0])%p,I11,len(d2))
   u=mul(u0,h0,I22,len(d3))
   A0=np.flatnonzero(u)
   for j in A0:
    if j not in R83:R83[j]=np.searchsorted(orb,canon(d8+d3[j])).astype(np.int32)
   I0=np.stack([R83[j]for j in A0]).ravel()
   for M0 in S0:
    w=(u[A0,None]*M0[None,:]).ravel()
    Y.append(np.bincount(I0,weights=w,minlength=len(orb)).astype(np.int64)%p)
 return np.stack(Y)

def go(cap):
 print('orbit space',len(orb),time.monotonic()-tt,flush=True)
 O=[];A=[np.asarray(json.loads(Path('B-E35-CROWN6-INVARIANT-DELETION-v3-cap130-p65521.json').read_bytes())['coefficient_rows'],dtype=np.int64)]
 for seed in range(129085,129085+cap):
  R=trunk(seed)
  if R is None:continue
  A.append(R);O.append(seed)
  if len(A)>=4 or seed==129084+cap:
   M,r=nmod_mat(np.vstack(A).tolist(),p).rref();A=[np.asarray(M.tolist()[:r],dtype=np.int64)]
   print(seed,len(O),'rank',r,'elapsed',time.monotonic()-tt,flush=True)
 J=dict(prime=p,rank=r,dimension=len(orb),seeds=O,degree=12,orbit_codes=list(map(int,orb)),coefficient_rows=A[0].tolist())
 Path(f'B-E35-CROWN6-INVARIANT-DELETION-v4-cap{cap}-p{p}.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
if __name__=='__main__':go(int(sys.argv[1])if len(sys.argv)>1 else 60)
