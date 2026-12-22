#!/usr/bin/env python3
"""Pair-preserving residual projections over F4 through one-free physical type."""
from itertools import product,combinations
from random import Random
from pathlib import Path
import numpy as np,json
from verify_D948_DPS48_explicit_palette_torus import model

P=np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],np.uint8)
I=np.array([0,1,3,2],np.uint8)
def pw(x,n):
 return 1 if n==0 else P[x,pw(x,n-1)]
def fq(q):assert q.denominator%2;return int(q.numerator)%2
def ev(f,x,y):return np.bitwise_xor.reduce(np.array([P[fq(q),P[pw(x,int(i)),pw(y,int(j))]]for (i,j),q in f.to_dict().items()],np.uint8),initial=0)
def pru(A,B):return np.bitwise_xor.reduce(P[A[..., :, :,None],B[...,None,:,:]],axis=-2)
def R(A,r=False):
 A=np.copy(A);m,n=A.shape;k=0;ii=[]
 for i in range(n):
    z=next((j for j in range(k,m)if A[j,i]),None)
    if z is None:continue
    A[[k,z]]=A[[z,k]];A[k]=P[I[A[k,i]],A[k]]
    Q=A[:,i].copy();Q[k]=0
    A^=P[Q[:,None],A[k,None,:]]
    k+=1;ii.append(i)
    if k==m:break
 return (A,ii) if r else k
def null(A):
 E,cols=R(A,True);n=A.shape[1];b=[j for j in range(n)if j not in cols]
 X=np.zeros((n,len(b)),np.uint8);X[b]=np.eye(len(b),dtype=np.uint8);X[cols]=E[:len(cols),b]
 assert not np.any(pru(A,X))
 return X
def extend(A,F,tup,rng):
 # tf determines available inverse / right inverse exact.
 piv=R(F,True)[1];col=[j for j in range(4)if j not in piv]
 K=np.column_stack((F[:,piv],np.eye(len(piv),dtype=np.uint8)))
 U,r=R(K,True);U=U[:,len(piv):];assert r==list(range(len(piv)))
 E=np.zeros((4,len(piv)),np.uint8);E[piv]=U
 C=null(F)
 B=np.array([rng.randrange(4)for i in range(C.shape[1]*len(piv))],np.uint8).reshape(C.shape[1],-1)
 E^=pru(C,B)
 assert np.array_equal(pru(F,E),np.eye(len(piv),dtype=np.uint8))
 return E
def central(A):
 U=null(A);V=null(A.T).T;M=pru(V,U);d=R(M)
 assert d==2 # transvection V has exactly two trivial summands.
 ids=R(M,True)[1];jds=R(M[:,ids].T,True)[1]
 F=V[jds];E=U[:,ids]
 K,r=R(np.column_stack((pru(F,E),np.eye(2,dtype=np.uint8))),True);assert len(r)==2
 return pru(K[:,2:],F),E
def flatten(R0):
 v=[R(np.moveaxis(R0,i,0).reshape(R0.shape[i],-1))for i in range(3)]
 best=max(v)
 for a in range(3):
    T=np.moveaxis(R0,a,0)
    if T.shape[0]<3:continue
    for i,j,k in combinations(range(T.shape[0]),3):
      X,Y,Z=T[[i,j,k]]
      zero=np.zeros_like(X)
      H=np.block([[zero,Z,Y],[Z,zero,X],[Y,X,zero]])
      best=max(best,(R(H)+1)//2)
      if best>=9:return best,[a,i,j,k,R(H)]
 return best,None
def main():
 E=json.loads(Path('verify-D956-DPS48-exterior-exceptional-divisor.json').read_text())['axes']
 H=json.loads(Path('verify-D1000-DPS48-binary-free-pair-obstruction.json').read_text())['projector_gauge_integer_polynomials']
 M=model();C=[]
 def v0(f,r):return np.bitwise_xor.reduce(np.array([pw(r,i)for i,v in enumerate(f)if int(v)%2],np.uint8),initial=0)
 for a in range(3):
  B={}
  for k in (1,2,3):
    L=[]
    for q in E[a]['slot_limits']:
       d=I[v0(q['den'],k)];assert d
       L.append(np.array([P[d,v0(q1,k)]for q1 in q['num']],np.uint8).reshape(4,4))
    A=np.array([np.bitwise_xor.reduce(np.array([pw(k,i)for (i,j),v in q if j==0 and int(v)%2],np.uint8),initial=0)for q in H[a]],np.uint8).reshape(4,4)
    B[(0,k)]=(L,A)
  for x,y in product((2,3),repeat=2):
    d=P[x,y]
    W=[[[0,0,0,1],[0,0,1,0],[0,d,0,0],[d,0,0,0]],
      [[0,0,0,d],[0,0,d,0],[0,1,0,0],[1,0,0,0]],
      [[0,d,0,0],[1,0,0,0],[0,0,0,d],[0,0,1,0]]]
    Q=np.array(W[a],np.uint8);Q=P[I[P[d,d]],Q]
    L=[]
    for u,v,D in M[a][-1]:
       s=I[ev(D,x,y)];assert s
       f=np.array([ev(f,x,y)for f in u],np.uint8);g=np.array([ev(f,x,y)for f in v],np.uint8)
       L.append(P[s,P[f[:,None],g[None,:]]])
    B[(x,y)]=(L,Q)
  for k,(L,A) in B.items():
    assert np.array_equal(pru(A,A),np.eye(4,dtype=np.uint8))
    # Confirm the unit word bound is still full for every pattern in F4.
    U=np.stack(L);assert R(pru(U[:,None],U[None,:]).reshape(1024,16))==16
  C.append(B)
 O=[];rng=Random(708791)
 for K in product(*(list(B)for B in C)):
   AC=[C[a][k]for a,k in enumerate(K)]
   N=[g^np.eye(4,dtype=np.uint8)for _,g in AC]
   typ=list(map(R,N))
   if sorted(typ)!=[1,1,2]:continue
   cert=None;best=0
   for b in range(3):
    if typ[b]!=1:continue
    a=(b-1)%3;c=(b+1)%3
    F0=null(N[a].T).T;E0=null(N[c]);Fb,Eb=central(N[b])
    for q in range(28):
      Ea=extend(N[a],F0,0,rng);Fc=extend(N[c],E0.T,0,rng).T
      Fs=[None]*3;Es=Fs.copy()
      Fs[a]=F0;Es[a]=Ea;Fs[b]=Fb;Es[b]=Eb;Fs[c]=Fc;Es[c]=E0
      D=[np.stack([np.eye(len(F),dtype=np.uint8),*[pru(pru(F,p),E)for p in L]]) for F,E,(L,g) in zip(Fs,Es,AC)]
      U,V,W=D
      T=np.bitwise_xor.reduce(P[P[U[:, :, :,None,None,None,None],V[:,None,None,:,:,None,None]],W[:,None,None,None,None,:,:]],axis=0)
      T=T.transpose(0,3,2,5,4,1).reshape([D[a].shape[1]*D[(a+1)%3].shape[1]for a in range(3)])
      k,J=flatten(T);best=max(best,k)
      if k>=9:
         cert=dict(center=b,rank_bound=k,minor=J,F=[x.tolist()for x in Fs],E=[x.tolist()for x in Es]);break
    if cert:break
   print(K,typ,best,flush=True)
   O.append(dict(parameters=K,types=typ,certificate=cert,best_lower=best))
 Path('scout-D1030-DPS48-F4-one-free-rank-pairs.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
