#!/usr/bin/env python3
"""Exact integer blocks of rank48 single-child fourth propagation after fixed-output twirl."""
from verify_D823_DPS48_stochastic_rounding_variance import load
from itertools import combinations_with_replacement,product
from collections import defaultdict
from pathlib import Path
import numpy as np
import json
from math import isqrt
from math import prod

D=list(combinations_with_replacement(range(16),2)); DI={p:i for i,p in enumerate(D)}
P=np.array(D,dtype=np.int64); M=len(D)

def set_up():
 H=defaultdict(list)
 for i,(a,b) in enumerate(D):
  for j,(c,d) in enumerate(D):
   m=(1<<(a//4))^(1<<(b//4))^(1<<(4+a%4))^(1<<(4+b%4))^(1<<(4+c//4))^(1<<(4+d//4))^(1<<(8+c%4))^(1<<(8+d%4))
   H[m].append(i*M+j)
 H=[np.array(H[x],dtype=np.int64)for x in sorted(H)]
 layer=np.zeros(M*M,dtype=np.int64);offset=layer.copy()
 for k,h in enumerate(H):layer[h]=k;offset[h]=np.arange(len(h))
 return H,layer,offset

def perms(r,s,t):
 def pairs(x):
  return np.array([DI[tuple(sorted((x[a],x[b])))] for a,b in D],dtype=np.int64)
 l=pairs([4*r[i]+s[j] for i,j in product(range(4),repeat=2)])
 q=pairs([4*s[i]+t[j] for i,j in product(range(4),repeat=2)])
 return (l[:,None]*M+q[None,:]).reshape(-1)

def transposition(a,b):
 p=list(range(4));p[a],p[b]=p[b],p[a];return p

def apply(A,H,layer,offset,perm):
 O=[]
 for h in H:
  b=perm[h];ii=offset[b];j=layer[b[0]]
  assert all(layer[b]==j) and len(A[j])==len(h)
  O.append(A[j][np.ix_(ii,ii)])
 return O

def main():
 H,K,J=set_up();T=load();I=list(range(4));
 U,B,W=[np.array([v[i] for v in T],object) for i in range(3)]
 for Z in [U,4*B,4*W]:assert all(x.denominator==1 for x in Z.flat)
 U=np.asarray(U,np.int64);B=np.asarray(4*B,np.int64)
 # load() stores the cyclic CA leg; reconstruct in physical output A-row/B-col order.
 W=np.asarray(4*W[:,[4*q+p for p,q in product(range(4),repeat=2)]],np.int64)
 n0=(U*U).sum(axis=1);n1=(B*B).sum(axis=1)
 U=U[:,P[:,0]]*U[:,P[:,1]];B=B[:,P[:,0]]*B[:,P[:,1]]
 A=[np.zeros((len(h),len(h)),np.int64)for h in H]
 gamma=256*W**2*n0[:,None]*n1[:,None]
 def ceiling_root(k):
  a=isqrt(int(k));return a+int(a*a<k)
 ww=np.array([ceiling_root(k)for k in gamma.flat],np.int64).reshape(W.shape)
 w=np.sum(W**4*ww,axis=1)
 for a,h in zip(A,H):
   X=U[:,h//M]*B[:,h%M]
   a+=X.T@(w[:,None]*X)
 assert max(np.max(abs(a)) for a in A)<(1<<40)
 den=4**8*256
 # Reynolds over the physical output stabilizer: factor Sn into right (or left) transposition cosets.
 for axis,begin in [(0,0),(1,0),(2,0)]:
  for end in range(begin+1,4):
   B=[a.copy() for a in A]
   for pos in range(begin,end):
    z=[I,I,I];z[axis]=transposition(pos,end)
    for a,b in zip(B,apply(A,H,K,J,perms(*z))):a+=b
   A=B;den*=end-begin+1
 assert den==16*864*4**8*256
 mult=np.array([1+(a!=b)for a,b in D],np.int64)
 mult=(mult[:,None]*mult[None,:]).reshape(-1)
 ans=[]
 for a,h in zip(A,H):
  sig=np.sqrt(mult[h]);num=(sig[:,None]*a*sig[None,:])/den
  v=np.linalg.eigvalsh(num);ans.append(v[-1])
 print('blocks',len(H),'largest',sorted(ans,reverse=True)[:30],flush=True)
 for j in np.argsort(ans)[-10:][::-1]: print(j,len(H[j]),ans[j],flush=True)
 np.savez('scout-D834-twirl-weighted-fifth-blocks.npz',den=den,mult=mult,**{'b'+str(j):a for j,a in enumerate(A)},**{'h'+str(j):h for j,h in enumerate(H)})
if __name__=='__main__':main()
