#!/usr/bin/env python3
"""Exact integer blocks of rank48 single-child fourth propagation after fixed-output twirl."""
from verify_D823_DPS48_stochastic_rounding_variance import load, sms
from itertools import permutations
from itertools import combinations_with_replacement,product
from collections import defaultdict
from pathlib import Path
import numpy as np
import json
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
 assert (W==np.array(sms(Path("d801-dps-public-4x4x4-accurate_P.sms")),float).T*4).all()
 U=U[:,P[:,0]]*U[:,P[:,1]];B=B[:,P[:,0]]*B[:,P[:,1]]
 A=[np.zeros((len(h),len(h)),np.int64)for h in H]
 for p,q in product(range(4),repeat=2):
  F=perms(transposition(0,p),I,transposition(0,q))
  w=W[:,4*p+q]**4
  for a,h in zip(A,H):
   b=F[h]; X=U[:,b//M]*B[:,b%M]
   a+=X.T@(w[:,None]*X)
 assert max(np.max(abs(a)) for a in A)<(1<<32)
 den=16*4**8
 # Reynolds over the physical output stabilizer: factor Sn into right (or left) transposition cosets.
 for axis,begin in [(0,1),(1,0),(2,1)]:
  for end in range(begin+1,4):
   R=[a.copy() for a in A]
   for pos in range(begin,end):
    z=[I,I,I];z[axis]=transposition(pos,end)
    for a,b in zip(R,apply(A,H,K,J,perms(*z))):a+=b
   A=R;den*=end-begin+1
 assert den==16*864*4**8
 mult=np.array([1+(a!=b)for a,b in D],np.int64)
 mult=(mult[:,None]*mult[None,:]).reshape(-1)
 # Numerical Cholesky only proposes an integer factor. Certification is strict
 # diagonal dominance of the EXACT integer residual of the congruence matrix.
 assert den==27*2**25
 margins=[];L2=2**52; scales=2**26; cap=165/256
 for a,h in zip(A,H):
  diag=(27*165*2**44)//mult[h]
  assert all(diag*mult[h]==27*165*2**44)
  tar=-a*2**27
  tar[np.diag_indices(len(h))]+=diag
  assert np.max(abs(a))<=den and np.max(abs(tar))<=64*L2
  l=np.linalg.cholesky(tar.astype(float)/L2 - np.eye(len(h))*0.0001)
  assert np.max(abs(l))<8
  l=np.rint(l*scales).astype(np.int64)
  # Enough for all products including partial signed dot-sums in int64.
  assert all(sum(int(z)**2 for z in row)<32*L2 for row in l)
  r=tar-l@l.T
  assert (r==r.T).all() and np.max(abs(r))<L2//1024
  dd=(2*np.diag(r)-abs(r).sum(axis=1));assert dd.min()>0
  margins.append(int(dd.min()))
 # Recompute selected entries of the twirl independently by literal 24^3
 # physical permutations. Row/column originally marked 0. Sign expectation
 # equals one for the equal-parity selections (odd parity cannot contribute).
 P0=list(permutations(range(4))); checks=[]
 for ix in [0,1,7,56,224,388]:
  hn=H[ix]; n=len(hn)
  for i,j in [(0,0),(n//3,2*n//3),(n//2,n//2)]:
   t1,t2=hn[i]//M,hn[j]//M;u1,u2=hn[i]%M,hn[j]%M
   a0,b0=D[t1]; a1,b1=D[t2]; c0,d0=D[u1];c1,d1=D[u2]
   val=0
   for r,s,t in product(P0,repeat=3):
    g=lambda k: 4*r[k//4]+s[k%4]
    h=lambda k: 4*s[k//4]+t[k%4]
    X=U[:,DI[tuple(sorted((g(a0),g(b0))))]]*U[:,DI[tuple(sorted((g(a1),g(b1))))]]
    Y=B[:,DI[tuple(sorted((h(c0),h(d0))))]]*B[:,DI[tuple(sorted((h(c1),h(d1))))]]
    val+=int(np.sum((W[:,4*r[0]+t[0]]**4)*X*Y))
   assert val==A[ix][i,j]; checks.append([ix,i,j,val])
 out=dict(dimension=sum(map(len,H)),blocks=len(H),largest_block=max(map(len,H)),
          integer_denominator=den,spectral_upper='165/256',
          min_diagonal_dominance_integer=min(margins), strict_blocks=len(margins),
          explicit_action_identity_checks=checks)
 Path('verify-D827-DPS48-exact-fourth-twirl.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({k:v if k!='explicit_action_identity_checks' else len(v)for k,v in out.items()}),flush=True)
if __name__=='__main__':main()
