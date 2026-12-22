#!/usr/bin/env python3
"""Prospect for a sharp dual via exact linear solves for 3+1 CP-point chart."""
from itertools import product
from collections import defaultdict
from pathlib import Path
from random import Random
import json
from prepare_and_replay import bits
def rank3(X):return len({a^b^c for a in (0,X[0]) for b in (0,X[1]) for c in (0,X[2])})==8
def trace3(a,b,c,n):return sum(1 for i,j,k in product(range(n),repeat=3) if a>>(n*i+j)&b>>(n*j+k)&c>>(n*k+i)&1)
RND=Random(892126)
def kernel(rows,d):
 B={}
 for v in rows:
  while v:
   p=v.bit_length()-1
   if p not in B:B[p]=v;break
   v^=B[p]
 L=[]
 for i in range(d):
  if i in B:continue
  x=1<<i
  for p,y in sorted(B.items()):
   if (x&y).bit_count()%2:x^=1<<p
  L.append(x)
 return L
def allv(B,limit):
 if 1<<len(B)<=limit:
  X=[0]
  for x in B:X += [y^x for y in X]
  return X
 return [xor(B[i] for i in bits(RND.getrandbits(len(B)))) for j in range(limit)]
def xor(L):
 x=0
 for u in L:x^=u
 return x
def trans(a,n):
 return sum(1<<(n*j+i) for i in range(n) for j in range(n) if a>>(n*i+j)&1)
def rowpack(n,A):
 u,v,w=A
 q=u^v^w
 mask=(1<<n)-1
 R=[]
 for i in range(n):
  t0=q>>(n*i)&mask
  for j,t in enumerate(A):
   a=t>>(n*i)&mask;R.append((a<<(n*j))^sum(t0<<(n*k) for k in range(3)))
 return R
def matrix_codomain(n,cols):
 return tuple(sum((c>>i&1)<<(k+n*i) for k,c in enumerate(cols)) for i in range(3*n))
def cols_to_triple(n,cols):
 return tuple(sum((c>>(n*j+i)&1)<<(n*i+k) for k,c in enumerate(cols) for i in range(n)) for j in range(3))
def packC(n,A,B):
 d=n*n
 b0=xor(B);a0=xor(A)
 R=[]
 for j in range(3):
  for i0 in range(n):
   for j0 in range(n):
    RA=sum((a0>>(n*k+j0)&1)<<(l*d+n*i0+k) for k in range(n) for l in range(3))
    RA^=sum((A[j]>>(n*k+j0)&1)<<(j*d+n*i0+k) for k in range(n))
    RB=sum((b0>>(n*i0+k)&1)<<(l*d+n*k+j0) for k in range(n) for l in range(3))
    RB^=sum((B[j]>>(n*i0+k)&1)<<(j*d+n*k+j0) for k in range(n))
    R.extend((RA,RB))
 return R
O={}
for n in (2,3):
 d=n*n;mask=(1<<d)-1
 As=product(range(1,1<<d),repeat=3) if n==2 else (tuple(RND.randrange(1,1<<d) for j in range(3)) for k in range(1000))
 hist=defaultdict(int);done=[]
 for A in As:
  if not rank3(A):continue
  hist['A']+=1
  X=allv(kernel(rowpack(n,A),3*n),64)
  if min(1,len(X)) and all(x==0 for x in X):continue
  cols=product(X,repeat=n) if len(X)**n<128 or n==2 else (tuple(RND.choice(X) for _ in range(n)) for j in range(128))
  for col in cols:
   B=cols_to_triple(n,col)
   if not rank3(B):continue
   hist['B']+=1
   for z in allv(kernel(packC(n,A,B),3*d),512 if n==3 else 4096):
    C=tuple(z>>(d*j)&mask for j in range(3))
    if not rank3(C):continue
    hist['C']+=1
    ta=[trace3(a,b,c,n) for a,b,c in product(A,B,C)]
    if len({k%2 for k in ta})!=1:continue
    hist['flat']+=1
    z=(sum(ta)+sum(trace3(a,b,c,n) for a,b,c in zip(A,B,C)))%4
    if (z-2*(ta[0]%2))%4:
     done.append((A,B,C,ta[0]%2,z))
     print('HIT',n,done[-1],flush=True);break
   if done:break
  if done:break
 O[n]={'counts':dict(hist),'witnesses':done}
 print(n,O[n],flush=True)
 if done:break
(Path(__file__).parent/'rank4_diagonal_plus_asymmetric_result.json').write_text(json.dumps(O,indent=2)+'\n')
