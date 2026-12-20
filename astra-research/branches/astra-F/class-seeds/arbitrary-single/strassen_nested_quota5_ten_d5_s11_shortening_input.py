#!/usr/bin/env python3
"""All low-dimensional deletion faces and omitted native dual supports."""
from pathlib import Path
from itertools import combinations
from functools import lru_cache
import json
from strassen_nested_quota3_nine_code_utility import xor,bits
N='strassen_nested_quota5_ten_d5_s11'
F=[list(map(int,l.split()))[:-1] for l in open('strassen_nested_quota3_ten_d5_geometry_m0.in')]
G=[list(map(int,l.split()))[2] for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[:7]]
O=Path(N+'_joint_rank4_embeddings_m0.in').read_text().splitlines();nn=int(O[0])
live={(q,g,h,k,c) for q,g,h,k,c,u in (map(int,l.split()) for l in open(N+'_joint_rank4_embeddings_m0.txt')) if u}
V=[list(map(int,l.split())) for l in O[1:nn+1]]
C0=[list(map(int,l.split())) for l in open('strassen_nested_quota5_ten_complete_codes_m0.txt').read().splitlines()[1:]]
def dy(a,b):return xor(a<<(4*j) for j in bits(b))
def basis(V):
 B=[];span={0}
 for x in V:
  if x not in span:B.append(x);span|={v^x for v in span}
 return B
def space(V):
 Z=[0]
 for x in V:
  if x not in Z:Z+=[p^x for p in Z]
 return Z
def comp(H):
 B=basis(H);assert len(B)==5
 V=[0]
 for x in B:V+=[u^x for u in V]
 d={x:i for i,x in enumerate(V)}
 W=[sum(((i&d[x]).bit_count()%2)<<j for j,x in enumerate(H)) for i in range(32)]
 return W
def subspaces(r,n=5):
 for pivot in combinations(range(n),r):
  I=sum(1<<j for j in pivot)
  pool=[]
  for p in pivot:
   r0=((1<<p)-1)&~I
   K=[];d=r0
   while True:
    K.append(d|(1<<p))
    if not d:break
    d=(d-1)&r0
   pool.append(K)
  from itertools import product
  yield from product(*pool)
whole={r:list(subspaces(r)) for r in range(1,6)}
assert [len(z) for z in whole.values()]==[31,155,155,31,1]
print(nn)
faces={}
for c,*a in V:
 B0=C0[c][17:22];assert len(B0)==5
 D=[sum((u>>j&1)<<i for i,u in enumerate(B0)) for j in range(10)]
 E={}
 for u in range(1,1024):
  U=basis(D[j] for j in bits(u));S=space(U)
  if not U:continue
  big=sum(1<<j for j,x in enumerate(D) if x in S)
  E[big]=U
 # Only spaces that span between 1 and 4 covectors with d≥r+1 can work,
 # since distance 2 forbids an r-dimensional native incidence code on r slots.
 R=[(u.bit_count(),U) for u,U in sorted(E.items()) if len(U)<5 and u.bit_count()>len(U)]
 print(c,*a,len(R),*(x for n,U in R for x in (len(U),n,*U)))
 faces[c]=R
print(6)
for q,f in enumerate(F):
 H=[dy(g,t) for g,m in zip(G,f) for t in bits(m)]
 P=comp(H);assert len(H)==11
 A=[]
 for j,U in whole.items():
  if j==5:continue
  maxd=max((d for c,L in faces.items() for d,E in L if len(E)==j and any(q0==q and c0==c for q0,g,h,k,c0 in live)),default=0)
  for X in U:
   z=0
   for u in X:z|=P[u]
   if z.bit_count()<=maxd:A.append((z.bit_count(),X))
 print(q,len(A),*(x for d,U in A for x in (len(U),d,*U)))
for line in O[nn+1:]:
 v=list(map(int,line.split()))
 if tuple(v[:5]) in live:print(*v)
