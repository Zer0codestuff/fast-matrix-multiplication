#!/usr/bin/env python3
"""All low-dimensional deletion faces and omitted native dual supports."""
from pathlib import Path
from collections import defaultdict
from itertools import combinations
from functools import lru_cache
import json
from strassen_nested_quota3_nine_code_utility import xor,bits
N='strassen_nested_quota4_ten_d6_s11'
F=[list(map(int,l.split()))[:-1] for l in open('strassen_nested_quota3_corrected_geometry_d6_s11_b5-6_m0.txt')]
G=[list(map(int,l.split()))[2] for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[:7]]
O=Path(N+'_embeddings_m0.in').read_text().splitlines();nn=int(O[0])
live={(q,c) for q,w,c,m,u in (map(int,l.split()) for l in open(N+'_embeddings_maskfast_m0.txt')) if u}
V=[list(map(int,l.split())) for l in O[1:nn+1]]
C0=[list(map(int,l.split())) for l in open('strassen_nested_quota4_ten_complete_codes_m0.txt').read().splitlines()[1:]]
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
 B=basis(H);assert len(B)==6
 V=[0]
 for x in B:V+=[u^x for u in V]
 d={x:i for i,x in enumerate(V)}
 W=[sum(((i&d[x]).bit_count()%2)<<j for j,x in enumerate(H)) for i in range(64)]
 return W
def subspaces(r,n=6):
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
assert [len(z) for z in whole.values()]==[63,651,1395,651,63]
faces={};L=defaultdict(set);N0={}
for q,c in live:L[q].add(c)
for c,*_ in V:
 B0=C0[c][16:22];assert len(B0)==6
 D=[sum((u>>j&1)<<i for i,u in enumerate(B0)) for j in range(10)]
 N0[c]=0 not in D
 if not N0[c]:continue
 E={}
 for u in range(1,1024):
  U=basis(D[j] for j in bits(u));S=space(U)
  if not U:continue
  big=sum(1<<j for j,x in enumerate(D) if x in S)
  E[big]=U
 # Only spaces with d≥r+1 can work under the exact distance-two bound.
 faces[c]=[(u.bit_count(),U) for u,U in sorted(E.items()) if len(U)<6 and u.bit_count()>len(U)]
Cs=sorted(faces)
print(len(Cs))
for c in Cs:
 A=C0[c][6:16];R=faces[c]
 print(c,*A,len(R),*(x for n,U in R for x in (len(U),n,*U)))
print(len(L))
for q,C in sorted(L.items()):
 f=F[q];H=[dy(g,t) for g,m in zip(G,f) for t in bits(m)]
 P=comp(H);assert len(H)==11
 A=[]
 limits=defaultdict(int)
 for c in C:
  if c in faces:
   for d,E in faces[c]:limits[len(E)]=max(limits[len(E)],d)
 for j,U in whole.items():
  maxd=limits[j]
  if maxd<=j:continue
  for X in U:
   z=0
   for u in X:z|=P[u]
   if z.bit_count()<=maxd:A.append((z.bit_count(),X))
 print(q,len(A),*(z.bit_count() for z in P),*(x for d,U in A for x in (len(U),d,*U)))
for a in O[nn+1:]:
 q,w,B,A,Z=map(int,a.split())
 V=sorted(c for c in L.get(q,()) if N0[c])
 if V:print(q,w,B,A,Z,len(V),*V)
