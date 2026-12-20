#!/usr/bin/env python3
"""Low-rank masks for exact physical evaluation and constrained augmentations."""
from collections import Counter
from pathlib import Path
from functools import lru_cache
import sys,json
from strassen_nested_quota3_nine_code_utility import bits,xor,rank
d,s=6,11
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')];F=[row[2] for row in D[:7]]
G=[list(zip(row[::3],row[1::3],row[2::3])) for row in D[8:]]
Geo=[list(map(int,l.split())) for l in open('strassen_nested_quota3_corrected_geometry_d6_s11_b5-6_m0.txt')]
Raw=[list(map(int,l.split())) for l in open('strassen_nested_quota4_ten_d6_s11_raw_rank2_m0.txt')]
assert len(Geo)==len(Raw)==4673
R3=json.load(open('strassen_nested_quota3_nine_d6_rank3_outer_incidence_bound.json'))['maximal_rank_profiles']
R4=json.load(open('strassen_nested_quota4_rank4_outer_profile_union_m0.json'))['rank4_maximal']
@lru_cache(None)
def rank_domains(q):
 return tuple(any(all(x<=y for x,y in zip(q,R)) for R in S) for S in (R3,R4))
def dy(a,b):return xor(b<<(4*j) for j in bits(a))
U=[]
for g in G:
 Y=[dy(a,b) for a,b,c in g]
 U.append([rank((z>>(4*j))&15 for j in range(4)) for z in (xor(Y[i] for i in bits(m)) for m in range(128))])
@lru_cache(None)
def local(f):
 I=[f0 for f0 in bits(f)];R=[9]*(1<<len(I))
 for g,K in zip(G,U):
  J={c:j for j,(a,b,c) in enumerate(g)}
  if not set(I)<=J.keys():continue
  C=tuple(J[c] for c in I)
  for m,r in enumerate(K):
   a=sum((m>>j&1)<<i for i,j in enumerate(C))
   if R[a]>r:R[a]=r
 assert max(R)<=4;return R
def basis(V):
 H={};B=[];pats=[]
 for x in V:
  z=x;y=1<<len(B)
  while z:
   j=z.bit_length()-1
   if j not in H:H[j]=(z,y);B.append(x);break
   a,b=H[j];z^=a;y^=b
 for x in V:
  z=x;y=0
  while z:
   j=z.bit_length()-1;a,b=H[j];z^=a;y^=b
  pats.append(y)
 return [sum((v>>j&1)<<i for i,v in enumerate(pats)) for j in range(len(B))]

from strassen_nested_quota3_nine_code_utility import xor
name=Path('strassen_nested_quota4_ten_d6_s11')
from itertools import combinations
R0=[(E,(1<<a)|(1<<b)|(1<<(a^b))) for E in combinations(range(7),3) if not xor(F[j] for j in E) for a,b in combinations(range(1,16),2) if a^b>b]
assert len(R0)==105
from collections import Counter
cut=Counter()
C=Path('strassen_nested_quota4_ten_complete_codes_m0.txt').read_text().splitlines();assert len(C)==201
with Path(str(name)+'_embeddings_m0.in').open('w') as F0:
 print(C[0],file=F0)
 for l in C[1:]:
  t=list(map(int,l.split()));i,w,a,n2,n3,n4=t[:6];Q=t[6:16];B=t[16:22];V=t[22:]
  assert len(B)==6 and len(V)==n2+n3+n4 and all(not xor(Q[j] for j in bits(u)) for u in B+V)
  print(i,a,max(Counter(Q).values()),n2,n3,len(V),*B,*V,file=F0)
 for i,((*f,w),u) in enumerate(zip(Geo,Raw)):
  assert u[:8]==f+[w];R=set(u[8:])
  H=[dy(c,p) for c,m in zip(F,f) for p in bits(m)]
  B=basis(H);assert len(B)==6
  if any(all(f[e]&M==M for e in E) for E,M in R0):cut['rectangle']+=1;continue
  if any(xor(B[j] for j in bits(v)).bit_count()<=1 for v in range(1,64)):cut['distance']+=1;continue
  cut['alive']+=1
  P=[(off,m,L) for off,m,L in zip((sum(v.bit_count() for v in f[:e]) for e in range(7)),(2**v.bit_count()-1 for v in f),(local(v) for v in f))]
  M=[0,0,0]
  for v in range(1,64):
   p=xor(B[j] for j in bits(v))
   if p in R:M[0]|=1<<v
   for k,t in enumerate(rank_domains(tuple(L[p>>off&m] for off,m,L in P)),1):
    if t:M[k]|=1<<v
  print(i,w,M[1],M[2],M[0],file=F0)

print('geometry cuts',dict(cut))
