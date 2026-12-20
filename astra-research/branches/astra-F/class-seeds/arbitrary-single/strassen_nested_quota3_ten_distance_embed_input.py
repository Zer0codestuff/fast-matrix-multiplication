#!/usr/bin/env python3
"""Low-rank masks for exact physical evaluation and constrained augmentations."""
from collections import Counter
from pathlib import Path
from functools import lru_cache
import sys,json
from strassen_nested_quota3_nine_code_utility import bits,xor,rank
d,s=map(int,sys.argv[1:]);assert (d,s) in ((6,12),(6,13),(7,12))
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')];F=[row[2] for row in D[:7]]
G=[list(zip(row[::3],row[1::3],row[2::3])) for row in D[8:]]
K=Path(f'strassen_nested_quota3_corrected_geometry_d{d}_s{s}_distance_m0')
Geo=[list(map(int,l.split())) for l in K.with_suffix('.txt').open()]
Raw=[list(map(int,l.split())) for l in Path(str(K)+'_rank2.txt').open()]
assert len(Geo)==len(Raw)
A={}
if d==6:
 for t,i,f,w,B,Q,h in json.load(open('strassen_nested_quota3_ten_d6_distance_augmented_m0.json')):
  if t==s:A[i]=(f,w,B,Q)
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
Q=json.load(open('strassen_nested_quota3_ten_full_codes_m0.json'))['orbits'];assert len(Q)==28
assert all(len(x['formal_image_basis'])==7 for x in Q)
out=Path(f'strassen_nested_quota3_ten_d{d}_s{s}_embeddings_m0.in')
n=Counter()
with out.open('w') as F0:
 print(len(Q),file=F0)
 for i,a in enumerate(Q):
  L=(a['weight2'],a['weight3'],a['weight4'])
  print(i,len(a['occupancy']),*map(len,L),*a['formal_image_basis'],*(x for A0 in L for x in A0),file=F0)
 for i,((*f,w),u) in enumerate(zip(Geo,Raw)):
  assert u[:8]==f+[w];R=set(u[8:])
  H=[dy(c,p) for c,m in zip(F,f) for p in bits(m)];assert len(H)==s
  B0=basis(H);assert len(B0)==d
  if d==6:
   fa,wa,E,extra=A[i];assert (f,w)==(fa,wa)
   assert {xor(u for j,u in enumerate(B0) if m>>j&1) for m in range(64)}=={xor(u for j,u in enumerate(E) if m>>j&1) for m in range(64)}
  else:extra=[0]
  P=[(off,m,L) for off,m,L in zip((sum(v.bit_count() for v in f[:e]) for e in range(7)),(2**v.bit_count()-1 for v in f),(local(v) for v in f))]
  for j,a in enumerate(extra):
   raw=[xor(u for j,u in enumerate(B0+[a] if d==6 else B0) if v>>j&1) for v in range(128)]
   assert len(set(raw))==128
   L=[v for v in range(1,128) if raw[v] in R];r=rank(L)
   n['all chart']+=1
   if r<3:n['rank2 thin']+=1;continue
   M=[sum(1<<v for v in L),0,0]
   for v,p in enumerate(raw[1:],1):
    for k,t in enumerate(rank_domains(tuple(L[p>>off&m] for off,m,L in P)),1):
     if t:M[k]|=1<<v
   print(i,j,w,r,*(z for m in M for z in (m&((1<<64)-1),m>>64)),file=F0)
print(dict(n))
