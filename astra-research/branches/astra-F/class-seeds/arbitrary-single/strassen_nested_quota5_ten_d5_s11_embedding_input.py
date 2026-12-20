#!/usr/bin/env python3
"""Low-rank masks for exact physical evaluation and constrained augmentations."""
from collections import Counter
from pathlib import Path
from functools import lru_cache
import sys,json
from strassen_nested_quota3_nine_code_utility import bits,xor,rank
d,s=5,11
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')];F=[row[2] for row in D[:7]]
G=[list(zip(row[::3],row[1::3],row[2::3])) for row in D[8:]]
Geo=[list(map(int,l.split())) for l in open('strassen_nested_quota3_ten_d5_geometry_m0.in')]
Raw=[list(map(int,l.split())) for l in open('strassen_nested_quota3_ten_d5_raw_rank2_m0.txt')]
GeomDetail=json.load(open('strassen_nested_quota3_ten_d5_geometry_m0.json'))
assert len(Geo)==len(Raw)==len(GeomDetail)==6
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


from itertools import combinations
def v2(x):return x.bit_count()
name=Path('strassen_nested_quota5_ten_d5_s11')
C=Path('strassen_nested_quota5_ten_complete_codes_m0.txt').read_text().splitlines();assert len(C)==423
R=[]
for l in C[1:]:
 t=list(map(int,l.split()));i,w,a,m,n2,n3,n4=t[:7];Q=t[7:17];B=t[17:22];V=t[22:]
 assert len(B)==5 and len(V)==n2+n3+n4 and all(not xor(Q[j] for j in bits(u)) for u in B+V)
 d0=a-5-rank(sum(1<<j for j in J) for J in combinations(range(a),3) if not xor(sorted(set(Q))[j] for j in J))
 assert d0>=0
 R.append((i,a,m,n2,n3,len(V),B,V,d0))
print('F93 full rectangle viable codes',sum(d0>=4 for *_,d0 in R))
with Path(str(name)+'_embeddings_m0.in').open('w') as F0:
 print(C[0],file=F0)
 for i,a,m,n2,n3,n,B,V,d0 in R:print(i,a,m,n2,n3,n,*B,*V,file=F0)
 for i,((*f,w),u,(F0X,w0,dmax)) in enumerate(zip(Geo,Raw,GeomDetail)):
  assert u[:8]==f+[w] and F0X==f and w0==w;gRank2=set(u[8:])
  H=[dy(c,p) for c,m in zip(F,f) for p in bits(m)]
  B=basis(H);assert len(B)==5
  P=[(off,m,L) for off,m,L in zip((sum(v.bit_count() for v in f[:e]) for e in range(7)),(2**v.bit_count()-1 for v in f),(local(v) for v in f))]
  rect=[]
  for e in combinations(range(7),3):
   if xor(F[j] for j in e):continue
   for a,b in combinations(range(1,16),2):
    if (a^b)<b:continue
    D0={(j,x) for j in e for x in (a,b,a^b)}
    if all(f[j]>>x&1 for j,x in D0):
     z=sum(1<<r for r,(j,x) in enumerate((j,x) for j in range(7) for x in bits(f[j])) if (j,x) in D0);rect.append(z)
  assert bool(rect)==(dmax==9)
  M=[0,0,0]
  for v in range(1,32):
   p=xor(B[j] for j in bits(v))
   if p in gRank2 and all(not p&z for z in rect):M[0]|=1<<v
   for k,t in enumerate(rank_domains(tuple(L[p>>off&m] for off,m,L in P)),1):
    if t and (k==2 or all(not p&z for z in rect)):M[k]|=1<<v
  E=[i for i,*_,d0 in R if not rect or d0>=4]
  print(i,w,M[1],M[2],M[0],len(E),*E,file=F0)
  print('geom',i,dmax,'word masks',*(v.bit_count() for v in M),'candidates code',len(E),'distance',min(xor(B[j] for j in bits(v)).bit_count() for v in range(1,32)))
