#!/usr/bin/env python3
"""All deleted-ext rank faces and exact shortening spaces on augmented seven-word traces."""
from collections import defaultdict, Counter
from pathlib import Path
import json
from strassen_nested_quota3_nine_code_utility import xor,bits
N='strassen_nested_quota3_ten_d5';Q=json.load(open('strassen_nested_quota3_ten_full_codes_m0.json'))['orbits']
F=json.load(open(N+'_geometry_m0.json'))
G=[list(map(int,l.split()))[2] for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[:7]]
A=json.load(open(N+'_gauged_augmentations_m0.json'))
Z=json.load(open(N+'_rectangle_intersect_parity_m0.json'))
O=Path(N+'_s11_embeddings_m0.in').read_text().splitlines();nn=int(O[0])
assert nn==28
F0={(q,j):l for l in O[nn+1:] for q,j,*x in [list(map(int,l.split()))]}
R={(q,j):(a,w,C) for q,j,a,w,C in Z['charts']}
assert sum(len(v[2]) for v in R.values())==8334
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
P=[comp([dy(g,t) for g,m in zip(G,f) for t in bits(m)]) for f,w,d in F]
C0=[]
for c in range(nn):
 f=Q[c];B=f['formal_image_basis'];D=[sum((u>>j&1)<<i for i,u in enumerate(B)) for j in range(10)]
 E={}
 if 0 not in D:
  for u in range(1,1023):
   U=basis(D[j] for j in bits(u));S=space(U)
   if not U:continue
   big=sum(1<<j for j,x in enumerate(D) if x in S)
   if big<1023:E[big]=U
 C0.append(E)

for j,l in enumerate(open(N+'_augmented_shortening_fast_m0.in')):
 if j<=nn+1:
  print(l,end='');continue
 v=list(map(int,l.split()));q,x,w,k=v[:4];A0,b,C=R[q,x]
 u,h=A[q][-1][A0];assert h>0
 H=[dy(g,t) for g,m in zip(G,F[q][0]) for t in bits(m)]
 B=[]
 for t in H:
  if t not in space(B):B.append(t)
 D={xor(x for k,x in enumerate(B) if i>>k&1):i for i in range(32)}
 E=[sum(((i&D[x]).bit_count()%2)<<j for j,x in enumerate(H)) for i in (1,2,4,8,16)]
 W=[xor(x for i,x in enumerate(E+u[:2]) if j>>i&1) for j in range(128)]
 assert len(set(W))==128
 assert [x.bit_count() for x in W]==v[10:138]
 print(*v[:10],*W,*v[138:])
