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
print(nn)
for c,l in enumerate(O[1:nn+1]):
 E=C0[c];q=Q[c]['quotient'];print(l,*q,len(E),*(z for mask,U in sorted(E.items()) for z in (mask.bit_count(),len(U),*U)))
print(len(R))
cache={}
for (q,j),(a,w,C) in sorted(R.items()):
 F1=F0[q,j];u,_=A[q][-1][a];v=u[:2]
 B0=basis(P[q]);assert len(B0)==5
 # Translate the exact same physical coordinate basis as the original input,
 # whose order follows greedily selected native columns and not the E codeword order.
 H=[dy(g,t) for g,m in zip(G,F[q][0]) for t in bits(m)]
 B=[];D=[]
 for x in H:
  if x not in space(B):B.append(x)
 Z0={xor(x for k,x in enumerate(B) if i>>k&1):i for i in range(32)}
 D=[sum(((i&Z0[x]).bit_count()%2)<<j for j,x in enumerate(H)) for i in (1,2,4,8,16)]
 assert set(D)<=set(P[q]) and len(D)==5
 W=[xor(x for i,x in enumerate(D+v) if j>>i&1) for j in range(128)]
 assert len(set(W))==128
 # Native shortening spaces: budget is the maximum deleted-exterior face present in a live parity code.
 maxd=max((mask.bit_count() for c in C for mask in C0[c]),default=0)
 cachekey=(tuple(W),maxd)
 if cachekey not in cache:
  R0=[0]*2048
  for i,t in enumerate(W):
   if i:R0[t]|=1<<i
  for j0 in range(11):
   for mask in range(2048):
    if mask>>j0&1:R0[mask]|=R0[mask^(1<<j0)]
  L={p:mask.bit_count() for mask,p in sorted(enumerate(R0),key=lambda q:(-q[0].bit_count(),q[0])) if p and mask.bit_count()<=maxd}
  cache[cachekey]=[(d,basis(bits(p))) for p,d in sorted(L.items())]
 V=cache[cachekey]
 print(F1,*(v.bit_count() for v in W),len(C),*C,len(V),*(z for d,U in V for z in (d,len(U),*U)))
