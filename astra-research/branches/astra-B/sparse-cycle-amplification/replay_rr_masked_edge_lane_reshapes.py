#!/usr/bin/env python3
"""Finite exact GF(2) replay of edge-lane identities and rank capacities."""
from pathlib import Path
from collections import Counter
import json, random
rt=Path(__file__).parent
rng=random.Random(9201008)
def rank(V):
 b={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i in b:v^=b[i]
   else:b[i]=v;break
 return len(b)
def matA(edges,w,U,V,C):
 rows=[0]*(len(edges)*w)
 for e in range(len(edges)):
  if not (C>>e&1):continue
  for f,(i,j) in enumerate(edges):
   for l in range(w):
    if U[i]>>l&1:rows[e*w+l]|=V[j]<<(f*w)
 return rows
stats=Counter()
for w in range(1,7):
 for trial in range(28):
  m=2+rng.randrange(5);n=2+rng.randrange(5)
  edges=[(i,j) for i in range(m) for j in range(n) if rng.randrange(3)==0]
  if not edges:edges=[(0,0)]
  Et=len(edges)
  R=[0]*(Et*w);S=R.copy()
  for f,(i,j) in enumerate(edges):
   for l in range(w):
    U=[0]*m;V=[0]*n
    U[i]=V[j]=1<<l
    A=matA(edges,w,U,V,1<<f)
    B=matA([(b,a) for a,b in edges],w,V,U,1<<f)
    R=[a^b for a,b in zip(R,A)]
    S=[a^b for a,b in zip(S,B)]
  assert R==S==[1<<e for e in range(Et*w)]
  stats['identity_tensor_fixtures']+=1
  for k in range(18):
   U=[rng.randrange(1<<w) for _ in range(m)]
   V=[rng.randrange(1<<w) for _ in range(n)]
   if k%3==0:
    i=rng.randrange(m);U=[U[i] if j==i else 0 for j in range(m)]
   if k%3==1:
    i=rng.randrange(n);V=[V[i] if j==i else 0 for j in range(n)]
   C=rng.randrange(1<<Et)
   A=matA(edges,w,U,V,C)
   B=matA([(b,a) for a,b in edges],w,V,U,C)
   expA=rank(U[i] for i,j in edges if V[j])
   expB=rank(V[j] for i,j in edges if U[i])
   if not C:expA=expB=0
   assert rank(A)==expA and rank(B)==expB
   stats['pure_gate_rank_equalities']+=2
   if k%3==0:assert expA<=1;stats['pure_star_controls']+=1
   if k%3==1:assert expB<=1;stats['pure_star_controls']+=1
out=dict(**stats)
print(out)
(rt/'RR-MASKED-EDGE-LANE-FLATTENINGS-NONLOCALITY-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n')
