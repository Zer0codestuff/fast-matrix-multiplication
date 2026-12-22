#!/usr/bin/env python3
"""Independent near-minimum pivot rank and fixed integral projection diagnostics."""
from itertools import product
from random import Random
from collections import Counter
import json
from pathlib import Path
P=Path(__file__).parent
def add(X,Y,s=1):
 t=Counter(X);t.update({k:v*s for k,v in Y.items()});return {k:v for k,v in t.items() if v}
def atom(A,B,C):
 return {(a,b,c):u*v*w for (a,u),(b,v),(c,w) in product(A.items(),B.items(),C.items())}
def rank(A):
 from fractions import Fraction as F
 L=[list(map(F,x)) for x in A]
 r=0
 for j in range(len(L[0])):
  i=next((k for k in range(r,len(L)) if L[k][j]),None)
  if i is None:continue
  L[i],L[r]=L[r],L[i]
  for k in range(r+1,len(L)):
   s=L[k][j]/L[r][j]
   if s:L[k]=[x-s*y for x,y in zip(L[k],L[r])]
  r+=1
 return r
def near(t):
 # Abstract selected m=R+t+1 dyads; both contractions have the same identity anchor.
 # These fixtures test the block-rank calculation, not existence of every anchor-mask chart.
 R=5; m=R+t+1
 Ac=[];Bc=[];Ao=[];Bo=[]; old=[];new=[]
 for i in range(R):
  a=[int(j==i) for j in range(R)]
  Ac.append(a);Bc.append(a);Ao.append([0]*R);Bo.append([0]*R)
  old.append(1);new.append(int(i>=t+1))
 for i in range(t+1):
  a=[int(j==i) for j in range(R)]
  Ac.append(a);Bc.append(a);Ao.append(a);Bo.append(a)
  old.append(0);new.append(1)
 d=[x-y for x,y in zip(new,old)]
 def mul(A,B,D):return [[sum(D[k]*A[k][i]*B[k][j] for k in range(m)) for j in range(R)] for i in range(R)]
 for f in old,new:assert mul(Ac,Bc,f)==[[int(i==j) for j in range(R)] for i in range(R)]
 assert not any(any(a) for a in mul(Ac,Bc,d))
 rx,ry=rank(mul(Ao,Bc,d)),rank(mul(Ac,Bo,d))
 assert rx==ry==t+1
 return (rx,ry)
rng=Random(716)
n=9;dims=[2,3,2]
# Two arbitrary rank-one core anchors, then distinct dedicated section coordinates in each mode.
A=[[{j:rng.choice((-2,-1,1,2)) for j in range(d)} for d in dims] for t in range(2)]
Pmap=[{}, {}, {}];section=[]
for i in range(3):
 section.append([])
 for t,a in enumerate(A):Pmap[i][(t,t)]=a[i]
 for j in range(dims[i]):
  k=2+sum(dims[:i])+j
  Pmap[i][(k,k)]={j:1};section[i].append((k,k))
def P0(v,i):
 w={}
 for k,s in v.items():w=add(w,Pmap[i].get(k,{}),s)
 return w
def I0(v,i):return {section[i][j]:s for j,s in v.items()}
def split(v,i):
 w=I0(P0(v,i),i)
 assert P0(w,i)==P0(v,i)
 return (w,add(v,w,-1))
for i in range(3):
 for j in range(dims[i]):assert P0(I0({j:1},i),i)=={j:1}
matrix=[];proj={};agg={}
for i,j,k in product(range(n),repeat=3):
 W=[{(i,j):1},{(j,k):1},{(k,i):1}]
 full=atom(*(P0(v,q) for q,v in enumerate(W)))
 proj=add(proj,full)
 for bits in product(range(2),repeat=3):
  C=[split(W[q],q)[b] for q,b in enumerate(bits)]
  if not all(C):continue
  if any(bits):
   assert not all(P0(v,q) for q,v in enumerate(C))
   matrix.append(C)
  else:agg=add(agg,atom(*C))
S={}
for a in A:S=add(S,atom(*a))
assert S==proj
assert agg=={tuple(section[q][j] for q,j in enumerate(word)):v for word,v in S.items()}
# A finite signed Boolean cube test in off-diagonal ker features.
feat=[(0,1),(1,0),(2,3),(3,2)]
assert all(k not in M for k in feat for M in Pmap)
tested=0
for C in rng.sample(matrix,40):
 U={}
 for bits in product(range(2),repeat=4):
  if not any(bits):continue
  R=[]
  for i,V in enumerate(C):
   E={feat[j]:v for j,v in enumerate(bits) if v and feat[j] not in V}
   R.append(add(V,E))
  assert not all(P0(v,q) for q,v in enumerate(R))
  U=add(U,atom(*R),-(-1)**sum(bits));tested+=1
 assert U==atom(*C)
res=dict(intra_list_rank_examples={t:near(t) for t in range(4)},ordinary_square_side=n,
         square_coordinate_terms=n**3,exterior_anchors=len(matrix),independent_cube_anchor_tests=40,coated_terms_individually_annihilated=tested)
print(json.dumps(res,sort_keys=True))
(P/'replay_pivots_projection_result.json').write_text(json.dumps(res,indent=2)+'\n')
