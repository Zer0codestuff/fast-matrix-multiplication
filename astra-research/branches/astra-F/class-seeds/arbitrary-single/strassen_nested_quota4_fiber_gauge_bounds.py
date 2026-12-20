#!/usr/bin/env python3
"""Check common inner GL2^3 gauge action and exact orbits of rank-two-lambda rectangle profiles."""
import json
from itertools import product
from pathlib import Path
from collections import Counter
import sys
m=int(sys.argv[1]) if len(sys.argv)>1 else 0
P=Path('.')
D=[list(map(int,l.split())) for l in (P/f'strassen_nested_quota3_minimal_rank2_rectangle_m{m}.in').read_text().splitlines()]
F=D[:7];G=[list(zip(row[::3],row[1::3],row[2::3])) for row in D[8:]]
L=[list(map(int,l.split())) for l in (P/f'strassen_nested_quota2_gauge_line_join_m{m}.in').read_text().splitlines()[-6:]]
E=[(i,j,i^j) for i in range(1,16) for j in range(i+1,16) if i^j>j]
Ix={frozenset((a,b) for a,b,c in g):i for i,g in enumerate(G)}
assert len(Ix)==36 and len(E)==35
def fx(M,x):
 z=0
 for j,u in enumerate(M):
  if x>>j&1:z^=u
 return z
Ar=[];Cr=[]
for A,B in [(l[:4],l[4:]) for l in L]:
 T=[];C={0:0}
 for g in G:
  u=[(fx(A,a),fx(B,b),c) for a,b,c in g];q=Ix[frozenset((a,b) for a,b,c in u)];T.append(q)
  J={(a,b):c for a,b,c in G[q]}
  for a,b,c in u:
   v=J[a,b]
   assert c not in C or C[c]==v
   C[c]=v
 assert set(T)==set(range(36));assert set(C)==set(range(16));assert set(C.values())==set(range(16))
 assert all(C[a^b]==C[a]^C[b] for a,b in product(range(16),repeat=2))
 Ar.append(T);Cr.append(C)
def partitions(R):
 available=set(R);out=[]
 while available:
  a=min(available);todo=[a];seen={a}
  while todo:
   p=todo.pop();*I,e,h,u,v,w=p
   for A,C in zip(Ar,Cr):
    D=tuple(sorted(C[x] for x in E[e]));e0=E.index(D);h0=9
    q=(*I,e0,h0,A[u],A[v],A[w])
    assert q in R,q
    if q not in seen:seen.add(q);todo.append(q)
  assert 216%len(seen)==0
  out.append([a,len(seen)]);available.difference_update(seen)
 return out
Q={}
for l in (P/'strassen_nested_quota4_rank2_affine_fibers_m0.txt').open():
 a,b,c,p,q,r,f,g,j,n,v,h,count=map(int,l.split())
 if (a,b,c,p,q,r)==(0,1,5,1,8,9):Q[(f,g,j)]=v
Y=(1,8,9)
A=[j for j,x in enumerate(G) if set(Y)<={c for a,b,c in x}]
assert len(A)==6
moves=[B for B,C in zip(Ar,Cr) if {C[x] for x in Y}==set(Y)]
# The listed six maps are generators, not necessarily themselves E stabilizers.
# Move through the full orbit of (E, gauge triple), then retain exactly canonical E.
Z={}
for q,v in Q.items():
 todo=[(Y,*q)];seen=set(todo)
 for p,a,b,c in todo:
  for T,C in zip(Ar,Cr):
   D=tuple(sorted(C[x] for x in p));s=(D,T[a],T[b],T[c])
   if s not in seen:seen.add(s);todo.append(s)
 for p,a,b,c in seen:
  if p==Y:
   x=(a,b,c)
   assert x not in Z or Z[x]==v
   Z[x]=v
assert set(Z)==set(product(A,repeat=3))
h=Counter(Z.values());print('canonical gauge triples by maximum affine-incidence dimension',h)
(P/'strassen_nested_quota4_fiber_gauge_bounds_m0.json').write_text(json.dumps({'plane':Y,'rectangle_leaves':[0,1,5],'states':[(p,v) for p,v in sorted(Z.items())]},separators=(',',':'))+'\n')
