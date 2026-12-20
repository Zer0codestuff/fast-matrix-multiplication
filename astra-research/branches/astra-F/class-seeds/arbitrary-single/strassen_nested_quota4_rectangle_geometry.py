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
R=set()
H=json.loads((P/f"strassen_nested_quota3_eight_geometry_m{m}.json").read_text())
for I in ((0,1,5),(0,2,3),(0,4,6)):
 for e,Y in enumerate(E):
  al=[j for j,x in enumerate(G) if set(Y)<={c for a,b,c in x}]
  if al:R.add((*I,e))
A=[]
while R:
 x=min(R);Q=[x];V={x}
 for p in Q:
  *I,e=p
  for C in Cr:
   z=(*I,E.index(tuple(sorted(C[x] for x in E[e]))))
   if z not in V:V.add(z);Q.append(z)
  for s in H['outer']:
   J=tuple(sorted(s[j] for j in I))
   z=(*J,e)
   if z not in V:V.add(z);Q.append(z)
 print(x,E[x[-1]],len(V))
 A.append((x,len(V)));R.difference_update(V)
assert len(A)==1 and A[0][1]==54
(P/f'strassen_nested_quota4_rectangle_geometry_m{m}.json').write_text(json.dumps(A,separators=(',',':'))+'\n')
