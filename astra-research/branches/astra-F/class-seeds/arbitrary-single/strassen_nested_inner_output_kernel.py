#!/usr/bin/env python3
"""Verify the common-inner group kernel fixing every output coordinate."""
from itertools import product
from pathlib import Path
from strassen_nested_quota3_anchor_orbits import act,lin
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
G=[tuple(zip(v[::3],v[1::3],v[2::3])) for v in D[8:]]
S={frozenset(g) for g in G};assert len(S)==36
I={frozenset((a,b) for a,b,c in g):g for g in G}
Id=(1,2,4,8);g0=(Id,Id,Id)
gens=[]
for l in Path('strassen_nested_quota2_gauge_line_join_m0.in').read_text().splitlines()[-6:]:
 a,b,*_=map(int,l.split());T=list(map(int,l.split()));A,B=tuple(T[:4]),tuple(T[4:8]);C={}
 for g in G:
  J=[(act(a,A),act(b,B),c) for a,b,c in g];M={(a,b):c for a,b,c in I[frozenset((a,b) for a,b,c in J)]}
  for a,b,c in J:
   t=M[a,b];assert c not in C or C[c]==t;C[c]=t
 E=tuple(C[1<<i] for i in range(4))
 assert all(act(x,E)==y for x,y in C.items()) and len(C)==15
 gens.append((A,B,E))
Q=[g0]; H={g0}
for x in Q:
 for y in gens:
  z=tuple(tuple(act(t,Y) for t in X) for X,Y in zip(x,y))
  if z not in H:H.add(z);Q.append(z)
assert len(H)==216
for X in H:
 assert {frozenset(tuple(act(a,U) for a,U in zip(t,X)) for t in g) for g in G}==S
K=sorted((A,B) for A,B,C in H if C==Id)
assert len(K)==6
print(len(K))
for A,B in K:print(*A,*B)
