#!/usr/bin/env python3
"""Check extra mode-pair exchange symmetry, keeping the omitted-output mode fixed."""
from pathlib import Path
from itertools import permutations
import json
from strassen_nested_quota3_anchor_orbits import lin,act,bits
P=Path('.')
D=[list(map(int,l.split())) for l in (P/'strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines()]
F=D[:7];G=[frozenset(zip(l[::3],l[1::3],l[2::3])) for l in D[8:]]
IX={frozenset((a,b) for a,b,c in g):i for i,g in enumerate(G)}
GG=set(G)
K=json.loads((P/'strassen_nested_quota3_nine_d6_filtered_geometry_m0.json').read_text())['orbits']
H=json.loads((P/'strassen_nested_quota3_nine_d6_reduced_geometry_m0.json').read_text())
swap=[]
for p in permutations(range(7)):
 try:A,B,C=[lin([t[m] for t in F],[F[i][j] for i in p]) for j,m in enumerate((1,0,2))]
 except AssertionError:continue
 assert {frozenset((act(b,A),act(a,B),act(c,C)) for a,b,c in g) for g in G}==GG
 swap.append((p,C))
assert len(swap)==6,len(swap)
inner=[]
for l in (P/'strassen_nested_quota2_gauge_line_join_m0.in').read_text().splitlines()[-6:]:
 t=list(map(int,l.split()));A,B=t[:4],t[4:];C={0:0}
 for g in G:
  h=[(act(a,A),act(b,B),c) for a,b,c in g]
  j=IX[frozenset((a,b) for a,b,c in h)]
  D={(a,b):c for a,b,c in G[j]}
  for a,b,c in h:
   u=D[a,b];assert c not in C or C[c]==u;C[c]=u
 assert len(C)==16
 inner.append(tuple(C[1<<i] for i in range(4)))
def move(f,p,C):
 out=[None]*7
 for e,x in enumerate(f):out[p[e]]=sum(1<<act(a,C) for a in bits(x))
 return tuple(out)
operators=[(tuple(range(7)),C) for C in inner]+[(tuple(p),(1,2,4,8)) for p in H['outer']]

p,C=swap[0]
with open('strassen_nested_quota3_nine_d6_center_swap_m0.in','w') as f0:
 print(len(operators),len(K),file=f0)
 for q,B in operators:print(*q,*(act(a,B) for a in range(16)),file=f0)
 for i,f,w,d,s in K:print(i,w,*f,*move(f,p,C),file=f0)
