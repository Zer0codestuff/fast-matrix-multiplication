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
H=json.loads((P/'strassen_nested_quota3_eight_geometry_m0.json').read_text())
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
K={}
for i,(f,w) in enumerate(H['orbits']):
 F0=tuple(f);S=[F0];Q={F0}
 for x in S:
  for p,C in operators:
   y=move(x,p,C)
   if y not in Q:Q.add(y);S.append(y)
 assert len(Q)==w
 for x in Q:assert x not in K;K[x]=i
assert len(K)==95040
perm=[]
for i,(f,w) in enumerate(H['orbits']):
 S={K[move(f,p,C)] for p,C in swap}
 assert len(S)==1
 j=S.pop();assert H['orbits'][j][1]==w
 perm.append(j)
assert all(perm[perm[i]]==i for i in range(len(perm)))
changed=sum(i!=j for i,j in enumerate(perm));print('original representatives exchanged by the extra paired-mode transpose:',changed)
(P/'strassen_nested_quota3_geometry_pair_swap_m0.json').write_text(json.dumps({'perm':perm,'changed':changed},separators=(',',':'))+'\n')
