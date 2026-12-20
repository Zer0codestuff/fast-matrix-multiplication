#!/usr/bin/env python3
"""Rank ≤4 profile upper atlases on all 35 triples; include both orientations."""
import json
from itertools import permutations,combinations
from pathlib import Path
from strassen_nested_quota3_anchor_orbits import lin,act
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()];F=D[:7]
G={frozenset(zip(l[::3],l[1::3],l[2::3])) for l in D[8:]}
H=json.load(open('strassen_nested_quota3_nine_d6_reduced_geometry_m0.json'))
swap=[]
for p in permutations(range(7)):
 try:A,B,C=[lin([t[m] for t in F],[F[i][j] for i in p]) for j,m in enumerate((1,0,2))]
 except AssertionError:continue
 assert {frozenset((act(b,A),act(a,B),act(c,C)) for a,b,c in g) for g in G}==G
 swap.append(p)
assert len(swap)==6
moves=[(p,0) for p in H['outer']]+[(p,1) for p in swap]
S=list(combinations(range(7),3));M=[3,5,6,7]
E={};T=[]
for n in (2,3,4):
 F0={u:set() for u in S}
 for p in Path('.').glob(f'strassen_nested_rank{n}_outer_triple_*m0.txt'):
  for l in p.read_text().splitlines():
   tag,*v=l.split();v=list(map(int,v))
   assert tag=='profile' and len(v)==18
   u=tuple(v[:3]);R=v[3:]
   for p,t in moves:
    a=tuple(p[i] for i in u);b=sorted(a);z=[a.index(j) for j in b]
    def remap(m):return sum(((m>>i)&1)<<z[i] for i in range(3))
    val=tuple(R[remap(i)-1] for i in range(1,8))+tuple(R[7+4*(b^t)+M.index(remap(m))] for b in (0,1) for m in M)
    F0[tuple(b)].add(val)
 for u,B in F0.items():
  for x in (1,2,4):B.add(tuple(n if m&x else 0 for m in range(1,8))+tuple(n if m&x else 0 for b in (0,1) for m in M))
  if n>2:B.update(E[n-1][u])
 E[n]={u:sorted(p for p in B if not any(p!=q and all(a<=b for a,b in zip(p,q)) for q in B)) for u,B in F0.items()}
 print(n,'profiles per triple',min(map(len,E[n].values())),max(map(len,E[n].values())),sum(map(len,E[n].values())))
Path('strassen_nested_outer_triple_profile_union_m0.json').write_text(json.dumps({r:[(u,x) for u,x in E[r].items()] for r in E},separators=(',',':'))+'\n')
