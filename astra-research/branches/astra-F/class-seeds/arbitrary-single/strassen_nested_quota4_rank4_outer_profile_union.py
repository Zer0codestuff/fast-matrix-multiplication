#!/usr/bin/env python3
"""Complete safe component-rank skyline for corrective matrices of rank at most four."""
import json
from pathlib import Path
from itertools import permutations
from strassen_nested_quota3_anchor_orbits import lin,act
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()]
F=D[:7]
G={frozenset(zip(l[::3],l[1::3],l[2::3])) for l in D[8:]}
perm=[]
for p in permutations(range(7)):
 try:A,B,C=[lin([t[m] for t in F],[F[i][j] for i in p]) for j,m in enumerate((1,0,2))]
 except AssertionError:continue
 assert {frozenset((act(b,A),act(a,B),act(c,C)) for a,b,c in g) for g in G}==G
 perm.append(p)
assert len(perm)==6
C4={tuple(4*(j==i) for j in range(7)) for i in range(7)}
for stem in ['strassen_nested_quota4_rank4_outer_invertible_atlas_m0','strassen_nested_quota4_rank4_outer_singular_atlas_r2_m0','strassen_nested_quota4_rank4_outer_singular_atlas_r3_m0']:
 for l in Path(stem+'.txt').read_text().splitlines():
  a,*b=l.split();assert a=='profile' and len(b)==7;C4.add(tuple(map(int,b)))
def move(C,p):
 Q=[0]*7
 for i in range(7):Q[p[i]]=C[i]
 return tuple(Q)
C4|={move(c,p) for c in C4 for p in perm}
C3=set()
for r in (1,2,3):
 for l in open(f'strassen_nested_quota3_rank3_outer_profile_allranks_r{r}.txt'):
  if l.startswith('rank '):C3.add(tuple(map(int,l.split()[1:])))
C3|={move(c,p) for c in C3 for p in perm}
def maximal(C):return {p for p in C if not any(p!=q and all(a<=b for a,b in zip(p,q)) for q in C)}
R4=maximal(C4);R34=maximal(C4|C3);R3=maximal(C3)
print('max exact rank4 upper',len(R4),'rank≤3 upper',len(R3),'rank≤4 upper',len(R34))
for p in sorted(R34):print(p)
Path('strassen_nested_quota4_rank4_outer_profile_union_m0.json').write_text(json.dumps({'rank3_maximal':sorted(R3),'rank4_exact_maximal':sorted(R4),'rank4_maximal':sorted(R34),'swap':perm},separators=(',',':'))+'\n')
