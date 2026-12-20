#!/usr/bin/env python3
from pathlib import Path
from itertools import combinations
from collections import defaultdict, Counter
import json
N='strassen_nested_quota4_ten_d6_s11'
F=[list(map(int,l.split())) for l in open('strassen_nested_quota3_corrected_geometry_d6_s11_b5-6_m0.txt')]
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[8:]]
G=[sum(1<<j for j in v[2::3]) for v in D]
S={q for q,c,u in (map(int,l.split()) for l in open(N+'_shortening_m0.txt')) if u}
R=defaultdict(list);H=[]
def prod(L):
 p=1
 for x in L:p*=x
 return p
for i in S:
 *f,w=F[i]
 allowed=[sum(m&k==m for k in G) for m in f]
 cand=[(prod(allowed[j] for j in E),-sum(f[j].bit_count() for j in E),E) for E in combinations(range(7),3) if all(f[j] for j in E)]
 score,s,E=min(cand)
 H.append((score,s,i,E))
# Finite first tier; all unexamined geometries remain active.
for score,s,i,E in sorted(H)[:220]:R[E].append(i)
for E,V in sorted(R.items()):
 with open(N+'_any_triple_'+''.join(map(str,E))+'_m0.in','w') as Out:
  for i in V:print(i,F[i][-1],0,*F[i][:-1],file=Out)
print('total live geometries',len(S),'first tier',sum(map(len,R.values())),'triples',[(E,len(V)) for E,V in sorted(R.items())],flush=True)
