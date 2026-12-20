#!/usr/bin/env python3
"""Complete cohort after the audited pilot; deterministic triple and gauge budget per geometry."""
from itertools import combinations
from collections import defaultdict, Counter
from math import prod
from pathlib import Path
import json
N='strassen_nested_quota4_ten_d6_s11'
F=[list(map(int,l.split())) for l in open('strassen_nested_quota3_corrected_geometry_d6_s11_b5-6_m0.txt')]
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[8:]]
G=[sum(1<<j for j in v[2::3]) for v in D]
S={q for q,c,u in (map(int,l.split()) for l in open(N+'_shortening_m0.txt')) if u}
H=set(json.load(open(N+'_any_triple_046_pilot_m0.json'))['tested_geometry'])
R=defaultdict(list)
for i in S-H:
 *f,w=F[i]
 allowed=[sum(m&k==m for k in G) for m in f]
 cand=[(prod(allowed[j] for j in E),-sum(f[j].bit_count() for j in E),E) for E in combinations(range(7),3) if all(f[j] for j in E)]
 score,s,E=min(cand)
 R[E].append((score,i))
assert sum(map(len,R.values()))==len(S-H)
print('cohort',len(S-H),'gauge placements',sum(score for A in R.values() for score,i in A),'groups',len(R))
J=[]
for E,A in sorted(R.items(),key=lambda x:sum(s for s,i in x[1])):
 t=''.join(map(str,E))
 for j in range(0,len(A),220):
  b=t+'_'+str(j//220+1)
  K=sorted(A)[j:j+220]
  with open(N+'_any_triple_'+b+'_m0.in','w') as Out:
   for s,i in K:print(i,F[i][-1],0,*F[i][:-1],file=Out)
  J.append((b,*E,len(K),sum(s for s,i in K)))
print(*J,sep='\n')
Path(N+'_any_triple_schedule_m0.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
