#!/usr/bin/env python3
"""Independent expected orbit counts for ordered bank dimensions at CP length 7."""
from itertools import permutations,combinations,product
from collections import Counter
import json
from pathlib import Path
P=Path(__file__).parent
def b(x):return [i for i in range(7) if x>>i&1]
def rank_basis(n,r):
 # Generate using high-end pivots, reversing F's scan and triangular form.
 for P in combinations(range(n),r):
  R=[tuple((1<<p)|sum(1<<j for j in w) for k in range(p+1)
             for w in combinations([j for j in range(p) if j not in P],k)) for p in P]
  for a in product(*R):
   H=[0]
   for x in a:H += [x^u for u in H]
   if any(x.bit_count()==1 for x in H): continue
   yield tuple(sorted(H))
def cycles(p):
 s=set(range(len(p)));c=[]
 while s:
  i=min(s);z=0
  while i in s:s.remove(i);z+=1;i=p[i]
  c.append(z)
 return tuple(sorted(c))
T={};N=Counter()
for p in permutations(range(7)):
 k=cycles(p)
 T[k]=p;N[k]+=1
assert len(T)==15 and sum(N.values())==5040
Cs={d:list(rank_basis(7,7-d)) for d in range(3,7)}
counts={}
for k,p in T.items():
 trans=[sum(1<<p[j] for j in b(s)) for s in range(128)]
 counts[k]={d:sum(tuple(sorted(trans[z] for z in S))==S for S in L) for d,L in Cs.items()}
O={}
for a in Cs:
 for b1 in Cs:
  for c in Cs:
   if not a<=b1<=c or b1<4:continue
   n=sum(N[k]*f[a]*f[b1]*f[c] for k,f in counts.items())
   assert n%5040==0
   O[f'{a}{b1}{c}']=n//5040
data=dict(total_spaces={d:len(L) for d,L in Cs.items()},orbits=O,orbit_total=sum(O.values()))
print(json.dumps(data,sort_keys=True))
(P/'zero_packet_exact_rank7_burnside_result.json').write_text(json.dumps(data,indent=2)+'\n')
