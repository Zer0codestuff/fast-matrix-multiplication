#!/usr/bin/env python3
"""Independent AGL(3,2) Burnside check for fixed eight-column affine cube."""
from itertools import permutations,combinations,product
from functools import reduce
from operator import xor
from collections import Counter
import json
from pathlib import Path
P=Path(__file__).parent
def bts(x):return [i for i in range(8) if x>>i&1]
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
for a,b,c in product(range(1,8),repeat=3):
 if a==b or c in (a,b,a^b):continue
 A=[reduce(xor,((a,b,c)[j] for j in bts(x)),0) for x in range(8)]
 for o in range(8):
  p=[t^o for t in A];k=cycles(p);T[k]=p;N[k]+=1
assert sum(N.values())==1344
Cs={d:list(rank_basis(8,8-d)) for d in range(3,9)}
counts={}
for k,p in T.items():
 trans=[sum(1<<p[j] for j in bts(s)) for s in range(256)]
 counts[k]={d:sum(tuple(sorted(trans[z] for z in S))==S for S in L) for d,L in Cs.items()}
O={}
for a in Cs:
 n=sum(N[k]*f[a] for k,f in counts.items());assert n%1344==0
 O[a]=n//1344
data=dict(total_spaces={d:len(L) for d,L in Cs.items()},orbits=O,orbit_total=sum(O.values()))
assert sum(O.values())==533 and sum(map(len,Cs.values()))==244484
print(json.dumps(data,sort_keys=True))
(P/'zero_packet_cp8_affine_code_burnside_result.json').write_text(json.dumps(data,indent=2)+'\n')
