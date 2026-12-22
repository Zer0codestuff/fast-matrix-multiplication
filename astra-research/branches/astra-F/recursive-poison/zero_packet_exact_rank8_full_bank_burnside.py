#!/usr/bin/env python3
"""Independent expected orbit counts for fixed one-free-bank CP rank eight."""
from itertools import permutations,combinations,product
from collections import Counter
import json,re
from pathlib import Path
P=Path(__file__).parent
rows=[[30,102,173],[7,25,97,170],[30,45,75,136],[7,25,42,75,139],
      [30,45,75,128],[30,45,75,135],[30,42,76,135],[7,25,42,75,128]]
def bits(x):return [i for i in range(8) if x>>i&1]
def span(E):
 S=[0]
 for x in E:S += [x^u for u in S]
 return set(S)
def codes():
 for r in range(6):
  for P in combinations(range(8),r):
   Z=[]
   for p in P:
    F=[j for j in range(p) if j not in P]
    Z.append([1<<p|sum(1<<j for j in V) for t in range(len(F)+1) for V in combinations(F,t)])
   for E in product(*Z):
    S=span(E)
    if {1<<i for i in range(8)}&S:continue
    yield tuple(sorted(S))
def cycles(p):
 s=set(range(len(p)));c=[]
 while s:
  i=min(s);z=0
  while i in s:s.remove(i);z+=1;i=p[i]
  c.append(z)
 return tuple(sorted(c))
S=[span(E) for E in rows]
T={};N=[Counter() for R in S]
vects=[tuple(bits(x)) for x in range(256)]
for p in permutations(range(8)):
 k=cycles(p)
 def move(x):return sum(1<<p[j] for j in vects[x])
 for j,(B,C) in enumerate(zip(rows,S)):
  if all(move(x) in C for x in B):
   N[j][k]+=1;T[k]=p
counts={}
C=list(codes());assert len(C)==244484
for k,p in T.items():
 trans=[sum(1<<p[j] for j in v) for v in vects]
 counts[k]=sum(tuple(sorted(trans[z] for z in S))==S for S in C)
out={}
for i,G in enumerate(N):
 size=sum(G.values());count=sum(z*counts[k] for k,z in G.items())
 assert count%size==0
 out[i]={'stabilizer':size,'charts':count//size}
t=(P/'zero_packet_exact_rank8_full_bank_result.log').read_text()
assert len(out)==8
for i,h,d in re.findall(r'done (\d+) stabilizer=(\d+) charts=(\d+)',t):
 assert out[int(i)]==dict(stabilizer=int(h),charts=int(d))
print(json.dumps(out,sort_keys=True))
(P/'zero_packet_exact_rank8_full_bank_burnside_result.json').write_text(json.dumps(out,indent=2)+'\n')
