"""Brute-force support profiles, versus 2c+d=9-|union| and four survivors."""
from itertools import combinations as choose, permutations
from collections import Counter
import json
from pathlib import Path
C=Counter()
# Force a common slot labeled 0; union cannot exceed 6.
sets=[frozenset((0,*I))for I in choose(range(1,6),2)]
def canon(S):
 return min((len(A|B|C0),len(A&B&C0),
    tuple(len(x-y)for x,y in [(A&B,C0),(B&C0,A),(C0&A,B)]),
    tuple(len(x-(y|z))for x,y,z in [(A,B,C0),(B,C0,A),(C0,A,B)]))for A,B,C0 in permutations(S))
from itertools import product
for S in product(sets,repeat=3):
    R=canon(S)
    if any(len(S[i]&S[(i+1)%3])==len(S[i]&S[(i+2)%3])==1 for i in range(3)):continue
    if len(set(S))==1:continue
    C[R]+=1
assert set(C)=={(4,1,(1,1,1),(0,0,0)),(4,2,(0,0,1),(0,1,0)),
                (5,1,(0,1,1),(1,1,0)),(5,2,(0,0,0),(1,1,1))}
o=[(k,v)for k,v in sorted(C.items())]
print(o)
with Path('FMM-A1636-three-slot-circuit-overlap-profiles.json').open('x')as file:json.dump(o,file,indent=2)
