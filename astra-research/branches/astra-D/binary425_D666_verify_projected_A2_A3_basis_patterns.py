from itertools import combinations_with_replacement,combinations,permutations
from pathlib import Path
import json
G=[]
for a,b,c in permutations(range(1,8),3):
 if c==a^b:continue
 G.append([((a if j&1 else 0)^(b if j&2 else 0)^(c if j&4 else 0))for j in range(8)])
assert len(G)==168
def canon(P,Q):
 return min((tuple(sorted(G0[x]for x in P)),tuple(sorted(G0[x]for x in Q)))for G0 in G)
out={};multisets=raw=0
for S in combinations_with_replacement(range(1,8),11):
 if not all(sum((u&a).bit_count()%2 for a in S)>=5 for u in range(1,8)):continue
 multisets+=1
 J=[i for i,a in enumerate(S) if a&1]
 for ii in combinations(J,5):
  P=tuple(S[i]for i in ii);I=set(ii);Q=tuple(S[i]for i in range(11)if i not in I)
  key=canon(P,Q);out[key]=out.get(key,0)+1;raw+=1
old=json.load(open('binary425-D486-A-fibre2-projected-code-orbits.json'))
R={canon(x['active'],x['remaining'])for x in old}
print(dict(raw_multisets=multisets,marked_choices=raw,orbit_count=len(out),D486=len(R),missing=sorted(set(out)-R),extra=sorted(R-set(out))))
assert R==set(out) and len(R)==12
