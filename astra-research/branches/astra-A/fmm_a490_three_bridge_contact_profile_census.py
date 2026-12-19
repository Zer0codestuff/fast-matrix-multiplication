"""Independent-bridge coefficient circuits and contact augmentations up to block/bridge symmetry."""
from pathlib import Path
from itertools import product,permutations
from collections import Counter,defaultdict
import json,sys
C=[(a,b,c,a^b^c)for a,b,c in permutations(range(1,8),3)if a^b^c];G=list(permutations(range(4)));H=list(permutations(range(3)));m=lambda x,p:sum(1<<p[j]for j in range(3)if x>>j&1);MG={p:{x:m(x,p)for x in range(8)}for p in H}
U={};n=0
for L in C:
 sets=[tuple(a for a in range(1,8)if not l&~a)for l in L]
 for P in product(*sets):
  if any(sum(a>>j&1 for a in P)<2 for j in range(3)):continue
  # Lexicographically minimize among joint row permutations and bridge basis relabeling (coordinate permutation only).
  Q=min(tuple(sorted((M[l],M[p])for l,p in zip(L,P)))for M in MG.values());
  U[Q]=U.get(Q,0)+1;n+=1
assert n==7296 and sum(U.values())==7296
Q=[];cnt=Counter()
for x,k in sorted(U.items()):
 L,P=list(zip(*x));n=sum(v.bit_count()for v in P);assert 144%k==0
 Q.append(dict(rows=L,contacts=P,incidences=n,ordered_profiles=k));cnt[n]+=1
print(dict(profiles=len(Q),counts=sorted(cnt.items())),flush=True)
with Path(sys.argv[1]).open('x')as f:json.dump(dict(ordered_total=sum(U.values()),classes=Q,counts=sorted(cnt.items()),scope='Both coefficient circuit and support contacts normalized only by simultaneous physical block permutation and bridge slot permutation. No GL3 mixing of actual distinct rank-one atoms is assumed.'),f,indent=2);f.write('\n')
