"""Look for path-independent forced pole order on the native rational core."""
from pathlib import Path
from itertools import permutations, product, combinations
from fractions import Fraction as Q
from math import prod
from collections import Counter
import json
p=Path(__file__).parent
D=json.loads((p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json').read_text())['slot_factors']
def v2(v):
 if not v:return 10000
 a,b=abs(v.numerator),v.denominator
 return (a&-a).bit_length()-(b&-b).bit_length()
def val(a,t):
 e,M=a
 return Q(sum(v*prod(x**n for x,n in zip(t,g))for g,v in M),
          prod(x**n for u in t for x,n in [] ) if False else prod(x**n for x,n in zip([q for u in t for q in (u,u-1)],e)))
def dot(A,B,C):
 return sum(A[4*i+j]*B[4*j+k]*C[4*k+i]for i,j,k in product(range(4),repeat=3))
P=[]
for t in [(-1,-1,-1),(-1,1,-1),(3,1,3),(5,1,5),(3,1,5),(-1,3,-1),(5,3,7)]:
 R=[[[val(a,t)for a in x]for x in r]for r in D]
 depth=[sum(min(v2(u)for u in a)for a in r)for r in R]
 T={(i,j,k):dot(R[i][0],R[j][1],R[k][2])for i,j,k in product(range(48),repeat=3)}
 H=[]
 for low in (0,32):
  E=range(low,48)
  for n in (1,2,3):
   sols=[]
   for ix in combinations(E,n):
    b=0;b0=None
    for j in permutations(ix):
     for k in permutations(ix):
      v=sum(v2(T[u])for u in zip(ix,j,k))
      if v<b:b,b0=v,(ix,j,k)
    if b<0:sols.append((b,b0))
   z=min(sols,default=(0,None));H.append((low,n,z))
   print(t,low,n,z,flush=True)
 sj=(32,33,34)
 P.append(dict(t=t,depth_hist=dict(Counter(depth)),m=H))
(p/'scout_F447_original_core_balanced_depth.json').write_text(json.dumps(P,indent=2)+'\n')
