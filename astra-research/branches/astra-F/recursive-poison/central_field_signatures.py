#!/usr/bin/env python3
"""Check all-field central rank-one exposability by determinant-gcd matroids."""
from fractions import Fraction
from itertools import product,combinations,permutations
from pathlib import Path
from math import gcd
import json
from leaf_exposure import S
def det(M):
 n=len(M)
 if not n:return 1
 v=0
 for p in permutations(range(n)):
  a=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
  for j,k in enumerate(p):a*=M[j][k]
  v+=a
 return v
def minors(A):
 K=[1]
 for n in range(1,5):
  d=0
  for r in combinations(A,n):
   for j in combinations(range(4),n):
    d=gcd(d,det([[x[k] for k in j] for x in r]))
  K.append(d)
 return K
D={}
H=set()
for k in range(3):
 for t in range(64):
  L=[S[j+1][k] for j in range(6) if t>>j&1]
  V=[minors(L),minors(L+[S[0][k]])]
  D[k,t]=V
  H|={m for A in V for m in A if m>1}
assert H<={2}
def rk(A,p):return max(i for i,v in enumerate(A) if v and (not p or v%p))
R={}
for p in (0,2):
 possible={tuple((k,t)) for (k,t),(A,B) in D.items() if rk(B,p)>rk(A,p)}
 W=[]
 for a in product(range(3),repeat=6):
  if all((k,sum((b!=k)<<j for j,b in enumerate(a))) in possible for k in range(3)):W.append(a)
 R[str(p)]={'allowable_single_axis_subsets':len(possible),'possible_coloring':W}
 print('char',p,'subsets',len(possible),'colorings',len(W))
out={'determinant_gcd_nonunits':sorted(H),'other_characteristics_equal_to_char0':True,'cover_data':R}
(Path(__file__).resolve().parent/'central_field_signatures_result.json').write_text(json.dumps(out,indent=2)+'\n')
