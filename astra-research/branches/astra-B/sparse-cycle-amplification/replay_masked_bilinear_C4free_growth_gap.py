#!/usr/bin/env python3
"""Exact weighted rectangle/collision checks for C4-free growth gap."""
from collections import Counter
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
import random,json
R=random.Random(632687);S=Counter()
for m,n in [(3,4),(5,5),(6,7),(9,9)]:
 for trial in range(50):
  E=set();allpairs=list(product(range(m),range(n)));R.shuffle(allpairs)
  for i,j in allpairs:
   if R.randrange(2) and not any((i,j1) in E and (i1,j) in E and (i1,j1) in E for i1 in range(m) for j1 in range(n) if i1!=i and j1!=j):E.add((i,j))
  X=[F(R.randrange(0,20)) for j in range(m)];Y=[F(R.randrange(0,20)) for j in range(n)]
  if not sum(X) or not sum(Y):continue
  X=[x/sum(X) for x in X];Y=[y/sum(Y) for y in Y]
  P=sum(X[i]*Y[j] for i,j in E);dx=1-sum(x*x for x in X);dy=1-sum(y*y for y in Y)
  assert dx*dy<=4*(1-P)
  assert min(1-max(X),1-max(Y))**2<=4*(1-P)
  S['exact_C4free_weighted_rectangles']+=1
  if trial%11==0:
   ans=sum(X[i]*X[k]*Y[j]*Y[l] for (i,k,j,l) in product(range(m),range(m),range(n),range(n)) if i!=k and j!=l and all(e in E for e in ((i,j),(i,l),(k,j),(k,l))))
   assert ans==0
   S['direct_four_draw_checks']+=1
# The missing condition genuinely matters: uniform on K2,2 is not star concentrated.
X=Y=[F(1,2),F(1,2)];E=set(product(range(2),repeat=2));P=sum(X[i]*Y[j] for i,j in E)
assert P==1 and min(1-max(X),1-max(Y))**2>4*(1-P)
S['fixed_complete_rectangle_falsifier']=1
# Exercise the gamma conversion using rational squares for probabilities and
# amplitude normalizers (square roots exact by design).
for rep in range(200):
 A=[R.randrange(1,12) for _ in range(12)];P=[F(R.randrange(1,21),20)**2 for _ in A]
 val=sum(q* p for q,p in zip(A,P)) # n^2 is any valid lower chosen below the sharp bound
 from math import isqrt
 weighted=sum(a*F(isqrt(p.numerator),isqrt(p.denominator)) for a,p in zip(A,P));n0=weighted
 V=sum(a*a for a in A);gamma=F(V*len(A),n0*n0)-1
 assert gamma>=0 and sum(a*a*(1-p) for a,p in zip(A,P))<=4*V*gamma
 S['exact_weighted_gamma_controls']+=1
(rt:=Path(__file__).parent).joinpath('MASKED-BILINEAR-C4FREE-GROWTH-GAP-REPLAY.json').write_text(json.dumps(S,indent=2)+'\n');print(S)
