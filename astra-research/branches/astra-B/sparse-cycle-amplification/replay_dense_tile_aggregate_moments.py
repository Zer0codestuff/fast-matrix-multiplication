#!/usr/bin/env python3
"""Exact aggregate factorial moments, finite lifts and disjoint macro gauges."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path
import json
from random import Random
S=Counter();rng=Random(882001)
for D in range(2,51):
 ff=factorial(D);v=1
 for r in range(D+1):
  assert v**D>=ff**r
  S['falling_factorial_inequalities']+=1
  if r<D:v*=D-r
# Every random 3-lift of K_2,2 and every pair of actual local subsets.
B,D=2,3;n=B*D;pp=list(permutations(range(D)));nmask=1<<n
keys=list(product(range(B),repeat=2));size=[a.bit_count() for a in range(nmask)]
masklists={j:[a for a in range(nmask) if size[a]==j] for j in range(n+1)}
T=defaultdict(Counter);saved=None
for P in product(pp,repeat=4):
 H=dict(zip(keys,P));neigh=[sum(1<<(D*v+H[u//D,v][u%D]) for v in range(B)) for u in range(n)]
 Hists=defaultdict(Counter)
 # Test exact repeated constraints r=D and compute all edges for all local sets.
 for u in range(nmask):
  rows=[i for i in range(n) if (u>>i)&1]
  for v in range(nmask):
   x=sum((neigh[i]&v).bit_count() for i in rows)
   ab=(size[u],size[v]);T[ab][x]+=1
   if P==((0,1,2),(0,1,2),(0,1,2),(1,2,0)):Hists[ab][x]+=1
 if Hists:saved=dict(Hists)
 S['lift_count']+=1
assert S['lift_count']==1296 and saved is not None
S['all_subset_pairs_over_all_lifts']=nmask*nmask*S['lift_count']
for (a,b),hist in T.items():
 den=S['lift_count']*comb(n,a)*comb(n,b);assert sum(hist.values())==den
 for k in range(a*b+1):
  v=F(sum(comb(x,k)*nn for x,nn in hist.items() if x>=k),den)
  assert v**D*factorial(D)**k<=comb(a*b,k)**D
  S['unconditioned_exact_all_size_moments']+=1
p=F(5,8)
local={}
for (a,b),hist in saved.items():
 den=comb(n,a)*comb(n,b);assert sum(hist.values())==den
 M=[F(sum(comb(x,k)*nn for x,nn in hist.items() if x>=k),den) for k in range(a*b+1)]
 assert all(v<=comb(a*b,k)*p**k for k,v in enumerate(M))
 local[a,b]=M;S['conditional_seed_all_size_moments']+=len(M)
# Global heterogeneous rectangles, more than old small-size cap; multiply
# exact conditional MGF polynomials because all macro-pair gauges are fresh.
for _ in range(120):
 A=[rng.randrange(n+1) for i in range(2)];B=[rng.randrange(n+1) for i in range(3)]
 if not sum(A)*sum(B):continue
 P=[F(1)]
 for a,b in product(A,B):
  Q=local[a,b];R=[F(0)]*(len(P)+len(Q)-1)
  for i,j in product(range(len(P)),range(len(Q))):R[i+j]+=P[i]*Q[j]
  P=R
 k0=sum(A)*sum(B);assert len(P)==k0+1
 assert all(q<=comb(k0,j)*p**j for j,q in enumerate(P))
 assert sum(v*2**j for j,v in enumerate(P))<=(1+2*p)**k0
 S['heterogeneous_global_rectangles']+=1;S['exact_global_factorial_coefficients']+=len(P)
# Rational arithmetic cutoff worst losses over stated s,m range.
assert 4**200>3**200*2**83
bank=F(211,10000)-(F(20,1000)+F(1,2*120**2))
shared=F(2,10000)-F(81,10000)**2/2
assert bank>0 and shared>0
out={**S,'strict_bank_margin_lower_per_m':str(bank),'strict_shared_margin_lower_per_m':str(shared)}
Path(__file__).with_name('DENSE-TILE-GAUGED-AGGREGATE-MOMENT-WIDE-SEPARATION-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
