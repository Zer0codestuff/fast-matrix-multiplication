"""Generate exact lifted original Laurent coefficients; no truncation on input."""
from collections import Counter
import json
from fractions import Fraction
A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
R=json.load(open('FMM-A679-Smirnov-233-table4-Laurent-error-EXACT.json'))
for block in range(4):
 U=P[0][6*block:6*block+6]
 W=P[2][6*block:6*block+6]
 V=P[1][9*block:9*block+9]if block<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
 with open(f'FMM-A687-multilayer-block{block}.txt','x')as f:
  for T in R['terms']:
   for L,F in zip((W,V,U),T[::-1]):
    Z=Counter()
    for b,S in zip(L,F):
     for i,v in enumerate(b):
      if not v:continue
      for e,c in S:Z[e,i]+=c*v
    Z={k:v for k,v in sorted(Z.items())if v}
    print(len(Z),*(x for (e,i),v in Z.items()for x in (e,i,v)),file=f)
