#!/usr/bin/env python3
"""Integral rank14 Laurent tape for the crossed width-four companion."""
from F761_integral_corner_scout import X13
from collections import defaultdict
from fractions import Fraction
from itertools import product

T=[list(map(dict,t)) for t in X13]
A,B,C=T[5]
assert B.get((12,0))==1 and min(e for i,e in B)==0
assert {(i,x) for (i,e),x in C.items() if e==-2}=={(11,Fraction(-1))}
# Move t^2 from long input to output inside the existing term (no tensor change).
# Add −beta to the rebalanced long input, inducing +beta*x12*c11.
T[5]=[{(i,e-2):x for (i,e),x in A.items()}|{(51,0):Fraction(-1)},
      B,{(i,e+2):x for (i,e),x in C.items()}]
# Remaining scalar product beta*x11*s; use output index 51 as s.
T.append([{(51,0):Fraction(1)},{(11,0):Fraction(1)},{(51,0):Fraction(1)}])
actual=defaultdict(Fraction); raw=raw_neg=0
for A,B,C in T:
    for (i,e),(j,f),(k,g) in product(A,B,C):
        actual[i,j,k,e+f+g]+=A[i,e]*B[j,f]*C[k,g]
        raw+=1;raw_neg+=e+f+g<0
target={(10*w+i,10*i+j,10*w+j,0):Fraction(1) for w in range(1,5)
        for i,j in product((1,2),repeat=2)}
target[51,12,11,0]=Fraction(1)
target[51,11,51,0]=Fraction(1)
assert {q:v for q,v in actual.items() if v and q[-1]<=0}==target
assert all(x.denominator==1 for t in T for f in t for x in f.values())
print('PASS integral Laurent tape',len(T),'products,',raw,'ordered contributions,',raw_neg,
      'raw negatives cancel,',len(target),'target monomials,',
      sum(bool(x) and q[-1]>0 for q,x in actual.items()),'positive residual coefficients.')
