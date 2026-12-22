#!/usr/bin/env python3
"""Exhaust short-width bases over F2. General field result is analytic."""
from itertools import product
from fmm_C1011_companion_kernel_replay import rank

def stacks(z):
    A=[[[v>>(2*i+j)&1 for j in range(2)]for i in range(2)]for v in z]
    H=lambda i,j:[[A[a+b][u][v]for b,v in product(range(j),range(2))]
                  for a,u in product(range(i),range(2))]
    return rank(H(3,2),2),rank(H(2,3),2)
hist={}
for a in range(1,16):
    for b in sorted(set(range(1,16))-{a}):
        for c in sorted(set(range(1,16))-{a,b,a^b}):
            for d in sorted(set(range(1,16))-{a,b,c,a^b,a^c,b^c,a^b^c}):
                r=stacks([a,b,c,d])
                assert max(r)==4
                hist[r]=hist.get(r,0)+1
assert sum(hist.values())==20160
print("PASS",hist)
