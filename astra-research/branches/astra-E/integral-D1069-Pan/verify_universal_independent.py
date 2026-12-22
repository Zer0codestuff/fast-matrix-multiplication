#!/usr/bin/env python3
"""Independent stdlib integer Laurent coefficient replay; shared denominators cleared literally."""
from chart import *
from math import comb
from itertools import product
from collections import defaultdict

def mul(A,B):
    C=defaultdict(int)
    for x,u in A.items():
        for y,v in B.items():C[tuple(map(sum,zip(x,y)))]+=u*v
    return {i:c for i,c in C.items()if c}
def pol(d):
    t=[]
    for a,b in zip(d[::2],d[1::2]):
        t.append([(a+j, comb(b,j)*(-1 if (b-j)%2 else 1))for j in range(b+1)])
    return {tuple(u[0]for u in x):math.prod(u[1]for u in x)for x in product(*t)}
def main():
    D=[tuple(max(s[a][i][0][k]for s in S0 for i in range(16))for k in range(6))for a in range(3)]
    H0=pol(tuple(map(sum,zip(*D,strict=True))))
    M=[defaultdict(int)for _ in range(16**3)]
    n=0
    for s in S0:
        X=[]
        for a,L in enumerate(s):
            X.append([(i,mul(dict((tuple(p),u)for p,u in h),pol(tuple(x-y for x,y in zip(D[a],e)))))for i,(e,h)in enumerate(L)if h])
        for (i,A),(j,B),(k,C)in product(*X):
            z=M[(16*i+j)*16+k]
            for p,c in mul(mul(A,B),C).items():z[p]+=c
            n+=1
    for i,j,k in product(range(16),repeat=3):
        expect=H0 if i%4==j//4 and j%4==k//4 and k%4==i//4 else {}
        B={k:v for k,v in M[(16*i+j)*16+k].items()if v}
        assert B==expect
    info=dict(format=(4,4,4),coefficients=4096,full_polynomial_residual=0,
        numerator_denominators=D,rank1_monomial_packets=n,exact=True,D1069_SHA=SH)
    print(json.dumps(info,indent=2))
if __name__=='__main__':
    import math
    main()
