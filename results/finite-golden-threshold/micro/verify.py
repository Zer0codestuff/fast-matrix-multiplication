#!/usr/bin/env python3
from math import isqrt
from itertools import product
import json
def qt(n):return (isqrt(5*n*n)-n)//2
def nsqrt_pow(n,p,d):
    low,high=0,n+1
    while high-low>1:
        h=(high+low)//2
        if h**d<=n**p:low=h
        else:high=h
    return low
def counts(n,q):
    B=(n-1)*(q+1); C=n*n-q*(q+1); D=(n-1)**2-(n-1)*q-q*q
    assert C-B-(n-q)==D
    return B,C,D
def coef(n,q):
    B,C,D=counts(n,q);t=max(0,1-D)
    x0=n-1;k=B+1
    P=range(n)
    XY={(i,j) for i,j in product(P,repeat=2) if i==x0 or j<q}
    XZ={(i,j) for i,j in product(P,repeat=2) if i!=x0 and j<q+1}
    XZ.add((x0,0))
    YZ={(i,j) for i,j in product(P,repeat=2) if i>=q or j>=q+1}
    rem=C-k
    assert rem>=0
    kill=[(i,0) for i in range(q,n)][:rem]
    rem-=len(kill)
    YZ.difference_update(kill)
    YZ=set(sorted(YZ)[:len(YZ)-rem])
    assert len(XY)==len(XZ)==len(YZ)==k
    found={(i,j,l) for i,j,l in product(P,repeat=3)
           if (i,j) in XY and (i,l) in XZ and (j,l) in YZ}
    assert len(found)==t and all(i==x0 and l==0 for i,j,l in found)
    # A single fixed edge variable gives a unit diagonal minor of size t.
    assert len({(i,j) for i,j,l in found})==len({(j,l) for i,j,l in found})==t
    return n**6,t
tests=0; brent=terms=0; table=[]
q,n=1,2
for j in range(3,35):
    choices={1,nsqrt_pow(n,1,2),nsqrt_pow(n,4,5)}
    for s in choices:
        N=s*n+1;Q=s*q
        if qt(N)!=Q:continue
        B,C,D=counts(N,Q)
        assert D==s*s*(-1)**(j-1)
        assert max(0,1-D)==(s*s+1 if j%2==0 else 0)
        tests+=1
        if N<=72 and C>=B+1:
            x,y=coef(N,Q);brent+=x;terms+=y
            table.append([j,s,N,B,D,y])
    q,n=n,q+n
print(json.dumps(dict(exact_fibonacci_integer_fixtures=tests,
    coefficient_positions_including_zeros_by_support=brent,
    nonzero_coefficients=terms, small_coordinate_witnesses=table),indent=2,sort_keys=True))
