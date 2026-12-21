#!/usr/bin/env python3
"""Deterministic exact checks, not a proof by finite sampling."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
import json

def floor_tau(d): return (isqrt(5*d*d)-d)//2
def bound(n,k,u,v):
    x,y,z=k
    return max(0,x-n*u,y-n*v,z-n*n+u*v)
def variants(k):
    a,b,c=k
    return [(a,b,c),(a,c,b),(b,c,a)]
def brute(n,k):
    return min(bound(n,p,u,v) for p in variants(k) for u,v in product(range(n+1),repeat=2))
def fast(n,k):
    winner=None
    for x,y,z in variants(k):
        lo,hi=-1,n*n
        while hi-lo>1:
            m=(lo+hi)//2
            u=max(0,(x-m+n-1)//n);v=max(0,(y-m+n-1)//n)
            if u*v<=n*n-z+m: hi=m
            else: lo=m
        u=max(0,(x-hi+n-1)//n); v=max(0,(y-hi+n-1)//n)
        test=(hi,u,v,(x,y,z))
        assert bound(n,(x,y,z),u,v)==hi
        winner=test if winner is None else min(winner,test)
    return winner
bin_tests=0
for n in range(1,7):
    for k in product(range(n*n+1),repeat=3):
        assert brute(n,k)==fast(n,k)[0]
        bin_tests+=1

symmetric=0
for n in range(1,201):
    q=floor_tau(n)
    threshold=max(n*q,n*n-(q+1)**2)
    for k in {0,n*n,threshold,max(0,threshold-1),threshold+1,floor_tau(n*n),floor_tau(n*n)+1}:
        assert fast(n,(k,k,k))[0]==max(0,k-threshold)
        symmetric+=1

def fib():
    u,n=1,2; rows=[]; times=0
    for j in range(3,19):
        q=floor_tau(n)
        assert n*n-n*u-u*u==(-1)**(j-1)
        k=floor_tau(n*n)+1
        assert k-max(n*q,n*n-(q+1)**2)==1
        for b in [F(0),F(1,2),F(2,3),F(5,6)]:
            # Exact floor(n**b) via integer powers.
            lo,hi=0,n+1
            while hi-lo>1:
                m=(lo+hi)//2
                if m**b.denominator<=n**b.numerator: lo=m
                else: hi=m
            t=lo
            w=t*n; qq=floor_tau(w); target=floor_tau(w*w)+1
            K=target-max(w*qq,w*w-(qq+1)**2)
            assert K>=1 and K<=2*t*t+2
            # Drop initial small cases where the two nearest template shortages switch.
            if j>=6: assert K*5>=t*t
            times+=1
            if j in (6,12,18): rows.append((j,str(b),w,K))
        u,n=n,u+n
    return times,rows

def local_witness(n,k):
    cost,u,v,(x,y,z)=fast(n,k)
    assert cost<100 and cost>0
    dims=(x,y,z)
    P=list(range(n))
    base=[{(i,j) for i,j in product(P,repeat=2) if j<u},
          {(i,j) for i,j in product(P,repeat=2) if j<v},
          {(i,j) for i,j in product(P,repeat=2) if i>=u or j>=v}]
    core=[set(sorted(S)[:s]) for S,s in zip(base,dims)]
    now=[set(S) for S in core]
    extra=[]; s=isqrt(cost-1)+1
    for i,S in enumerate(now):
        box=product(range(s),range(u,u+s)) if i==0 else product(range(s),range(v,v+s)) if i==1 else product(range(s),range(s))
        t=dims[i]-len(S); crop=set(list(box)[:t])
        assert all(0<=a<n and 0<=b<n for a,b in crop) and not crop&base[i]
        extra.append(crop); S.update(crop); assert len(S)==dims[i]
    def traces(G):
        return {ijk for ijk in product(P,repeat=3)
                if (ijk[0],ijk[1]) in G[0] and (ijk[0],ijk[2]) in G[1]
                and (ijk[1],ijk[2]) in G[2]}
    assert not traces(core)
    U=set()
    for i,T in enumerate(extra):
        W=traces(now[:i]+[T]+core[i+1:])
        assert not U&W
        U.update(W)
    assert U==traces(now)
    return n**6,len(U)

witness=[(n,tuple([floor_tau(n*n)+1]*3)) for n in (8,13,16,19,23,31,37,43)]
witness.extend([(20,(241,249,249)),(27,(450,460,470)),(31,(585,597,600)),(50,(1526,1540,1585))])
coeff=terms=0
for n,k in witness:
    x,y=local_witness(n,k);coeff+=x;terms+=y

f=lambda r:(1+r/4)**2
for i in range(101):
    b=F(i,100);g=2*b/(1+b)
    assert 0<=g<=1 and 1<=f(g)<=F(25,16)
    assert b==g/(2-g)

fib_count,fib_rows=fib()
print(json.dumps(dict(integer_full_censuses=bin_tests,symmetric_formula_cases=symmetric,
    fibonacci_power_choices=fib_count, fibonacci_fixtures=fib_rows,
    exact_coordinate_witnesses=len(witness),coefficient_positions_with_zeros_by_support=coeff,
    nonzero_coefficients=terms,continuum_exponent_algebra=101),indent=2,sort_keys=True))
