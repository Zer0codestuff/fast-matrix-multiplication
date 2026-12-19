#!/usr/bin/env python3
"""Replay saturated fixed-width growing-batch catalyst lower bounds."""
from itertools import product, permutations
from fractions import Fraction
from math import isqrt
import json
from catalyst_radical import dims, sumsquares, measure, valuation, first_prime


def pair(n,r):
    S=[(n,n,n)]*(3+2*r)
    T=[(n+1,n,n-1),(n-1,n+1,n),(n,n-1,n+1),(1,1,1)]
    T += [(n-1,n,n),(n+1,n,n)]*r
    return S,T


def comp(n,g):
    if g==0:
        if n==0:yield ()
        return
    for a in range(1,n-g+2):
        for tail in comp(n-a,g-1):yield (a,)+tail


def test(n,r):
    S,T=pair(n,r);k=3+2*r;p=first_prime(n);s=valuation(n,p)
    assert (len(S),len(T))==(k,k+1) and dims(S)==dims(T)==(k*n*n,)*3
    assert tuple(y-x for x,y in zip(sumsquares(S),sumsquares(T)))==(2*r+3,3,3)
    assert all(valuation(a*b,p)<2*s for a,b,c in T)
    for perm in permutations(range(3)):
        R=measure([tuple(d[i]for i in perm)for d in S])
        Q=measure([tuple(d[i]for i in perm)for d in T])
        assert R=={Fraction(1):k*n*n} and len(Q)>1
        assert sum(Q.values())==sum(x*y for x,y in Q.items())==k*n*n
    for z in range(1,(k+1)//2):
        # Exhaust the feasible cardinalities, not actual catalyst tensors.
        for h in range(1,z+1):
            t=(k+1)*h
            gmin=max(1,t-z);gmax=k*h
            assert gmin<=gmax and all(2*(t-g)<k+1 for g in range(gmin,gmax+1))
    return k


def ceil_cube(x):
    lo,hi=0,1
    while hi**3<x:hi*=2
    while lo+1<hi:
        m=(lo+hi)//2
        if m**3>=x:hi=m
        else:lo=m
    return hi


def run():
    fixtures=sum(bool(test(n,r))for n,r in product(range(2,13),range(15)))
    parts=0
    for n in range(1,16):
        for g in range(1,n+1):
            for P in comp(n,g):
                assert sum(x for x in P if x>=2)<=2*(n-g)
                parts+=1
    examples=[]
    for n,r in [(2,0),(2,10),(2,100),(2,1000),(7,50)]:
        k=3+2*r;z=(k+1)//2
        examples.append(dict(primitive_width=n,source_packets=k,target_packets=k+1,
            centroid_lower=z,maximum_mode_lower=ceil_cube(z*z),
            semisimple_centroid_minimum_mode_lower=z,
            two_pair_commutant_lower=(r*n*n+2)//3))
    return dict(shape_and_arithmetic_fixtures=fixtures,group_size_compositions=parts,
                examples=examples)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
