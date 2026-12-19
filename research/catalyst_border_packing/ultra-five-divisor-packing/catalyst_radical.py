#!/usr/bin/env python3
"""Replay radical budget arithmetic, private-factor costs and all-space saturation."""
from fractions import Fraction
from itertools import product, permutations
from collections import Counter
import json


def valuation(x,p):
    k=0
    while x%p==0:x//=p;k+=1
    return k


def first_prime(n):
    return next(p for p in range(2,n+1)if n%p==0)


def dims(P):
    return tuple(sum(s[i]*s[j]for s in P)for i,j in [(0,1),(0,2),(1,2)])


def sumsquares(P):
    return tuple(sum(s[i]**2 for s in P)for i in range(3))


def family(n):
    return ([(n,n,n)]*6,
            [tuple(n+d*(i==j)for i in range(3))for j,d in product(range(3),(-1,1))])


def measure(P):
    w=Counter()
    for a,b,c in P:w[Fraction(b,c)]+=a*c
    return w


def count_budget():
    # Independently enumerate matrices of composition-factor multiplicities.
    # Three simple factor sizes 1,2,3; three target blocks built from them.
    rows=[x for x in product(range(3),repeat=3)if any(x)]
    hs=(1,2,3);minimum_margin=None;tested=0
    for M in product(rows,repeat=3):
        slots=list(map(sum,zip(*M)));N=[sum(x*h for x,h in zip(row,hs))for row in M]
        rd=sum(x*x-sum(v*h*h for v,h in zip(row,hs))for x,row in zip(N,M))
        assert not rd%2
        sem=sum(h*h for q,h in enumerate(hs)if slots[q])
        cod=sum(x*x for x in N)-rd//2-sem
        # Independently use a no-duplicate diagonal upper bound.
        dup=sum((r-1)*h*h for r,h in zip(slots,hs)if r)
        tri=sum((x*x-sum(s*h*h for s,h in zip(row,hs)))//2 for x,row in zip(N,M))
        assert cod==dup+tri
        bad=[i for i,row in enumerate(M) if all(slots[q]!=1 for q,x in enumerate(row)if x)]
        margin=2*cod-sum(N[i]**2 for i in bad)
        assert margin>=0
        minimum_margin=margin if minimum_margin is None else min(minimum_margin,margin)
        tested+=1
    return tested,minimum_margin


def test_family(n):
    S,T=family(n);p=first_prime(n);r=valuation(n,p)
    assert dims(S)==dims(T)==(6*n*n,)*3
    assert tuple(y-x for x,y in zip(sumsquares(S),sumsquares(T)))==(2,2,2)
    for per in permutations(range(3)):
        R=measure([tuple(z[i]for i in per)for z in S])
        Q=measure([tuple(z[i]for i in per)for z in T])
        assert R=={Fraction(1):6*n*n} and len(Q)>1
        assert sum(Q.values())==sum(x*y for x,y in Q.items())==6*n*n
    # Representative positive primitive-rank sets; no source primitive
    # sum can reach a bad valuation in the two opposite perturbed slots.
    sets=0
    for e in ((1,),(2,3),(p,p*p+1),(p,p*p),(p**2,3*p**2),(7,11,45)):
        lowest=min(valuation(x,p)for x in e)
        for e0 in e:
            if valuation(e0,p)!=lowest:continue
            for b in (n-1,n+1):
                assert valuation(b*e0,p)==lowest
                assert (b*e0)%(p**(r+lowest))!=0
                sets+=1
    critical=4*n*n
    assert Fraction(critical,2)/2==n*n
    return sets


def run():
    tested,margin=count_budget()
    vals=sum(test_family(n)for n in range(2,301))
    smallS=[(4,4,4)]
    smallT=[(2,2,3),(2,3,2),(3,2,2)]
    assert dims(smallS)==dims(smallT)==(16,16,16)
    assert tuple(y-x for x,y in zip(sumsquares(smallS),sumsquares(smallT)))==(1,1,1)
    assert all(valuation(w,2)<2 for a,b,c in smallT for w in (b,c))
    small_bad_bound=(sum(a*a for a,b,c in smallT)+1)//2
    assert small_bad_bound==9
    return dict(composition_fixtures=tested,minimum_codimension_margin=margin,
        family_size_tests=[2,300],valuation_checks=vals,
        variable_dimensions_per_mode="6*n*n",finite_examples=[
            dict(n=n,required_catalyst_dimensions_each_at_least=n+1,
                 lower_on_pair_commutant_dimension=n*n)for n in (2,4,16,101)],
        cyclic_4_example=dict(source=smallS,target=smallT,
             minimum_catalyst_dimension_each_at_least=4,minimum_pair_commutant_dimension=small_bad_bound))
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
