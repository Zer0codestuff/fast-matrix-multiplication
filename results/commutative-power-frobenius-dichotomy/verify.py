#!/usr/bin/env python3
"""Exhaustive small-field support and exact tail arithmetic for the dichotomy."""
from itertools import product
from math import comb
from fractions import Fraction
import json

def test_case(s,extras,q,p):
    # Local square-zero block of width 1+s, plus "extras" independent field factors.
    a=1+s+extras
    uset=set(range(1,s+1))
    u=lambda d:sum(j in uset for j in d)
    w=lambda d:sum(j==0 for j in d)
    k=(q*(s+1)+2*a-1)//(2*a)
    labels=list(product(range(a),repeat=q))
    # Basis of multiplication-pairing space: delta functionals on output labels.
    # A matrix entry holds independently for all these functionals precisely when
    # the corresponding algebra basis product is zero (or its output block allows it).
    def basic(i,j):
        if i>s or j>s: return i if i==j else None
        if not i or not j: return i or j
        return None
    strict=0; reviewed=0
    table=[[basic(i,j) for j in range(a)] for i in range(a)]
    for x in labels:
        if u(x)<k: continue
        for y in labels:
            if w(y)>=k:continue
            entries=[table[i][j] for i,j in zip(x,y)]
            support=[tuple(entries)] if all(e is not None for e in entries) else []
            # Test a private delta chart whenever a nonzero product could appear.
            assert len(support)%p==0
            strict+=1
        reviewed+=len(labels)
    lower=sum(comb(q,j)*s**j*(a-s)**(q-j) for j in range(k))
    upper=sum(comb(q,j)*(a-1)**(q-j) for j in range(k,q+1))
    assert lower==sum(u(x)<k for x in labels) and upper==sum(w(x)>=k for x in labels)
    return reviewed,strict,[a,q,p,k,lower+upper]

def tail_tests():
    checks=0; strict=0
    for a in range(3,19):
        for s in range(2,a):
            for q in (1,2,7,24,80,150,300):
                k=(q*(s+1)+2*a-1)//(2*a)
                b=sum(comb(q,j)*s**j*(a-s)**(q-j) for j in range(k))+sum(comb(q,j)*(a-1)**(q-j) for j in range(k,q+1))
                x=Fraction(q*(s-1)**2,2*a*a)
                # Upper-bound exp(x) by a 12-term rational Taylor bound for
                # exp(x/256), raised to the 256th power. The omitted terms
                # are bounded by a geometric series with ratio x/(256*14).
                y=x/256
                term=Fraction(1); partial=term
                for degree in range(1,13):
                    term=term*y/degree
                    partial+=term
                exp_upper=(partial+term*y/13/(1-y/14))**256
                assert Fraction(b,a**q)*exp_upper<=2,(a,s,q)
                checks+=1
                strict+=b<a**q
    return checks,strict

def main():
    figs=[]
    for s,e,q,p in [(2,0,2,2),(2,0,4,3),(3,0,3,7),(2,1,3,2),(2,1,4,5),(3,2,3,7)]:
        figs.append(test_case(s,e,q,p))
    print(json.dumps({"literal_support_position_checks":sum(a for a,_,_ in figs),
      "forbidden_algebra_coordinates":sum(b for _,b,_ in figs),
      "cases_width_power_characteristic_k_tail": [c for _,_,c in figs],
      "exact_tail_checks_and_nontrivial_count":tail_tests()},indent=2,sort_keys=True))
if __name__=="__main__":main()

