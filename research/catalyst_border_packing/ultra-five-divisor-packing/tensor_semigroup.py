#!/usr/bin/env python3
"""Replay tensor-power profiles from two-generator numerical semigroups."""
from itertools import product
from math import gcd
import json
from tensor_threshold import grouped


def data(d,e,t=2):
    if min(d,e,t)<2 or gcd(d,e)!=1:raise ValueError((d,e,t))
    c=t**e;D=c**d-1;h=pow(e,-1,d)
    b=D*D+c**h;r=D;A=t*r;s=b-t
    assert A+D*s==r*b
    return c,D,h,b,r,A,s


def regular(p,D,b,r,A):
    return A**p>=r**p*pow(b,p,D)


def explicit_represent(p,d,e):
    return any((p-e*j)%d==0 for j in range(p//e+1))


def run():
    arith=packing=0
    for d,e in product(range(2,15),repeat=2):
        if gcd(d,e)!=1:continue
        c,D,h,b,r,A,s=data(d,e)
        for p in range(1,d*e+3):
            assert pow(b,p,D)==c**((h*p)%d)
            assert regular(p,D,b,r,A)==explicit_represent(p,d,e)
            arith+=1
        if max(d,e)<=6:
            for p in range(1,d*e+3):
                assert grouped(p,D,r,b,A,s)[0]==explicit_represent(p,d,e);packing+=1
    D,b,r,A,s=7,53,42,49,311
    assert A+D*s==r*b and 7**5>=2*6**5 and 7**7<4*6**7
    small=[]
    for p in range(1,21):
        yes=grouped(p,D,r,b,A,s)[0]
        assert yes==explicit_represent(p,3,5)
        small.append((p,yes))
    return dict(coprime_generators=[2,14],arithmetic_profiles_checked=arith,
                grouped_integer_packings_checked=packing+len(small),
                small_example=dict(generators=[3,5],modulus=D,source_width=b,
                    source_calls=r,target_width_one_count=A,target_width_seven_count=s,
                    excluded_positive_powers=[p for p,yes in small if not yes],
                    first_twenty_powers=small))
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
