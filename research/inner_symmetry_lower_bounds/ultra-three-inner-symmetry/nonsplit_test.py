#!/usr/bin/env python3
"""Orbit charge audit over all 3-dimensional character-group subspaces."""
from fractions import Fraction
from itertools import product
from collections import Counter
import json
from character_subgroups_test import subs
def check(l):
    s=l-1
    w2=Fraction(l*l,s*s);w3=Fraction(l**3-3*l*l,s**3)
    T=[]
    for a,b,c in product(range(l),repeat=3):
        d=(a!=0)+(b!=0)+(c!=0)
        if d<2:continue
        T.append(((a,-b%l,0),(0,b,-c%l),(-a%l,0,c),d))
    hist=Counter();near=0
    for D in subs(l,3):
        C=Counter(k for x,y,z,k in T if x in D and y in D and z in D)
        charge=C[2]*w2+C[3]*w3
        assert charge<=len(D)
        hist[(len(D),C[2],C[3])]+=1
        near+=int(charge==len(D))
    return dict(prime=l,naive=(l*s)**3,subgroups=sum(hist.values()),equality_groups=near,shapes=[(*k,v) for k,v in sorted(hist.items())],
                lower_constant=3*l*l*s**3,lower_rank_multiplier=l**3-3*l*l,strict_gap_multiplier=3*l-1)
if __name__=='__main__':print(json.dumps([check(x) for x in (3,5,7,11,13)],indent=2))
