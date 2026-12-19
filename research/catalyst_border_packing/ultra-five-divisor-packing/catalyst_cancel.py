#!/usr/bin/env python3
"""Check common-target-aspect barriers and the no-catalysis subclass."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
from catalyst_complete import profiles,extrema
from transport import transport


def trial(S,T,C,p):
    n=len(C[0][0]);m=len(C[0]);d=profiles(C,p)
    assert sum(a*b for a,b,c in S)==sum(u*v for u,v,w in T)
    assert sum(a*c for a,b,c in S)==sum(u*w for u,v,w in T)
    def freq(P,lam):
        total=F(0)
        for a,b,c in P:
            val,_,_=extrema(d,n,m,p,lam*F(b,c))
            total+=a*c*val
        return total
    ratios={F(b,c)for a,b,c in S+T}
    # All potential breakpoints of max(lambda dim X - dim Y),
    # and their shifts for each packet's aspect.
    ds={tuple(map(len,z))for z in d}
    spots={F(y-v,x-u)/r for (x,y),(u,v),r in product(ds,ds,ratios)
           if x!=u and F(y-v,x-u)>0}
    out=[(str(l),str(freq(S,l)-freq(T,l)))for l in sorted(spots)
         if freq(S,l)>freq(T,l)]
    return out


def run():
    # The target aspect is 1. Its source average is 1 but spread is not.
    S=[(3,2,4),(3,4,2)];T=[(9,2,2)]
    C1=[[[1,0],[0,0]],[[0,0],[0,1]]]
    C2=[[[1,0,0],[0,0,1]],[[0,1,0],[0,0,0]]]
    C3=[[[1,0,0],[0,1,0]],[[0,1,0],[0,0,1]]]
    tests=[]
    for p,C in product((2,3,7),(C1,C2,C3)):
        found=trial(S,T,C,p)
        assert found
        tests.append(dict(field=p,catalyst_size=[len(C[0][0]),len(C[0])],
                          source_greater_profile=found))
    exact=fail=0
    for a,v in product(range(1,6),repeat=2):
        for b1,b2,u1,u2 in product(range(1,9),repeat=4):
            if a*(b1+b2)!=v*(u1+u2):continue
            yes=(b1%v==b2%v==u1%a==u2%a==0)
            ans=transport([(a,b1),(a,b2)],[(u1,v),(u2,v)])["matrix"]
            assert yes==(ans is not None)
            exact+=yes;fail+=not yes
    return dict(common_target_aspect_checks=tests,small_exact=exact,
                small_forbidden_even_with_arbitrary_border_catalyst=fail,
                single_example=dict(source=[2,3,3],target=[3,2,2]))
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
