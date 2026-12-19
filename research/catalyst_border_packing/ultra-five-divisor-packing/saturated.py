#!/usr/bin/env python3
"""Check saturated matched-aspect packing, including exact positive encoders."""
from collections import Counter
from itertools import product
from math import gcd
from verify import certificate
import json


def blown_up(a,b,c,targets):
    g=gcd(b,c); y,z=c//g,b//g
    return certificate(a,b*y,[(u,v*y,w*z) for u,v,w in targets])


def positive(a,b,c,targets):
    slots_b=[]; slots_c=[]
    for s,(u,v,w) in enumerate(targets):
        if u%a:return False
        for h in range(u//a):
            slots_b.extend((s,h,j) for j in range(v))
            slots_c.extend((s,h,k) for k in range(w))
    if (len(slots_b),len(slots_c))!=(b,c):return False
    actual=Counter()
    for i,j,k in product(range(a),range(b),range(c)):
        s,h,v=slots_b[j]; t,l,w=slots_c[k]
        if (s,h)!=(t,l):continue
        row=h*a+i
        # The three entries refer to distinct variable families A,B,C.
        actual[((s,row,v),(s,v,w),(s,w,row))]+=1
    expected=Counter(((s,i,j),(s,j,k),(s,k,i))
                     for s,(u,v,w) in enumerate(targets)
                     for i,j,k in product(range(u),range(v),range(w)))
    assert actual==expected and max(actual.values())==1
    return len(expected)


def run():
    pos=[(2,2,2),(4,3,3)]; neg=[(2,2,2),(3,4,4)]
    assert positive(2,8,8,pos)==44
    assert certificate(2,8,neg)["gate"]=="determinant_divisor"
    # All incommensurable factors are cleared before testing nonsquare sources.
    pos2=[(6,2,4),(3,3,6)]
    assert positive(3,7,14,pos2)==102
    neg2=[(2,3,6),(5,3,6)]
    assert blown_up(3,7,14,neg2)["gate"]=="determinant_divisor"
    ncan=nno=ncert=0; distinct_terms=0
    for a in range(1,5):
        for ratio_b,ratio_c in [(1,1),(1,2),(2,3),(3,2)]:
            for x1,h1,x2,h2 in product(range(1,7),range(1,5),range(1,7),range(1,5)):
                S=x1*h1+x2*h2
                if S%a:continue
                b=(S//a)*ratio_b; c=(S//a)*ratio_c
                targets=[(x1,h1*ratio_b,h1*ratio_c),(x2,h2*ratio_b,h2*ratio_c)]
                if sum(v*w for u,v,w in targets)>b*c:continue
                test=blown_up(a,b,c,targets)
                assert test["p"]==a
                if x1%a or x2%a:
                    assert test["gate"]=="determinant_divisor"
                    nno+=1
                else:
                    assert test["gate"]=="not_excluded"
                    ncan+=1
                    # Exact term-wise verification on bounded independent cases.
                    if a<=3 and max(b,c)<=15:
                        distinct_terms+=positive(a,b,c,targets);ncert+=1
    return dict(small_positive=dict(source=[2,8,8],targets=pos,trace_terms=positive(2,8,8,pos)),
        small_negative=dict(source=[2,8,8],targets=neg,test=certificate(2,8,neg)),
        aspect_positive=dict(source=[3,7,14],targets=pos2,trace_terms=positive(3,7,14,pos2)),
        aspect_negative=dict(source=[3,7,14],targets=neg2,test=blown_up(3,7,14,neg2)),
        matched_aspect_scan=dict(constructible=ncan,excluded_even_in_border=nno,
                                 coefficient_checked_placements=ncert,
                                 total_distinct_trace_terms_checked=distinct_terms))


if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
