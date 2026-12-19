#!/usr/bin/env python3
"""Independent certificate checks for the sharp one-surplus-width theorem."""
import json
from itertools import product
from verify import certificate


def explicit(a, b, v, u):
    q=b//v
    if u>a*q or min(u,v,a)<1: return None
    # Block h of v columns/rows uses B in the middle; the two outside
    # operands contribute only rows h*a,...,min((h+1)*a,u)-1.
    seen=set()
    for i,j,k in product(range(a),range(b),range(b)):
        h=j//v
        if h>=q or k//v!=h or h*a+i>=u:continue
        row=h*a+i; y=j%v; z=k%v
        t=((row,y),(y,z),(z,row))
        assert t not in seen; seen.add(t)
    want={((i,j),(j,k),(k,i)) for i,j,k in product(range(u),range(v),range(v))}
    assert seen==want
    return len(want)


def run():
    confirmed=0;monomials=0; delta=[]; adjacent=0
    for a,v,q in product(range(1,21),range(2,10),range(1,6)):
        b=q*v+1; u=a*q+1
        g=certificate(a,b,[(u,v,v)])["gate"]
        assert g in ("max_slice_rank","determinant_divisor")
        delta.append((a*b)//v-(u-1));adjacent+=1
        if max(a,b)<=14:
            monomials+=explicit(a,b,v,u-1);confirmed+=1
    for n in range(3,151):
        v=n-1
        assert certificate(n,n,[(n+1,v,v)])["gate"]=="determinant_divisor"
    # Exact upper and lower match even at larger remainder if a(r-1)<v.
    extended=0
    for a,v,b in product(range(1,18),range(2,12),range(2,36)):
        if b<v:continue
        q,r=divmod(b,v)
        if r==0 or a*(r-1)>=v:continue
        assert certificate(a,b,[((q*a+1),v,v)])["gate"] in ("max_slice_rank","determinant_divisor")
        extended+=1
    return dict(adjacent_width_cases=adjacent,explicit_witnesses=confirmed,
                explicitly_checked_trace_monomials=monomials,
                max_concision_overestimate_within_scan=max(delta),
                remainders_with_matching_bounds=extended,
                square_source_adjacent_cases_checked=148,
                single_target_6_to_8_4_4=certificate(6,6,[(8,4,4)]),
                example_120x9x9_conditional_on_source=dict(
                    target_width=4,obtainable_rows=240,unattainable_rows=241,
                    dimension_only_upper_rows=270,
                    first_excluded=certificate(120,9,[(241,4,4)])))
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
