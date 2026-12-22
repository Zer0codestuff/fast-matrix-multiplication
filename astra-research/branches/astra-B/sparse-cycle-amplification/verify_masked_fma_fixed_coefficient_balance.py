#!/usr/bin/env python3
"""Verify fixed (not p-dependent) reciprocal balance in a finite width-2 cross fixture."""
from fractions import Fraction as F
from random import Random
import json
from verify_masked_actual_rne_digital_torus import rn,p2,Z
from verify_masked_fma_stable_two_calls import split,bil2

def cross(a,b,p,L,exact=False):
    x=[a[1]*p2(L),a[0]*p2(-L)]; y=[b[0]*p2(-L),b[1]*p2(L)]
    return sum(u*v for u,v in zip(x,y)) if exact else bil2(x,y,p)

def run():
    rr=Random(170316); out={}
    for p in (12,18,24,32,40):
        u=p2(-p); maxes={L:Z for L in (0,2,4,6)}; sqs={L:Z for L in (0,2,4,6)}
        for _ in range(768):
            x=rn(F(rr.randrange(-2**(p+3),2**(p+3)+1),2**(p+3)),p)
            y=rn(F(rr.randrange(-2**(p+3),2**(p+3)+1),2**(p+3)),p)
            a=split(x,p,5); b=split(y,p,5); true=a[0]*b[1]+a[1]*b[0]
            for L in maxes:
                assert cross(a,b,p,L,True)==true
                err=abs(cross(a,b,p,L)-true)/u
                maxes[L]=max(maxes[L],err); sqs[L]+=err*err
        out[p]={L:dict(max_error_over_u=str(maxes[L]),mean_square_over_u_squared=str(sqs[L]/768)) for L in maxes}
    # At high enough precision, fixed scaling is a first-order suppressor,
    # not an assertion that the scaled residual becomes O(u^2).
    assert maxes[6]<maxes[4]<maxes[2]<maxes[0]
    print(json.dumps(out,indent=2))
if __name__=="__main__":run()
