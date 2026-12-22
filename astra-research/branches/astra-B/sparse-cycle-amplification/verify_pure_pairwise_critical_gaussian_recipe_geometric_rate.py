#!/usr/bin/env python3
"""Exact conditional parity compositions and Gaussian approximate closure diagnostics."""
from fractions import Fraction as F
import json
from pathlib import Path
from math import sqrt

from verify_pure_pairwise_interior_critical_law_wasserstein_flow import initial,step,W1,RN


def nearest_par(y,b):
    # y is a rational chosen strictly away from all rounding breakpoints.
    d=(y-b)/2
    return (d+F(1,2)).__floor__()*2+b


def simple_near(y):
    return (y+F(1,2)).__floor__()


def exact_shape():
    count=0;bad=0;shapes={}
    for b in [0,1]:
        for c in [0,1]:
            gamma=(b+c)%2
            z=0
            for k in range(-48,49):
                for f in [F(1,32),F(5,32),F(17,32),F(27,32)]:
                    a=k+f
                    composed=RN(nearest_par(2*a,gamma))
                    target=nearest_par(a,0) if gamma else simple_near(a)
                    assert composed==target
                    z+=1
                    bad+=int(composed!=nearest_par(a,1))
            count+=z
            shapes[f'{b}{c}']=z
    assert min(shapes.values())>0 and bad>0
    return dict(cases=count,wrong_odd_alternatives=bad,shapes=shapes)


def local_gaussian():
    q=1-1/sqrt(2)
    rows=[]
    for mu in [-.75,0,.235,2.19]:
        for s in [1,2,4,8,16,32,64]:
            C=initial(mu,s,q)
            M=step(*initial(mu,s*sqrt(2),q))
            w=W1(C,M)
            rows.append(dict(mu=mu,s=s,W1=w,sW1=s*w))
    assert max(r['sW1'] for r in rows)<.2
    return rows


if __name__=='__main__':
    data=dict(exact=exact_shape(),gaussian=local_gaussian())
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:v if k=='exact' else [u for u in v if u['mu']==-.75] for k,v in data.items()},indent=2))
