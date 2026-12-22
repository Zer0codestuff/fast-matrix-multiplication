#!/usr/bin/env python3
"""Exact finite mask law and unbiased-word lower identities."""
from fractions import Fraction as F
import itertools,json
from math import log,sqrt
from pathlib import Path
import numpy as np
from verify_pairwise_switch_window_channel_and_mask import mask


def exact_mask():
    count=0
    for p,M in itertools.product([F(1,16),F(1,8),F(1,4),F(1,2)],range(5)):
        good=F(0)
        for bits in itertools.product([0,1],repeat=8):
            defects=8-sum(bits)
            P=p**defects*(1-p)**sum(bits)
            good+=P*(1-mask(bits,set(range(M))))
            count+=1
        exact=1-(1-p)**(2*M)*(1-p*p)**(4-M)
        assert good==exact
    return count


def variance_lb():
    tests=0
    for k in range(-20,21):
        assert (F(k)+F(3,4))**2-(F(k,2)+F(9,16))==k*(k+1)
        assert k*(k+1)>=0
        tests+=1
    assert (F(3,4)*F(1,4)**2+F(1,4)*F(3,4)**2)==F(3,16)
    return tests


def ideal_diagnostic():
    rng=np.random.default_rng(8143)
    p=.75
    rows=[]
    for n in [64,128,256]:
        a=(rng.random((n,n))<p).astype(float)-p
        z=np.linalg.svd(a/sqrt(n),compute_uv=False)
        rows.append(dict(n=n,norm=float(z[0]),scaled_second=float(np.mean(z**2)),lim_norm=sqrt(3)/2))
    return rows


if __name__=="__main__":
    data=dict(exact_mask_cases=exact_mask(),word_inequality_cases=variance_lb(),
              bernoulli_reference_only=ideal_diagnostic())
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+chr(10))
    print(json.dumps(data,indent=2))
