#!/usr/bin/env python3
"""Cyclotomic alias certificate, finite exact law propagation, actual replay."""
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path
from math import log2
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store
from verify_fixed_precision_pairwise_wrong_ulp_attractor import init,RN_units,exact_lower_update


def alias():
    checks=0
    for R in (4,8,16,32):
        for t in range(R):
            for s in range(-4*R,4*R+1):
                poly=Counter()
                ex=(0,-2*t,0,2*t)
                for j in range(4):
                    for l in range(4):
                        k=(2*t*s+R*j*(s-l)+ex[l])%(4*R)
                        poly[k%(2*R)]+=1 if k<2*R else -1
                u,r=divmod(s,2)
                K=u+int(r and u%2)
                k=(4*t*K)%(4*R)
                poly[k%(2*R)]-=4 if k<2*R else -4
                assert not any(poly.values())
                checks+=1
    return checks


def actual_exact_weights(p,l):
    H=1<<(p-1)
    C=128
    scale=1<<C
    P=[i*(scale//(H*H)) for i in init(H)]
    R=[RN_units(z,H,0) for z in range(8*H+1)]
    for j in range(l):
        P=exact_lower_update(P,R,C)
    M=scale-sum(P)
    assert M>=0
    bias0=F(sum(p*(k-2*F((3*H-1)**2,8*H)) for k,p in enumerate(P)),2*scale)
    # Omitted mass times maximum possible coordinate gives the radius.
    assert F(M*2*H,scale)<F(1,10**18)
    return dict(p=p,H=H,l=l,w=1<<l,H_over_w=F(H,1<<l).__str__(),
                lower_odd_prob_around_nominal_bin=float(F(sum(P[i] for i in range(2*H,4*H,2) if (i//2)%2),scale)),
                bias_exact_lower_grid_mass=float(bias0),omitted_mass=float(F(M,scale)))


def sim(p,l,trials):
    w=1<<l
    H=1<<(p-1)
    RNG=np.random.default_rng(763453+w+p)
    err=[]
    for i in range(0,trials,8):
        batch=min(8,trials-i)
        A=RNG.integers(H,2*H,(batch,w),dtype=np.int64)
        B=RNG.integers(H,2*H,(batch,w),dtype=np.int64)
        W=A*B
        truth=W.sum(axis=-1)
        S=rn_store(W,p)
        while S.shape[1]>1:S=rn_store(S[:,::2]+S[:,1::2],p)
        err.extend(((S[:,0]-truth)/(2*H*w)).tolist())
    return dict(p=p,w=w,H_over_w=H/w,trials=trials,stored_products=w*trials,
                mean=float(np.mean(err)),variance=float(np.var(err)))


if __name__=='__main__':
    data=dict(cyclotomic_exact_checks=alias(),
              exact_lower_mass=[actual_exact_weights(p,l) for p,l in ((9,10),(10,12),(12,14),(13,15))],
              actual=[sim(p,l,768) for p,l in ((10,11),(12,13),(13,14))])
    s=json.dumps(data,indent=2,sort_keys=True)+'\n'
    Path('PURE-PAIRWISE-RNE-PARITY-LAW-BELOW-LINEAR-PRECISION-SCALE-REPLAY.json').write_text(s)
    print(s,end='')
