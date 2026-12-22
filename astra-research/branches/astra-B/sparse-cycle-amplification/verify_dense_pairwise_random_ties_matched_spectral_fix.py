#!/usr/bin/env python3
"""Exact coin-law checks and finite integer spectral diagnostics."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import numpy as np


def exact(xs):
    if len(xs)==1: return {xs[0]:F(1)}
    A=exact(xs[:len(xs)//2]); B=exact(xs[len(xs)//2:])
    out=defaultdict(F)
    for i,a in A.items():
        for j,b in B.items():
            n,r=divmod(i+j,2)
            if r:
                out[n]+=a*b/2
                out[n+1]+=a*b/2
            else:
                out[n]+=a*b
    return dict(out)


def coin_replay():
    rng=np.random.default_rng(413961)
    vectors=list(product(range(5),repeat=4))
    vectors.extend(tuple(map(int,x)) for x in rng.integers(0,20,size=(768,8)))
    totals=[]
    for xs in vectors:
        P=exact(xs)
        assert sum(P.values())==1
        mu=F(sum(xs),len(xs))
        assert sum(i*p for i,p in P.items())==mu
        v=sum((F(i)-mu)**2*p for i,p in P.items())
        f=mu-mu.numerator//mu.denominator
        assert f*(1-f)<=v<F(1,2)
        totals.append(v)
    return dict(exact_vectors=len(vectors),maximum_variance=str(max(totals)))


def phase():
    def dist(x):
        a=x-x.numerator//x.denominator
        return min(a,1-a)
    count=0
    good_baseline_count=0
    for i in range(256):
        z=F(i,256)
        if dist(z)>=F(1,64):
            good_baseline_count+=1
        else:
            for d in range(16,33):
                assert dist(z+F(d,256))>=F(1,64)
                count+=1
    assert min(F(7,8),F(7,64))==F(7,64)
    return dict(good_baseline_count=good_baseline_count,forced_displacement_checks=count,
                uniform_variance_lower=str(F(7,64)*F(63,4096)))


def dense_diagnostic():
    rng=np.random.default_rng(11496)
    D=64; w=4*D
    n=16; reps=80
    sq=[];norms=[];means=[]
    for _ in range(reps):
        X=rng.binomial(1,.25,size=(n,1,w)).astype(np.int64)
        Y=rng.binomial(1,.25,size=(1,n,w)).astype(np.int64)
        X[rng.random(size=X.shape)<1/(64*D)]=D//2
        Y[rng.random(size=Y.shape)<1/(64*D)]=D//2
        A=X+Y
        truth=A.sum(axis=-1)/w
        while A.shape[-1]>1:
            S=A[...,::2]+A[...,1::2]
            A=S//2+(S%2)*rng.integers(0,2,size=S.shape)
        Er=A[...,0]-truth
        sq.append(float(np.mean(Er*Er)))
        means.append(float(np.mean(Er)))
        norms.append(float(np.linalg.svd(Er,compute_uv=False)[0]/np.sqrt(n)))
    return dict(n=n,w=w,replicates=reps,centered_sample_mean=float(np.mean(means)),
                sample_variance=float(np.mean(sq)),sample_norm_over_sqrt_n=float(np.mean(norms)),
                integer_stored_products=n*n*w*reps)


if __name__=='__main__':
    s=json.dumps(dict(coins=coin_replay(),fractional_distance=phase(),dense_diagnostic=dense_diagnostic()),
                 indent=2,sort_keys=True)+'\n'
    Path('DENSE-PAIRWISE-RANDOM-TIES-MATCHED-SPECTRAL-FIX-REPLAY.json').write_text(s)
    print(s,end='')
