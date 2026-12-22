#!/usr/bin/env python3
"""Actual tile-coins rounding diagnostics and exact scalar moment table."""
import math
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store


def exact_coin_moments():
    c=0
    for K in range(1,13):
        for r in range(1,11):
            a=F(sum(math.comb(K,i)*(2*i-K)**(2*r) for i in range(K+1)),(2**K)*K**r)
            b=math.prod(range(1,2*r,2))
            assert a<=b and (r!=1 or a==1)
            c+=1
    return c


def rnd(P,q):
    G=np.left_shift(np.ones_like(P),np.maximum(0,np.frexp(P.astype(np.float64))[1]-p))
    a,r=P//G,P%G
    return (a+((2*r>G)|((2*r==G)&(q[...,None]==1))))*G


p=16


def diag(n,w,b,B,trials,rng):
    H=1<<(p-1)
    K=(w//b).bit_length()-2
    m=n//B
    norms=[];leadnorms=[];rem=[];checks=0
    for trial in range(trials):
        X=rng.integers(H,2*H,(n,1,w),dtype=np.int64)
        Y=rng.integers(H,2*H,(1,n,w),dtype=np.int64)
        W=X*Y
        truth=W.sum(axis=-1)
        S=rn_store(W,p)
        for k in range(b.bit_length()-1): S=rn_store(S[...,::2]+S[...,1::2],p)
        S=rnd(S[...,::2]+S[...,1::2],rng.integers(0,2,(n,n)))
        C=np.zeros((m,m))
        for k in range(K):
            q=rng.integers(0,2,(m,m))
            C+=(2*q-1)/4
            S=rnd(S[...,::2]+S[...,1::2],np.repeat(np.repeat(q,B,0),B,1))
        E=(S[...,0]-truth)/(2*H*w)
        full=np.kron(C,np.ones((B,B)))
        s=np.linalg.svd(full,compute_uv=False)
        z=np.linalg.svd(C,compute_uv=False)
        assert np.allclose(s[:m],B*z) and np.allclose(s[m:],0)
        checks+=n
        denom=np.sqrt(n*B*K)
        leadnorms.append(float(s[0]/denom))
        norms.append(float(np.linalg.norm(E,ord=2)/denom))
        rem.append(float(np.linalg.norm(E-full,ord=2)/np.sqrt(n)))
    return dict(B=B,m=m,n=n,w=w,b=b,K=K,p=p,replicates=trials,stored_products=trials*n*n*w,
                replication_singular_checks=checks,actual_over_sqrt_nBK=float(np.mean(norms)),
                tile_over_sqrt_nBK=float(np.mean(leadnorms)),residual_over_sqrt_n=float(np.mean(rem)))


if __name__=='__main__':
    rng=np.random.default_rng(5152)
    data=dict(exact_even_moment_comparisons=exact_coin_moments(),
              diagnostics=[diag(32,512,16,B,8,rng) for B in (1,2,4,8,16,32)])
    s=json.dumps(data,indent=2,sort_keys=True)+'\n'
    Path('DENSE-PAIRWISE-TILE-SHARED-ROUNDING-NOISE-SPECTRAL-LAW-REPLAY.json').write_text(s)
    print(s,end='')
