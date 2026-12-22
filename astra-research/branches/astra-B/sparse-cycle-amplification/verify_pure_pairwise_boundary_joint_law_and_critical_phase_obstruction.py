#!/usr/bin/env python3
"""Exact colored subset update; literal critical half-ulp identity and CLT diagnostics."""
from collections import Counter
import cmath
from fractions import Fraction as F
import itertools
import json
from pathlib import Path
from random import Random

import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store
from verify_pure_pairwise_rne_supercrossover_parity_law import round_grid_int


def mean(x,y,shape):
    if shape==0:return F(1-x*y,2)
    if shape==1:return F(1-x,2)
    if shape==2:return F(1-y,2)
    if shape==3:return F(1+x,4)
    if shape==4:return F(1+y,4)
    raise ValueError()


def table():
    law={}
    for s,(g1,g2) in enumerate([(2,2),(2,4),(4,2),(1,2),(2,1)]):
        for p,q in itertools.product(range(2),repeat=2):
            z=sum((-1)**((round_grid_int(a*g1+b*g2,4)//4)%2)
                  for a in range(p,32,2) for b in range(q,32,2))
            law[s,p,q]=F(z,256)
            assert F(z,256)==mean((-1)**p,(-1)**q,s)
    return law


def pol(s,e):
    return [(0,0,F(1,2)),(e,e,-F(1,2))] if s==0 else [
         (0,0,F(1,4) if s>=3 else F(1,2)),
         (e if s%2 else 0,e if not s%2 else 0,F(1,4) if s>=3 else -F(1,2))]


def moment_law(L,d):
    total=sum(L)
    return [F(sum(a*(-1)**((i&j).bit_count()%2) for i,a in enumerate(L)),total)
            for j in range(1<<d)]


def compare():
    rng=Random(892)
    P=table()
    tested=0
    d=4
    for _ in range(48):
        X=[rng.randrange(10) for _ in range(1<<d)]
        Y=[rng.randrange(10) for _ in range(1<<d)]
        xs=moment_law(X,d);ys=moment_law(Y,d)
        S=[rng.randrange(5) for _ in range(d)]
        for J in range(1<<d):
            use=[j for j in range(d) if J>>j&1]
            den=sum(X)*sum(Y)
            out=F(0)
            for x,a in enumerate(X):
                for y,b in enumerate(Y):
                    if a*b:
                        prod=F(a*b,den)
                        for j in use:
                            prod*=P[S[j],(x>>j)&1,(y>>j)&1]
                        out+=prod
            ans=F(0)
            for ks in itertools.product(*(pol(S[j],1<<j) for j in use)):
                l=r=0
                prod=F(1)
                for k,v,c in ks:l|=k;r|=v;prod*=c
                ans+=prod*xs[l]*ys[r]
            assert ans==out
            tested+=1
    return dict(local_tables=len(P),subset_expansions=tested)


def phases(H,ratio,n,seed):
    w=round((H/ratio)**2)
    p=H.bit_length()
    seedrng=np.random.default_rng(seed)
    x,y=3*H//2,(6*H+2)//5
    rx=np.arange(H,x)
    ry=np.arange(y,2*H)
    RX=rx[:,None]*ry[None,:]
    mu=RX.mean()/H**2
    var=RX.var()/H**4
    ma,mb=rx.mean()/H,ry.mean()/H
    sx2,sy2=rx.var()/H**2,ry.var()/H**2
    Cov=np.array([[var,mb**2*sx2,ma**2*sy2],
                  [mb**2*sx2,var,0],[ma**2*sy2,0,var]])
    E=[]
    lattice_checks=0
    for j in range(0,n,16):
        t=min(16,n-j)
        X=seedrng.integers(H,x,(t,2,w),dtype=np.int64)
        Y=seedrng.integers(y,2*H,(t,2,w),dtype=np.int64)
        W=X[:,[0,0,1],:]*Y[:,[0,1,0],:]
        T=W.sum(axis=-1)
        Q=rn_store(W,p)
        while Q.shape[-1]>1:Q=rn_store(Q[...,::2]+Q[...,1::2],p)
        R=(Q[...,0]-T)%(w*H)
        assert np.array_equal(R,(-T)%(w*H))
        lattice_checks+=R.size
        E.extend((R/(w*H)).tolist())
    E=np.array(E)
    rows=[]
    tf=2j*np.pi/(w*H)
    for h in [(1,0,0),(1,-1,0),(1,0,-1),(0,1,-1)]:
        h=np.array(h)
        actual=np.exp(2j*np.pi*(E@h)).mean()
        if np.sum(h)==1:
            raw=np.exp(-tf*RX).mean()
        elif np.array_equal(h,[1,-1,0]):
            raw=np.mean(np.abs(np.exp(-tf*RX).mean(axis=1))**2)
        elif np.array_equal(h,[1,0,-1]):
            raw=np.mean(np.abs(np.exp(-tf*RX).mean(axis=0))**2)
        else:
            raw=np.abs(np.exp(-tf*RX).mean())**2
        # The Gaussian prediction uses exact finite-row mean and covariances.
        pred=np.exp(-2j*np.pi*H*(mu-2)*h.sum()-2*np.pi**2*ratio**2*(h@Cov@h))
        mag=raw**w
        assert abs(mag-pred)<.035
        assert abs(actual-mag)<6.5/np.sqrt(n)
        rows.append(dict(h=h.tolist(),actual=[actual.real,actual.imag],
                         exact_product_formula=[mag.real,mag.imag],gaussian=[pred.real,pred.imag]))
    return dict(H=H,w=w,ratio=ratio,trials=n,lattice_checks=lattice_checks, products=n*w*3,rows=rows)


if __name__=='__main__':
    data=dict(exact=compare(),critical=[phases(H,ratio,n,s) for H,ratio,n,s in [
             (8,.25,480,7134),(16,.5,480,8865),(32,1,480,921)]])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print(json.dumps(data,indent=2))
