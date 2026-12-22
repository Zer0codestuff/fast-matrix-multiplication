#!/usr/bin/env python3
"""Exact lattice transport identities; finite critical diagnostics (positive convolution)."""
from fractions import Fraction as F
import itertools
import json
from math import erf, sqrt
from pathlib import Path
from random import Random
import numpy as np


def RN(k):
    q,r=divmod(k,2)
    return q+(r and q%2)


def flow():
    rng=Random(785391)
    cases=fail=0
    for _ in range(24):
        P=[rng.randrange(11) for _ in range(4)]
        den=sum(P)
        ph2=(P[0]-P[2])**2+(P[1]-P[3])**2
        for x in range(-9,10):
            for d in range(1,13):
                k=sum(P[y]*(RN(x+d+y)-RN(x+y)) for y in range(4))
                dev=abs(2*k-d*den)
                assert dev*dev<=4*ph2
                fail+=int(dev>0)
                cases+=1
    return dict(coupling_cases=cases,uncorrected_half_contraction_failures=fail)


def plateau():
    cases=0
    extrema=0
    for G in [8,16,32]:
        for q in range(G+1):
            q0=F(q,G);q1=1-q0
            for b in [F(-5,7),F(2,3),F(1,16),F(0)]:
                C={k:F(k)+b+(q0 if k%2==0 else q1) for k in range(-15,16)}
                for k in range(-14,16):
                    parity=k%2
                    p=q0 if not parity else q1
                    P=[1-p,p]
                    V=[F(k)+b,F(k+1)+b]
                    assert C[k]-C[k-1]==2*p
                    assert sum(m*x for m,x in zip(P,V))==C[k]
                    assert sum(m*x*x for m,x in zip(P,V))-C[k]**2==p*(1-p)
                    if p in [0,1]:extrema+=1
                    cases+=1
    return dict(cdf_centroid_checks=cases,zero_plateau_checks=extrema)


def initial(mu,s,q):
    # Positive CDF differences over each parity lattice, no Gaussian RNG.
    lo,hi=int(np.floor(mu-11*s))-4,int(np.ceil(mu+11*s))+4
    K=np.arange(lo,hi+1,dtype=np.int64)
    def cdf(t):
        return np.array([.5*(1+erf(float(u)/sqrt(2))) for u in t])
    P=(cdf((K+1-mu)/s)-cdf((K-1-mu)/s))*np.where(K%2,q,1-q)
    err=abs(1-P.sum())
    assert err<2e-14
    return lo,P/P.sum()


def step(lo,P,kind="flat",H=None):
    R=np.convolve(P,P)
    J=2*lo+np.arange(len(R),dtype=np.int64)
    a=J//2
    r=J%2
    if kind=="physical":
        sel=(J>=4*H)
        d=J//4
        e=J%4
        V=np.where(sel,2*(d+((e>2)|((e==2)&(d%2==1)))),a+(r&(a%2)))
    else:
        V=a+(r&(a%2))
    vlo=int(V.min())
    A=np.bincount(V-vlo,weights=R)
    assert abs(A.sum()-1)<2e-13
    return vlo,A/A.sum()


def stats(lo,P):
    x=lo+np.arange(len(P))
    m=float(P@x)
    return dict(mean=m,var=float(P@((x-m)**2)),interesting={str(k):float(P[k-lo]) if lo<=k<lo+len(P) else 0
                  for k in range(-3,4)})


def W1(U,V):
    lo=min(U[0],V[0])
    hi=max(U[0]+len(U[1]),V[0]+len(V[1]))
    a=np.zeros(hi-lo);b=np.zeros_like(a)
    for (i,p),z in zip((U,V),(a,b)):z[i-lo:i-lo+len(p)]=p
    return float(np.sum(np.abs(np.cumsum(a-b))))


def actual(H,ratio):
    # Products are exactly rounded in H-unit coordinates; only the PMF
    # convolution below is floating (all terms nonnegative).
    A=np.arange(H,2*H,dtype=np.int64)
    uv=A[:,None]*A[None,:]
    G=np.where(uv<2*H*H,H,2*H)
    q,r=uv//G,uv%G
    V=(q+((2*r>G)|((2*r==G)&(q%2==1))))*(G//H)
    lo=int(V.min())
    P=np.bincount(V.ravel()-lo).astype(float)/(H*H)
    w=round((H/ratio)**2)
    assert w>0 and w&(w-1)==0
    for _ in range(w.bit_length()-1):
        lo,P=step(lo,P,"physical",H)
    N=9*H//8
    # physical stored count in units 2m/H is H-unit average /2.
    K=(lo+np.arange(len(P)))
    off=float(P[K<2*H].sum())
    assert off<1e-4
    a=K//2
    k=a+((K%2)&(a%2))-N
    floor=int(k.min())
    V=np.bincount(k-floor,weights=P)
    return (floor,V/V.sum()),dict(H=H,w=w,ratio=ratio,misbin_mass=off)


def main():
    q=1-1/sqrt(2)
    sigma=sqrt(55)/12
    ans=[]
    for ratio in [1/8,1/4,1/2,1,2]:
        models=[]
        for D in [5,8,11,14,17]:
            s=ratio*sigma*2**(D/2)/2
            Q=initial(-.75,s,q)
            for _ in range(D):
                Q=step(*Q)
            models.append((D,Q))
        seq=[]
        for D,Q in models:
            x=stats(*Q); x['D']=D; x['dist_last']=W1(Q,models[-1][1]);seq.append(x)
        actuals=[]
        for H in [32,64,128,256]:
            K,r=actual(H,ratio)
            r.update(stats(*K))
            r['distance_to_model_D17']=W1(K,models[-1][1])
            actuals.append(r)
        ans.append(dict(ratio=ratio,comparator=seq,physical=actuals))
    out=dict(plateau=plateau(),flow=flow(),models=ans)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:v if k!='models' else [{u:r[u] if u=='ratio' else r[u][-1] for u in r} for r in v] for k,v in out.items()},indent=2))

if __name__=='__main__':main()
