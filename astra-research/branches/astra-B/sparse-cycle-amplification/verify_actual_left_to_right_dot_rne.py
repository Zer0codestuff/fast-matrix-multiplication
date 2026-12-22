#!/usr/bin/env python3
"""Exact stored-integer simulations and high-precision continuous bias integral."""
from collections import Counter
from decimal import Decimal as F, localcontext
import json
from pathlib import Path
import numpy as np


def integral(k):
    with localcontext() as ctx:
        ctx.prec=68
        D=F(1)/(1<<k)
        ans=F(0)
        log4=F(4).ln()
        def f0(x,lower):
            ans=x*x.ln()-x
            return ans if lower else x*log4-ans
        def f1(x,lower):
            ans=x*x*x.ln()/2-x*x/4
            return ans if lower else x*x*log4/2-ans
        for j in range(1<<k, 4<<k | 1):
            c=j*D
            for lower,lo,hi in [(True,F(1),F(2)),(False,F(2),F(4))]:
                x=max(lo,c-D/2)
                y=min(hi,c+D/2)
                if x<y:
                    ans+=c*(f0(y,lower)-f0(x,lower))-(f1(y,lower)-f1(x,lower))
        return D,ans,ans/D**4


def rn_grid(W,D):
    q=W//D
    r=W%D
    return (q+((2*r>D)|((2*r==D)&((q%2)==1))))*D


def rn_store(W,p):
    assert np.max(W)<2**53 and np.min(W)>=0
    e=np.frexp(W.astype(np.float64))[1]
    D=np.left_shift(np.ones_like(W),np.maximum(0,e-p))
    return rn_grid(W,D)


def lattice(p,k):
    H=1<<(p-1)
    D=H*H//(1<<k)
    assert D>=2 and H*H%(1<<k)==0
    stats=[0]*4
    diag=[0]*4
    for start in range(H,2*H,32):
        X=np.arange(start,min(start+32,2*H),dtype=np.int64)
        Y=np.arange(H,2*H,dtype=np.int64)
        W=X[:,None]*Y[None,:]
        U=rn_store(W,p)
        for t,offset in enumerate([0,D]):
            for fma,A in enumerate([W,U]):
                e=rn_grid(A+offset,D)-offset-W
                k1=2*t+fma
                stats[k1]+=int(np.sum(e))
                diag[k1]+=int(np.sum(e*e))
    out=[s/(H**4) for s in stats]
    v=[s/(H*H*D*D) for s in diag]
    Dv,ans,_=integral(k)
    for x in out:
        assert abs(x-float(ans))<8/H
    return dict(p=p,physical_pairs=H*H,grid=str(Dv),exact_signed_means=out,
                continuous_mean=float(ans),normalized_second_moments=v)


def phase_sums(w,H):
    mu=((3*H-1)/(2*H))**2
    ex=(np.frexp(mu*np.arange(1,w+1))[1]-1).astype(int)
    d=np.exp2(ex.astype(float))/H
    v0=float(np.sum(d*d)/12)
    B0=float(-7*np.sum(d**4)/10240)
    x=mu*w/2**ex[-1]
    va=mu*mu*w**3*((x-6/7)/x**3)/(12*H*H)
    ba=-7*mu**4*w**5*((x-30/31)/x**5)/(10240*H**4)
    return mu,v0,B0,va,ba


def simulation(p,w,trials,seed):
    H=1<<(p-1)
    rng=np.random.default_rng(seed)
    Sf=np.zeros(trials,dtype=np.int64)
    Ss=np.zeros(trials,dtype=np.int64)
    T=np.zeros(trials,dtype=np.int64)
    diffs=0
    for _ in range(w):
        A=rng.integers(H,2*H,size=trials,dtype=np.int64)
        B=rng.integers(H,2*H,size=trials,dtype=np.int64)
        P=A*B
        Q=rn_store(P,p)
        T+=P
        sf=rn_store(Sf+P,p)
        ss=rn_store(Ss+Q,p)
        assert np.all(sf>=Sf) and np.all(ss>=Ss)
        diffs+=np.count_nonzero(sf!=ss)
        Sf,Ss=sf,ss
    mu,V,B,Va,Ba=phase_sums(w,H)
    Yf=(Sf-T).astype(float)/(H*H)
    Ys=(Ss-T).astype(float)/(H*H)
    return dict(p=p,w=w,trajectories=trials,steps=w*trials,
                exact_integer_path_differences=int(diffs),
                fma_mean_in_predicted_sd=float(np.mean(Yf)/np.sqrt(V)),
                separate_mean_in_predicted_sd=float(np.mean(Ys)/np.sqrt(V)),
                fma_variance_ratio=float(np.var(Yf)/V),separate_variance_ratio=float(np.var(Ys)/V),
                asym_variance_ratio=Va/V,asym_bias_ratio=Ba/B,
                predicted_drift_in_sd=B/np.sqrt(V))


if __name__=="__main__":
    ints=[integral(k) for k in range(1,11)]
    assert abs(float(ints[-1][-1])+7/10240)<2e-8
    report=dict(continuous=[dict(grid=str(d),drift=float(x),ratio=float(y)) for d,x,y in ints],
                stored_local=[lattice(p,k) for p,k in [(6,2),(8,3),(10,4),(12,4)]],
                diagnostics=[simulation(p,w,768,p+w) for p,w in [(14,128),(16,512),(18,2048)]])
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("ACTUAL-LEFT-TO-RIGHT-DOT-RNE-CLT-AND-BIAS-TRANSITION-REPLAY.json").write_text(result)
    print(result,end="")
