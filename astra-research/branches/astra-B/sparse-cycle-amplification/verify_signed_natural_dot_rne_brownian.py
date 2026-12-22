#!/usr/bin/env python3
"""Replay exact signed integer RNE updates and Brownian bracket diagnostics."""
import json
from pathlib import Path
import numpy as np


def RNEsigned(W,p):
    sig=np.sign(W)
    U=abs(W)
    assert np.max(U)<2**53
    D=np.left_shift(np.ones_like(U),np.maximum(0,np.frexp(U.astype(np.float64))[1]-p))
    q,r=U//D,U%D
    return sig*(q+((2*r>D)|((2*r==D)&((q%2)==1))))*D


def exact_reflection():
    checked=crossing=0
    for p in (4,6,8):
        H=1<<(p-1)
        X=np.arange(H,2*H,dtype=np.int64)
        P=(X[:,None]*X[None,:]).reshape(-1)
        Q=RNEsigned(P,p)
        for state in (24,40,96,-24,-40,-96):
            S=state*H*H
            assert RNEsigned(np.array([S],dtype=np.int64),p)[0]==S
            for A in (P,Q):
                up=RNEsigned(S+A,p)
                down=RNEsigned(S-A,p)
                assert np.all(up+down==2*S)
                checked+=len(P)
        for boundary in (16,32,64):
            S=boundary*H*H-(boundary//2)*H
            assert RNEsigned(np.array([S],dtype=np.int64),p)[0]==S
            v=int((RNEsigned(S+P,p)+RNEsigned(S-P,p)-2*S).sum())
            crossing+=v!=0
    assert crossing>0
    return dict(exact_good_reflection_pairs=checked,nonzero_conditional_crossing_means=crossing)


def simulation(p,w,trials):
    H=1<<(p-1)
    rng=np.random.default_rng(12885+791*w)
    T=np.zeros(trials,dtype=np.int64)
    F=T.copy(); S=T.copy()
    X=np.arange(H,2*H,dtype=np.int64)
    sigma=float(np.mean((X/H)**2))
    E1=np.zeros(trials);E2=E1.copy();E3=E1.copy()
    G=np.zeros(trials)
    a=sigma*np.sqrt(w)
    scale=12*H*H*sigma*sigma*w*w
    risks=0
    for t in range(w):
        absol=abs(T)
        exp=np.frexp(absol.astype(float))[1]
        ulp=np.where(absol>0,np.exp2(exp.astype(float)-p),0)
        E1+=ulp*ulp/scale
        rho=np.where(G!=0,np.exp2(np.frexp(a*abs(G))[1].astype(float)-1)/a,0)
        E3+=rho*rho/(12*w)
        G+=rng.standard_normal(trials)/np.sqrt(w)
        mag=(rng.integers(H,2*H,size=trials,dtype=np.int64)
             *rng.integers(H,2*H,size=trials,dtype=np.int64))
        prod=mag*(2*rng.integers(0,2,size=trials,dtype=np.int64)-1)
        F1=RNEsigned(F+prod,p)
        S1=RNEsigned(S+RNEsigned(prod,p),p)
        prev=np.frexp(abs(F).astype(float))[1]
        next_=np.frexp(abs(F1).astype(float))[1]
        risks+=np.count_nonzero(prev!=next_)
        F,S=F1,S1
        T+=prod
    U=(F-T)/(H*sigma*w)
    V=(S-T)/(H*sigma*w)
    def diag(U):
        sec=float(np.mean(U*U))
        quart=float(np.mean(U**4))
        return dict(second=sec,kurtosis=quart/sec**2,mean=float(np.mean(U)))
    bb=float(np.mean(E3))
    return dict(p=p,width=w,trials=trials,steps=w*trials,observed_fma_bin_changes=int(risks),
                fused=diag(U),separate=diag(V),mean_exact_path_predicted_bracket=float(np.mean(E1)),
                Brownian_reference_mean_bracket=bb,
                Brownian_reference_mixture_kurtosis=3*float(np.mean(E3**2))/bb**2)


if __name__=="__main__":
    report=dict(reflection=exact_reflection(),
                diagnostics=[simulation(p,w,1024) for p,w in [(13,128),(15,512),(17,2048)]])
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("SIGNED-NATURAL-DOT-RNE-BROWNIAN-MIXTURE-REPLAY.json").write_text(result)
    print(result,end="")
