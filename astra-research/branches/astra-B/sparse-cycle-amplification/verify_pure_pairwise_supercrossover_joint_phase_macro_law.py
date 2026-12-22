#!/usr/bin/env python3
"""Exact subset parity transform and shared-output physical diagnostics."""
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store


def moments(P,d):
    den=sum(P.values())
    return [F(sum(a*(1 if ((k&j).bit_count()%2==0) else -1) for k,a in P.items()),den)
            for j in range(1<<d)]


def update(A,B,d):
    # A parity bit 1 denotes sign -1; different child bits force sign +1.
    P=Counter()
    for x,a in A.items():
        for y,b in B.items():
            free=((1<<d)-1) ^ (x^y)
            j=free
            while True:
                P[j]+=a*b*(1<<(d-free.bit_count()))
                if j==0:break
                j=(j-1)&free
    den=sum(A.values())*sum(B.values())*(1<<d)
    assert sum(P.values())==den
    return P


def exact_parities():
    d=4
    laws=[Counter({0:1}),Counter({15:1}),Counter({3:1,12:1,15:3,0:4}),Counter({2:5,5:14,10:7})]
    count=0
    dist=[]
    for t in range(10):
        old=laws
        laws=[]
        for i,A in enumerate(old):
            B=old[(i+t+1)%len(old)]
            P=update(A,B,d)
            a,b,z=moments(A,d),moments(B,d),moments(P,d)
            for j in range(1<<d):
                s=F(0);k=j
                while True:
                    s+=(-1)**k.bit_count()*a[k]*b[k]
                    if k==0:break
                    k=(k-1)&j
                assert z[j]==s/2**j.bit_count()
                count+=1
            laws.append(P)
        x=np.sqrt(2)-1
        dist.append(max(abs(float(v)-x**j.bit_count()) for P in laws for j,v in enumerate(moments(P,d))))
    assert dist[-1]<.005
    return dict(subset_identities=count,maximum_moment_error_by_level=dist)


def diagnostics(p,w,trials):
    H=1<<(p-1)
    rng=np.random.default_rng(41349671)
    I,J=(0,0,1,1,0,0),(0,1,0,1,2,3)
    Xs=[];Es=[]
    for k in range(0,trials,8):
        batch=min(8,trials-k)
        X=rng.integers(H,2*H,(batch,2,w),dtype=np.int64)
        Y=rng.integers(H,2*H,(batch,4,w),dtype=np.int64)
        W=X[:,I,:]*Y[:,J,:]
        T=W.sum(axis=-1)
        V=rn_store(W,p)
        while V.shape[-1]>1:V=rn_store(V[...,::2]+V[...,1::2],p)
        Xs.extend(((T/H**2-w*((3*H-1)/(2*H))**2)/np.sqrt(w)).tolist())
        Es.extend(((V[...,0]-T)/(2*H*w)).tolist())
    Y=np.array(Xs);E=np.array(Es)
    m=np.corrcoef(Y.T,E.T)
    return dict(p=p,w=w,trials=trials,stored_products=trials*w*len(I),
                macro_corr_shared=[float(m[0,1]),float(m[0,2]),float(m[0,4])],
                macro_corr_separated=float(m[0,3]),
                largest_empirical_macro_error_correlation=float(np.max(np.abs(m[:6,6:]))),
                error_cov_matrix=np.cov(E.T).tolist())


if __name__=='__main__':
    data=dict(coupled_parity=exact_parities(),physical=diagnostics(10,8192,768))
    s=json.dumps(data,indent=2,sort_keys=True)+'\n'
    Path('PURE-PAIRWISE-SUPERCROSSOVER-JOINT-PHASE-MACRO-LAW-REPLAY.json').write_text(s)
    print(s,end='')
