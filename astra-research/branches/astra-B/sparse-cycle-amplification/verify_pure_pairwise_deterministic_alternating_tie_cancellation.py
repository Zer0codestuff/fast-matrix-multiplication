#!/usr/bin/env python3
"""Deterministic directed-tie cancellation: exact flags/moments and live replay."""
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store


def flag_tables():
    M=64
    scale=16
    checks=0
    for g in (1,2,4,8,16):
        count=Counter()
        for x in range(1,M*scale,2):
            q,a=divmod(x,g*scale)
            k=q+int(2*a>g*scale or (2*a==g*scale and q%2))
            assert 2*a!=g*scale and x!=k*g*scale
            count[(k%(M//g),x>k*g*scale)]+=1
            checks+=1
        for k in range(M//g):
            assert count[(k,0)]==count[(k,1)]==g*4
    return checks


def sign_moments(K):
    P={F(0):1}
    den=1
    for d in range(K):
        for _ in range(1<<d):
            v=F(1,1<<(d+2))
            Q=Counter()
            for u,count in P.items():
                Q[u+v]+=count
                Q[u-v]+=count
            P=Q
            den*=2
    var=sum(p*x*x for x,p in P.items())/den
    m4=sum(p*x**4 for x,p in P.items())/den
    assert sum(P)==0 and sum(P.values())==den
    assert var==F(1,8)*(1-F(1,1<<K))
    assert m4-3*var*var==-F(1,128)*sum(F(1,1<<(3*d)) for d in range(K))
    return dict(K=K,variance=str(var),kurtosis=float(m4/var**2),support=len(P),max_error=str(max(P)))


def dir_rnd(P,up,p):
    grid=np.left_shift(np.ones_like(P),np.maximum(0,np.frexp(P.astype(np.float64))[1]-p))
    q,r=P//grid,P%grid
    out=(q+((2*r>grid)|((2*r==grid)&up)))*grid
    return out


def diagnostic(n,w,b,p,reps,rng):
    K=(w//b).bit_length()-2
    assert K%2==0
    H=1<<(p-1)
    v=[];means=[];vs=[];mu=[];norm1=[];norm2=[]
    for rep in range(reps):
        X=rng.integers(H,2*H,(n,1,w),dtype=np.int64)
        Y=rng.integers(H,2*H,(1,n,w),dtype=np.int64)
        W=X*Y
        T=W.sum(axis=-1)
        S=rn_store(W,p)
        bit=(W-S)[...,::2*b]>=0
        for k in range(b.bit_length()-1):
            S=rn_store(S[...,::2]+S[...,1::2],p)
        U=S.copy()
        Z=dir_rnd(S[...,::2]+S[...,1::2],np.arange(w//(2*b))%2==0,p)
        V=dir_rnd(S[...,::2]+S[...,1::2],bit,p)
        U=rn_store(U[...,::2]+U[...,1::2],p)
        for k in range(K):
            Z=dir_rnd(Z[...,::2]+Z[...,1::2],k%2==0,p)
            V=dir_rnd(V[...,::2]+V[...,1::2],k%2==0,p)
            U=rn_store(U[...,::2]+U[...,1::2],p)
        E=(V[...,0]-T)/(2*H*w)
        Q=(Z[...,0]-T)/(2*H*w)
        R=(U[...,0]-T)/(2*H*w)
        v.append(float(np.mean(E*E)));means.append(float(np.mean(E)))
        vs.append(float(np.mean(Q*Q)));mu.append(float(np.mean(R*R)))
        norm1.append(float(np.linalg.norm(E,ord=2)/np.sqrt(n)))
        norm2.append(float(np.linalg.norm(R,ord=2)/np.sqrt(n)))
    return dict(p=p,n=n,w=w,b=b,K=K,reps=reps,products=reps*n*n*w,
                signal_mean=float(np.mean(means)),intrinsic_signal_mse=float(np.mean(v)),
                predetermined_balanced_mse=float(np.mean(vs)),ties_even_mse=float(np.mean(mu)),
                intrinsic_norm_over_sqrt_n=float(np.mean(norm1)),ties_even_norm_over_sqrt_n=float(np.mean(norm2)))


if __name__=='__main__':
    rng=np.random.default_rng(4136631)
    out=dict(intrinsic_flag_exact_checks=flag_tables(),moments=[sign_moments(K) for K in range(1,10)],
             diagnostics=[diagnostic(n,w,b,p,reps,rng) for n,w,b,p,reps in
                          ((16,512,16,14,32),(32,2048,16,17,8))])
    s=json.dumps(out,indent=2,sort_keys=True)+'\n'
    Path('PURE-PAIRWISE-DETERMINISTIC-ALTERNATING-TIE-CANCELLATION-REPLAY.json').write_text(s)
    print(s,end='')
