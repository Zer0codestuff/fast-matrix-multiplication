#!/usr/bin/env python3
"""Exhaustive nearest-only feasibility, grouped residue variance and actual dots."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import math
import json
import random
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store, rn_grid


def even(z,D):
    q,a=divmod(z,D)
    return q+int(2*a>D or (2*a==D and q%2))


def choices(z,D):
    f,a = divmod(z,D)
    return (f,) if a == 0 else (f,f+1)


def steer(K,which):
    r=len(K)
    assert r>0 and not r&(r-1)
    Q=[a%(2*r) for a in K]
    sums=[Q]
    while len(sums[-1])>1:
        s=sums[-1]
        sums.append([s[i]+s[i+1] for i in range(0,len(s),2)])
    q,sum_full=sum(Q),sum(K)
    f,c=choices(q,r)[0],choices(q,r)[-1]
    sel=(f,c,even(q,r))[which]
    targets=[[sel]]
    for lev in range(len(sums)-2,-1,-1):
        m=1<<lev
        y=[]
        for i,k in enumerate(targets[-1]):
            l,rhs=sums[lev][2*i:2*i+2]
            take=next((a,b) for a,b in product(choices(l,m),choices(rhs,m))
                      if abs(a+b-2*k)<=1)
            y.extend(take)
        targets.append(y)
    assert targets[-1]==Q
    A=list(K)
    gates=ties=0
    for target in targets[-2::-1]:
        C=[]
        for i,h in enumerate(target):
            z=A[2*i]+A[2*i+1]
            p,a=divmod(z,2)
            v=p+int(a!=0 and (p^h)&1)
            gates+=1
            ties+=(a!=0)
            assert abs(2*v-z)<=1 and (v-h)%2==0
            C.append(v)
        A=C
    assert A==[(choices(sum_full,r)[0],choices(sum_full,r)[-1],even(sum_full,r))[which]]
    return A[0],gates,ties


def replay_exhaustive():
    c=g=t=mutants=0
    examples=[]
    for K in product(range(8),repeat=4):
        for which in range(3):
            y,ng,nt=steer(K,which)
            c+=1;g+=ng;t+=nt
        old=even(even(K[0]+K[1],2)+even(K[2]+K[3],2),2)
        if old!=y:
            mutants+=1
            if len(examples)<4: examples.append((K,old,y))
    rng=random.Random(449334)
    for r in (8,16,32,64,256):
        for i in range(120):
            K=[rng.randint(-2**57,2**57) for j in range(r)]
            for which in range(3):
                y,ng,nt=steer(K,which);c+=1;g+=ng;t+=nt
    return dict(plans=c,nearest_gates=g,exact_ties=t,all_even_mutant_failures=mutants,examples=examples)


def table(r):
    V=[]
    for pa in (0,1):
        Z=[F(even(z,r)*r-z,r) for z in range(pa,2*r,2)]
        assert sum(Z)==0
        V.append(sum(u*u for u in Z)/len(Z))
    if r>=4:
        assert V==[F(1,12)+F(2,3*r*r),F(1,12)-F(1,3*r*r)]
        x=.4
        for _ in range(20): x=(1+x**r)/r
        v=((1+x**r)*float(V[0])+(1-x**r)*float(V[1]))/2/(1-1/r)
    else:
        x=math.sqrt(2)-1
        v=x/2
    return dict(r=r,variance_even=str(V[0]),variance_odd=str(V[1]),parity_bias_abs=x,root_variance=v)


def simulations():
    w=8192;b=128;p=18;N=w//b;trials=1024
    H=1<<(p-1)
    modes=(2,4,8,64)
    rng=np.random.default_rng(4135203)
    E={r:[] for r in modes}
    failures=spot_gates=0
    for _ in range(trials//8):
        W=rng.integers(H,2*H,(8,w),dtype=np.int64)*rng.integers(H,2*H,(8,w),dtype=np.int64)
        truth=np.sum(W,axis=-1)
        S=rn_store(W,p)
        for k in range(b.bit_length()-1):
            S=rn_store(S[:,::2]+S[:,1::2],p)
        good=np.all((S>=(2.025*H*H*b)) & (S<((4-.05)*H*H*b)),axis=-1)
        failures+=int(np.sum(~good))
        targets={}
        for r in modes:
            T=S.copy()
            D=2*H*b
            while T.shape[1]>1:
                if r==2:
                    T=rn_store(T[:,::2]+T[:,1::2],p)
                else:
                    allgroups=T.reshape((8,-1,r))
                    if good[0]:
                        assert np.all(allgroups[0,0]%D==0)
                        chk,ng,_=steer((allgroups[0,0]//D).tolist(),2)
                        spot_gates+=ng
                        assert chk==even(int(sum(allgroups[0,0]//D)),r)
                    T=rn_grid(allgroups.sum(axis=-1),D*r)
                D*=r
            targets[r]=T[:,0]
        for r in modes:
            y=np.where(good,targets[r],targets[2])
            E[r].extend(((y-truth)/(2*H*w)).tolist())
    return dict(w=w,b_actual_rounding=b,p=p,trials=trials,stored_products=w*trials,
                fallback_outputs=failures,spot_planner_gates=spot_gates,
                diagnostics=[dict(r=r,mean=float(np.mean(E[r])),variance=float(np.var(E[r]))) for r in modes])


if __name__=='__main__':
    out=dict(steering=replay_exhaustive(),tables=[table(r) for r in (2,4,8,16,64)],actual=simulations())
    s=json.dumps(out,indent=2,sort_keys=True)+'\n'
    Path('NEAREST-TIE-STEERING-GROUPED-PAIRWISE-SUMMATION-REPLAY.json').write_text(s)
    print(s,end='')
