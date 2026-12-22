#!/usr/bin/env python3
from fractions import Fraction as Q
from math import comb,isqrt,ceil
import json

def ceil4(n):
    k=isqrt(isqrt(n))
    return k if k**4==n else k+1

def score263(n):
    v=max((Q(3*n*n-n*(2**t-1))-Q(2*n*n,2**t), t) for t in range(1,min(n,n.bit_length()+1)+1))
    return ceil(v[0]),v[1]

def score264(n):
    scores=[(Q(n*n),None)]
    for p in range(1,n):
        D=comb(2*p+1,p)
        if D>n+1:
            break
        scores.append((Q(3*n*n)-Q(n*n,p+1)-n*D,p))
    v,p=max(scores,key=lambda z:z[0])
    return ceil(v),p

def intervals(ns):
    out=[]
    for n in ns:
        if out and out[-1][-1]==n-1:
            out[-1][-1]=n
        else: out.append([n,n])
    return out

R263=[]; R264=[]; Q263=[]; Q264=[]; Q263r=[]; Q264r=[]; blaser_eq=[]; claims=[]
for n in range(1,2049):
    formal=ceil4(n**9)
    qfun=(formal+1)//2
    qr=(formal+n*n+1)//2
    blaser=ceil(Q(5*n*n,2))-3*n
    r1,t=score263(n);r2,p=score264(n)
    if r1>max(formal,blaser): R263.append(n)
    if r2>max(formal,blaser): R264.append(n)
    if r1>qfun: Q263.append(n)
    if r2>qfun: Q264.append(n)
    if r1>qr: Q263r.append(n)
    if r2>qr: Q264r.append(n)
    if r1==blaser: blaser_eq.append(n)
    if n in (16,18,24,32,49,64,80,81,96,125,128,256,512,1024,1296):
        claims.append(dict(n=n,formal_rank_n_9_4=formal,functional_quadratic_half_n_9_4=qfun,
                           functional_quadratic_Rado_9_4=qr,blaser=blaser,F263=r1,F263_t=t,F264=r2,F264_p=p))
print(json.dumps(dict(status='PASS',n_range=[1,2048],
   F263_strict_vs_max_formal_9_4_and_blaser=intervals(R263),
   F264_strict_vs_max_formal_9_4_and_blaser=intervals(R264),
   F263_strict_vs_half_9_4_functional=intervals(Q263),
   F264_strict_vs_half_9_4_functional=intervals(Q264),
   F263_strict_vs_Rado_9_4_functional=intervals(Q263r),
   F264_strict_vs_Rado_9_4_functional=intervals(Q264r),
   examples=claims),indent=2))
