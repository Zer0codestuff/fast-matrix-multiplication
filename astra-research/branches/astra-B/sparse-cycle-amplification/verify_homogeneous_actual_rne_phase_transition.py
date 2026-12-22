#!/usr/bin/env python3
"""Exact integer convolution + signed ties-even; Gaussian diagnostics only."""
from collections import Counter
import json
from math import erf, exp, floor, log2, pi, sin, cos, sqrt
from pathlib import Path


def floor_log_ratio(n,d):
    e=n.bit_length()-d.bit_length()
    if (n < d<<e) if e>=0 else (n<<-e < d):
        e-=1
    return e


def normal_cdf(x):
    return 0.5*(1+erf(x/sqrt(2)))


def phase_factor(s):
    j=floor(log2(s))
    return sum((2.0**k/s)**2*2*(normal_cdf(2.0**(k+1)/s)-normal_cdf(2.0**k/s)) for k in range(j-32,j+8))


def wrap(u,a):
    mean=sum((-1)**k*sin(2*pi*k*u)*exp(-2*pi*pi*k*k*a*a)/(pi*k) for k in range(1,81))
    sec=1/12+sum((-1)**k*cos(2*pi*k*u)*exp(-2*pi*pi*k*k*a*a)/(pi*pi*k*k) for k in range(1,81))
    return mean,sec


def rndiff(W,p):
    x=abs(W)
    if not x:
        return 0,1
    k=x.bit_length()-p
    if k<=0:
        return 0,1
    D=1<<k
    r=x%(2*D)
    c=x%D
    if c>D//2 or (c==D//2 and r>=D):
        diff=D-c
    else:
        diff=-c
    return diff if W>0 else -diff,D


def replay(p,w,kind):
    H=1<<(p-1)
    Q=Counter(x*y-H*H for x in range(H,2*H) for y in range(H,2*H))
    m=max(Q)
    slot=(2*w*(p-1)+1+7)//8
    raw=bytearray(slot*(m+1))
    rev=bytearray(slot*(m+1))
    for k,v in Q.items():
        raw[slot*k:slot*(k+1)]=v.to_bytes(slot,'little')
        rev[slot*(m-k):slot*(m-k+1)]=v.to_bytes(slot,'little')
    a=int.from_bytes(raw,'little')
    if kind=='balanced':
        b=int.from_bytes(rev,'little')
        packed=(a*b)**(w//2)
        shift=-m*w//2
    else:
        packed=a**w
        shift=w*H*H
    arr=packed.to_bytes(slot*(m*w+1),'little')
    mass=H**(2*w)
    total=err_sum=err2_sum=ties=0
    prob_off=0
    mu=w*(3*H-1)**2/4
    sig=sqrt((sum(x*x for x in range(H,2*H))/H)**2-(mu/w)**2)*sqrt(w)
    j=floor(log2(mu/(H*H)))
    global_D=H*(1<<j)
    for k in range(m*w+1):
        c=int.from_bytes(arr[slot*k:slot*(k+1)],'little')
        W=k+shift
        e,D=rndiff(W,p)
        total+=c
        err_sum+=c*e
        err2_sum+=c*e*e
        ties+=c*(2*abs(e)==D)
        if kind!='balanced' and D!=global_D:
            prob_off+=c
        assert 2*abs(e)<=D
        if 2*abs(e)==D:
            assert (W+e)%(2*D)==0
    assert total==mass
    if kind=='balanced':
        assert not err_sum
        exact=H*H*(err2_sum/mass)/(sig*sig)
        approx=phase_factor(sig/(H*H))/12
        return dict(p=p,width=w,kind=kind,lattice_points=m*w+1,ties=ties,
                    exact_scaled_second=round(exact,8),asymptotic_scaled_second=round(approx,8))
    a=sig/global_D
    u=mu/global_D-floor(mu/global_D)
    m0,v0=wrap(u,a)
    return dict(p=p,width=w,kind=kind,lattice_points=m*w+1,ties=ties,
                a=round(a,8),u=round(u,8),off_bin_probability=round(prob_off/mass,8),
                exact_mean_ulps=round((err_sum/mass)/global_D,8),wrapped_mean=round(m0,8),
                exact_second_ulps=round((err2_sum/mass)/global_D**2,8),wrapped_second=round(v0,8))


if __name__=="__main__":
    report=[replay(*p) for p in [(4,8,'balanced'),(5,16,'balanced'),(6,12,'balanced'),
                               (4,8,'positive'),(4,32,'positive'),(4,64,'positive'),
                               (4,88,'positive'),(4,128,'positive'),(5,32,'positive')]]
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("HOMOGENEOUS-DOT-ACTUAL-RNE-ERROR-PHASE-TRANSITION-REPLAY.json").write_text(result)
    print(result,end="")
