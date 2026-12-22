#!/usr/bin/env python3
"""Exact conditional covariance for two positive dots sharing one row."""
from fractions import Fraction
from math import comb, exp, factorial, floor, log2, pi, sin, sqrt
from pathlib import Path
import json

from verify_homogeneous_actual_rne_phase_transition import rndiff


def partitions(n,d):
    if d==1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in partitions(n-i,d-1):
                yield (i,*rest)


def conditional(p,w):
    H=1<<(p-1)
    slot=(w*(p-1)+1+7)//8
    powers=[]
    for a in range(H,2*H):
        raw=bytearray(slot*((H-1)*a+1))
        for b in range(H):
            raw[slot*b*a]=1
        z=int.from_bytes(raw,'little')
        powers.append([z**i for i in range(w+1)])
    main1=main2=mass=checks=0
    fact=[factorial(i) for i in range(w+1)]
    for hist in partitions(w,H):
        count=fact[w]
        den=1
        poly=1
        S=0
        for i,k in enumerate(hist):
            den*=fact[k]
            poly*=powers[i][k]
            S+=(H+i)*k
        count//=den
        mass+=count
        deg=(H-1)*S
        raw=poly.to_bytes(slot*(deg+1),'little')
        E=0
        start=H*S
        for x in range(deg+1):
            mul=int.from_bytes(raw[x*slot:(x+1)*slot],'little')
            e,_=rndiff(start+x,p)
            E+=mul*e
            checks+=1
        main1+=count*E
        main2+=count*E*E
    assert mass==H**w
    cov=Fraction(main2,H**(3*w))-Fraction(main1,H**(2*w))**2
    assert cov>0
    mu=w*(3*H-1)**2/4
    sig=sqrt((sum(x*x for x in range(H,2*H))/H)**2-(mu/w)**2)*sqrt(w)
    j=floor(log2(mu/(H*H)))
    Delta=H*(1<<j)
    return dict(p=p,w=w,conditional_row_histograms=comb(w+H-1,H-1),integer_lattice_indices=checks,
                cov_ulps=float(cov/(Delta*Delta)), a=sig/Delta, u=mu/Delta-floor(mu/Delta))


def gaussian_cov(u,a):
    rho=27/55
    def conditional(x):
        a0=a*sqrt(rho)
        a1=a*sqrt(1-rho)
        return sum((-1)**k*sin(2*pi*k*(u+a0*x))*exp(-2*pi*pi*k*k*a1*a1)/(pi*k) for k in range(1,60))
    n=4096
    m1=m2=0
    for i in range(n):
        x=-9+18*(i+.5)/n
        t=conditional(x)
        p=exp(-x*x/2)/sqrt(2*pi)
        m1+=p*t
        m2+=p*t*t
    m1*=18/n
    m2*=18/n
    ans=m2-m1*m1
    assert ans>0
    return ans


if __name__=="__main__":
    report=[]
    for p,w in [(3,4),(3,8),(3,12),(3,16),(3,23),(3,32),(4,7)]:
        row=conditional(p,w)
        row["limiting_gaussian_covariance_diagnostic"]=gaussian_cov(row["u"],row["a"])
        report.append(row)
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("SELECTED-DOT-SHARED-OPERAND-QUANTIZATION-CORRELATION-REPLAY.json").write_text(result)
    print(result,end="")
