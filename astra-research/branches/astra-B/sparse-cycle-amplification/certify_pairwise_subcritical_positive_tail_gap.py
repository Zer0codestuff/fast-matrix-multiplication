#!/usr/bin/env python3
"""Directed positive-side envelope seed and critical midpoint means."""
from decimal import Decimal as D, ROUND_CEILING, localcontext
import json
from pathlib import Path
from certify_pure_pairwise_subcritical_growing_precision_wrong_ulp import (
    initial,exact_step,phase_l1,Q,D0,LOW_SPREAD_CUTOFF,SCOUT_START)


def seed():
    lo,P,init=initial(False)
    d=SCOUT_START
    R={}
    with localcontext() as ctx:
        ctx.prec=80
        ctx.rounding=ROUND_CEILING
        s=D(init["s_start"])
        for k in range(D0+1):
            if k in [21,26,27,28,29,30,31,32]:
                near={i:(P[i-lo] if lo<=i<lo+len(P) else 0) for i in range(-4,7)}
                mean=sum(i*p for i,p in enumerate(P,lo))
                radius=(int(d*Q)+1)
                R[k]=dict(stage=k,range=[lo,lo+len(P)-1],den=Q,radius=str(d),radius_counts=radius,
                          near_zero=near,estimate_mean=str(D(mean)/Q))
                if k==21:
                    assert abs(D(mean)/Q+D(3)/4)+d<D(".02")
                if k==26:
                    assert near[-1]-radius>Q*27//100
                    assert near[-2]-radius>Q*13//100
                    upper={i:D(near[i]+radius)/Q for i in [1,2,3,4]}
                    assert upper[1]<D(".00006") and upper[2]<D(".000009")
                    assert upper[3]<D(".000009") and upper[4]<D(".000009")
                if k>=26:
                    assert near[0]-radius>Q//2
            if k==D0:break
            if s>=LOW_SPREAD_CUTOFF and s/D(2).sqrt()<LOW_SPREAD_CUTOFF:
                d+=D(32768)/(D(2500)**3)
            phase= D(phase_l1(lo,P)[0])/Q
            lo,P,err=exact_step(lo,P)
            d=min(D(2),1+phase+2*d)*d+err
            s/=D(2).sqrt()
    return R


def envelope():
    # Bound these constants outward by loose decimal intervals in the proof.
    A=D(17)/10
    phi=(D(1)+D(5).sqrt())/2
    C=lambda k: D(1) if k==0 else D(".2") if k==1 else D(".05") if k==2 else D(".005")
    f=lambda k: D(k) if k<=1 else D(k)-2+phi
    rows=[]
    for k in range(1,5):
        S=[2*k] if k%2 else [2*k-1,2*k,2*k+1]
        r=sum(C(i)*C(s-i)*(-A*(f(i)+f(s-i)-phi*f(k))).exp()
              for s in S for i in range(s+1))/C(k)
        assert r<D(".9")
        rows.append(dict(k=k,ratio=str(r)))
    th=D(5)-D("1.77")
    p=(-th*th/(2*D(".612")**2)).exp()
    goal=C(5)*(-A*f(5)).exp()
    assert p<goal
    return dict(first_envelopes=rows,tail_k5=str(p),tail_k5_target=str(goal))


if __name__=="__main__":
    data=dict(certified_seed=seed(),analytic_constant_checks=envelope())
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+chr(10))
    print(json.dumps({k:v if k!="certified_seed" else {i:v[i] for i in [21,26]} for k,v in data.items()},indent=2))
