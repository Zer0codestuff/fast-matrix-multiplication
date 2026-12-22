#!/usr/bin/env python3
"""Replay the starting Fibonacci atoms, and exact Q(phi) defect energies."""
from decimal import Decimal as D, localcontext, ROUND_CEILING
from fractions import Fraction as F
import itertools,json
from pathlib import Path
from certify_pure_pairwise_subcritical_growing_precision_wrong_ulp import (
    initial, exact_step, phase_l1, Q, D0, LOW_SPREAD_CUTOFF, SCOUT_START)


def seed(odd):
    lo,P,init=initial(odd)
    d=SCOUT_START
    want=D0-6
    with localcontext() as ctx:
        ctx.prec=80
        ctx.rounding=ROUND_CEILING
        s=D(init["s_start"])
        for k in range(want):
            if s>=LOW_SPREAD_CUTOFF and s/D(2).sqrt()<LOW_SPREAD_CUTOFF:
                d+=D(32768)/(D(2500)**3)
            phase= D(phase_l1(lo,P)[0])/Q
            lo,P,err=exact_step(lo,P)
            d=min(D(2),1+phase+2*d)*d+err
            s/=D(2).sqrt()
        v={p:P[p-lo] for p in ([0,1,2] if odd else [0,-1,-2])}
        lower_err=(int(d*Q)+1)
        assert v[0]-lower_err>Q//2
        for atom in v:
            if atom:assert v[atom]-lower_err>Q//1000
    return dict(odd=odd,stage=want,count_weights=v,den=Q,radius=str(d),radius_counts=lower_err)


def qphi_sign(a,b):
    # sign(a+b*phi); square only across opposite signs.
    u=2*a+b;v=b
    if u==0:return (v>0)-(v<0)
    if v==0:return (u>0)-(u<0)
    if (u>0)==(v>0):return (u>0)-(u<0)
    g=u*u-5*v*v
    return ((g>0)-(g<0))*((u>0)-(u<0))


def energy(k):
    z=abs(k)
    return (z,F(0)) if z<=1 else (z-2,F(1))


def q(x,y,H,odd):
    center=9*H//8-int(odd)
    pre=(x+y)/2+center
    g=F(1,2) if pre<H else F(1)
    v=pre/g
    a=v.__floor__();r=v-a
    return (a+int(2*r>1 or (2*r==1 and (a%2==0 if odd else a%2==1))))*g-center


def exact():
    seen=equal=0
    for H,odd in itertools.product([128,256,512],[False,True]):
        N=9*H//8-int(odd)
        points=sorted(set([F(i) for i in range(-10,11)]+
                          [F(i,2)-N for i in range(2*H-24,2*H)]+[-F(H,2)+F(H)-N]))
        for x,y in itertools.product(points,repeat=2):
            z=q(x,y,H,odd)
            a,b=energy(x);c,d=energy(y);u,v=energy(z)
            sign=qphi_sign(a+c-v,b+d-u-v)
            assert sign>=0
            seen+=1
            if sign==0 and z:equal+=1
    assert equal>0
    return dict(verified_pairs=seen,sharp_nonzero_energy_equalities=equal)


if __name__=="__main__":
    data=dict(energy=exact(),seeds=[seed(False),seed(True)])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print(json.dumps(data,indent=2))
