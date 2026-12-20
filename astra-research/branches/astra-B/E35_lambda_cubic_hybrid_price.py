"""Disjoint union price of a gamma-closed paired cubic packet and extra lambda rails."""
from math import comb
from functools import cache
@cache
def price(d,u,q,width):
    assert 3<=u<=d-1 and q>=2*u and width>=2*u
    ext=min(q-2*u,2*(d-u));v=min(d-u,width-2*u)
    W=u-1+v;q0=2*u-1
    old_packet=2*q0*(u-1)+2*(u-1)*(u-2)-2
    old_price=2*d*u+2*u*(u-1)*(u-2)+4*comb(u,3)+12*u*u-10*u-4
    best=None
    for a0 in range(max(0,ext-(d-u)),min(ext,d-u)+1):
        a1=ext-a0
        if a1>a0:continue
        rs=min(W,u-1+a0);ps=min(W,u-1+a1)
        z=2*(q0+ext)*W+rs*(W-1)+ps*(rs-1)-2
        score=old_price+z-old_packet
        if best is None or score>best[0]:best=score,a0,a1
    assert best is not None
    score,a0,a1=best
    return dict(rebate=score,base_cubic=old_price,removed_packet_overlap=old_packet,extra_lower=a0,extra_upper=a1,extra_lambda=v,guaranteed_height=2*u+ext,guaranteed_width=2*u+v)
