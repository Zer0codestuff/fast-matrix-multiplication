"""Exact positive-weight Hölder dual certificate for all padded physical box partitions."""
from fractions import Fraction as Q
from functools import lru_cache
import json
D=2**40
r=Q(31,40)
U=Q(1059,1000)
@lru_cache(None)
def power_lt_upper(z,n,e):
    if not z:return 0
    z=int(z)
    # candidate d/D <= (z/D)^(n/e), exact using nonnegative integers
    if e>=n:
        R=z**n*D**(e-n)
        def fine(t):return t**e<=R
    else:
        R=z**n
        mul=D**(n-e)
        def fine(t):return t**e*mul<=R
    a,b=0,D*16
    while b-a>1:
        t=(a+b)//2
        if fine(t):a=t
        else:b=t
    assert b<D*16
    return b
def ceil(x):return -((-x.numerator)//x.denominator)
def upper_sum(t0,t1,s0,s1):
    a0=power_lt_upper(t1,13,16)
    a1=power_lt_upper(D-t0,13,16)
    c0=power_lt_upper(D-s0,13,16)
    c1=power_lt_upper(s1,13,16)
    G0=ceil(a0*(c0+r*c1)/D)
    G1=ceil(c1*(r*a0+a1)/D)
    return power_lt_upper(G0,64,25)+power_lt_upper(G1,64,25)
# Exact lower on U^(64/25) in same scale, no false round acceptance.
boundary=power_lt_upper(int(U*D),64,25)-1
S=[((0,D,0,D),0)]
nodes=depth=leaves=0
while S:
    z,k=S.pop()
    nodes+=1
    depth=max(depth,k)
    if upper_sum(*z)<=boundary:
        leaves+=1;continue
    a,b,c,d=z
    assert k<=30,(z,k)
    if b-a>=d-c:
        E=(a+b)//2
        S += [((a,E,c,d),k+1),((E,b,c,d),k+1)]
    else:
        E=(c+d)//2
        S += [((a,b,c,E),k+1),((a,b,E,d),k+1)]
u=(Q(3,16),Q(25,64),Q(3,16))
assert sum(u)<1 and (1-sum(u))**2==4*u[0]*u[1]*u[2]
print(json.dumps(dict(u=[str(v) for v in u],positive_weights=['1',str(r),str(r),'1'],norm_cap=str(U),
    universal_padded_box_factor_lower=str((2+2*r)/U),nodes=nodes,depth=depth,leaves=leaves),indent=2))
