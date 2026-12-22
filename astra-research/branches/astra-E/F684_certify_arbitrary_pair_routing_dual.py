"""Exact 1D positive paired tensor norm bound, after analytic Holder/Young reduction."""
import json
from fractions import Fraction as Q
from functools import lru_cache
D=2**44
weights=(Q(1),Q(3,5),Q(7,10),Q(49,50))
normcap=Q(257,250)
a,pA=Q(105,169),Q(105,338)
u=(Q(5,26),Q(64,169),Q(5,26))
assert (1-sum(u))**2==4*u[0]*u[1]*u[2] and sum(u)<1
q=Q(169,85);e=Q(34,13)
assert 1/e==1-pA*q and q*e==Q(26,5)
def ceil(x):return -((-x.numerator)//x.denominator)
@lru_cache(None)
def power_lt_upper(z,n,e):
    if not z:return 0
    z=int(z)
    if e>=n:
        R=z**n*D**(e-n)
        def fine(t):return t**e<=R
    else:
        R=z**n
        mul=D**(n-e)
        def fine(t):return t**e*mul<=R
    a,b=0,D*64
    while b-a>1:
        t=(a+b)//2
        if fine(t):a=t
        else:b=t
    assert b<D*64
    return b
def pu(x,q):return power_lt_upper(ceil(x),q.numerator,q.denominator)
def upper_sum(x,y):
    A=pu(y,a);B=pu(D-x,a)
    G=ceil(weights[1]*A); H=ceil(weights[2]*B)
    K=pu(G+H,q-1)
    return sum(pu(pu(w*F,q*e)+pu(Q(K*D0,D),e),1/e)
        for w,F,D0 in [(weights[0],A,G),(weights[3],B,H)])
bound=power_lt_upper(int(normcap*D),q.numerator,q.denominator)-1
S=[(0,D,0)]
nodes=depth=leaves=0
while S:
    a0,b0,k=S.pop()
    nodes+=1
    depth=max(depth,k)
    if upper_sum(a0,b0)<=bound:
        leaves+=1;continue
    assert k<=30,(a0,b0,k,upper_sum(a0,b0),bound)
    x=(a0+b0)//2
    S += [(a0,x,k+1),(x,b0,k+1)]
print(json.dumps(dict(u=[str(v) for v in u],positive_weights=[str(w) for w in weights],norm_cap=str(normcap),
    global_boolean_routed_factor_lower=str(sum(weights)/normcap),
    global_fibonacci_routed_factor_lower="(1+sqrt(253/25))/(2*(257/250))",
    nodes=nodes,depth=depth,leaves=leaves),indent=2))
