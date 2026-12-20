#!/usr/bin/env python3
"""Standalone (stdlib) verification of the seven-rectangle cross compiler."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from lita_fork_drift import add,sub,mul,pow_bounds,I,isum

RECT=(
 ((1,),(1,),(0,1)), ((3,),(3,),(3,)), ((2,3),(3,),(2,)),
 ((0,),(0,1,2),(0,)), ((1,3),(3,),(1,)),
 ((0,1,2,3),(3,),(0,)), ((2,),(2,),(0,2)),
)
P=((0,0,0),(0,1,0),(1,1,0),(1,1,1))
def mesh(T):
    U=[v for V in T for v in product(*V)]
    assert len(U)==len(set(U))==16
    assert set(U)=={tuple(2*a+b for a,b in zip(X,Y))for X,Y in product(P,repeat=2)}
    return Counter(tuple(map(len,V))for V in T)
def mirror(T):
    # On a single path, physical exchange of axes 1 and 2 combined with
    # complementing all bits gives its reversal. Do so in both layers.
    return tuple(
           tuple(tuple(sorted(3-j for j in V[i]))for i in (0,2,1))for V in T)
BASE=((1,2,2),(1,2,2),(1,4,1),(1,1,4))
U=(1,1,1);E0=(2,1,1);E1=(1,2,1);E2=(1,1,2)

def counts(r,c,x):
    hw=Counter({U:r-12*c,E0:2*c,E1:2*c,E2:2*c})
    A=Counter()
    for (u,p),(v,q)in product(hw.items(),repeat=2):A[tuple(a*b for a,b in zip(u,v))]+=p*q
    B=A.copy()
    Y=mesh(RECT);Z=mesh(mirror(RECT))
    assert Z==Counter({(a,c,b):x for (a,b,c),x in Y.items()})
    f=c*c//2
    for V in BASE:B[V]-=c*c
    for rect,n in ((Y,f),(Z,c*c-f)):
        for V,v in rect.items():B[V]+=n*v
    B[E1]-=x;B[E2]-=x;B[E0]+=x;B[U]+=2*x
    for W in A,B:
        assert all(m>=0 for m in W.values())
        assert sum(prod(V)*j for V,j in W.items())==r*r
    return A,B

def volume(W,H):
    def box(d):
        o=I(1)
        for w,h in zip(d,H,strict=True):o=mul(o,pow_bounds(w,I(h)))
        return o
    return isum(mul(I(v),box(d))for d,v in W.items())
def cert(s,r,c,x,e,tail=0):
    e=Q(e);t=e/3;eta=1-t;alpha=(e-1)/2;beta=e-2
    assert Q(2,3)<t<1 and 0<=x<=c*(r-12*c-tail)
    A,B=counts(r,c,x);T=pow_bounds(s,I(2*e))
    H=[(A,(t,t,t)),(B,(t,t,t)),(B,(beta,1,1)),(B,(alpha,1,alpha)),(B,(alpha,alpha,1))]
    Z=[sub(volume(W,F),T)for W,F in H]
    assert all(v[1]<0 for v in Z),Z
    return dict(n=s,r=r,c=c,tail_singletons=tail,e=str(e),x=x,boxes=RECT,swap_quota=[c*c//2,c*c-c*c//2],
        histogram_A=sorted(A.items()),histogram_B=sorted(B.items()),
        pressure_differences=[list(map(str,v))for v in Z])

if __name__=="__main__":
    for n,r,c,x,e,u in [(30,11874,209,169965,'2.7550823196',0),
                        (30,11877,210,169584,'2.7551419402',37),
                        (32,14183,240,246101,'2.7551792953',39)]:
        print(json.dumps(cert(n,r,c,x,e,u),sort_keys=True),flush=True)
