#!/usr/bin/env python3
"""Literal integer Brent replay for a small exact menu with an adaptive gap."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from intervals import add,sub,mul,inv,pow_bounds,log_bounds,I,logi
# Factors use AB and the trace pairing with the dual output leg; the
# third list is written (physical row, physical column, coefficient).
M=(
 (((0,0,1),(1,1,1)),((0,0,1),(1,1,1)),((0,0,1),(1,1,1))),
 (((1,0,1),(1,1,1)),((0,0,1),),((1,0,1),(1,1,-1))),
 (((0,0,1),),((0,1,1),(1,1,-1)),((0,1,1),(1,1,1))),
 (((1,1,1),),((1,0,1),(0,0,-1)),((0,0,1),(1,0,1))),
 (((0,0,1),(0,1,1)),((1,1,1),),((0,0,-1),(0,1,1))),
 (((1,0,1),(0,0,-1)),((0,0,1),(0,1,1)),((1,1,1),)),
 (((0,1,1),(1,1,-1)),((1,0,1),(1,1,1)),((0,0,1),)),
)

def formula():
    n=(8,2,2);T=[]
    for w,start in ((1,0),(3,2)):
        for A,B,C in M:
            for i0 in range(w):
                U=tuple(((start+i*w+i0,j),a) for i,j,a in A)
                V=tuple(((j,k),b)for j,k,b in B)
                W=tuple(((k,start+i*w+i0),c)for i,k,c in C)
                T.append((U,V,W))
    return n,T

def verify(n,T):
    d=Counter()
    for U in T:
        for L in product(*U):
            X,s=zip(*L);d[X]+=s[0]*s[1]*s[2]
    E=[]
    for p in range(3):E.append(tuple(product(range(n[p]),range(n[(p+1)%3]))))
    ref=lambda A,B,C: int(A[1]==B[0] and B[1]==C[0] and C[1]==A[0])
    X=list(product(*E));assert all(d[A,B,C]==ref(A,B,C)for A,B,C in X)
    assert all(A in X for A,z in d.items()if z)
    return len(X)

def row(t):
    a=pow_bounds(2,mul(I(-2),t));b=mul(pow_bounds(3,t),a)
    return mul(mul(I(7),pow_bounds(2,mul(I(-3),t))),add(a,b))

def rate():
    l,h=Q(2,3),Q(1)
    for _ in range(33):
        u=(l+h)/2;W=row(I(u))
        if W[0]>1:l=u
        elif W[1]<1:h=u
        else:break
    assert row(I(l))[0]>1>row(I(h))[1]
    t=(l,h);lam=sub(I(1),t)
    w=pow_bounds(3,t);p=inv(add(I(1),w));q=sub(I(1),p)
    def moment(v):
        A=pow_bounds(2,mul(I(2),v));B=mul(A,pow_bounds(3,mul(I(-1),v)))
        return add(mul(p,A),mul(q,B))
    C=mul(moment(lam),moment(mul(I(-1),lam)))
    # delta = log(A+ A-)/(6 log 8) and the thin-leaf early fallback case
    # has a larger strict margin than delta.
    assert C[0]>1
    delta=mul(logi(C),inv(mul(I(6),log_bounds(8))))
    assert 0<delta[0]<delta[1]<lam[0]*Q(3,2)
    def periodic_cubed(e):
        x=sub(e,I(2));f=mul(pow_bounds(2,mul(I(-2),x)),add(I(1),pow_bounds(3,x)))
        return mul(mul(I(343),pow_bounds(2,mul(I(-3),e))),f)
    u,v=Q(2),Q(3)
    for _ in range(34):
        z=(u+v)/2;Z=periodic_cubed(I(z))
        if Z[0]>1:u=z
        elif Z[1]<1:v=z
        else:break
    assert periodic_cubed(I(u))[0]>1>periodic_cubed(I(v))[1]
    period_gap=sub((u,v),mul(I(3),t));assert period_gap[0]>0
    # Quantitative open-loop gap; dmax=log 8 and b=1/12.
    delta0=Q(1,16000);assert 2*delta0<min(p[0],q[0]);d0=log_bounds(8)
    gain=mul(mul(lam,I(delta0/84)),mul(log_bounds(3),inv(d0)))
    loss=mul(I(delta0**2),inv(mul(d0,mul(p,q))))
    gap=sub(gain,loss);assert gap[0]>Q(1,10**8)
    return dict(adaptive_exponent=list(map(str,mul(I(3),t))),exact_best_periodic_exponent=[str(u),str(v)],
         exact_best_periodic_gap=list(map(str,period_gap)),relative_periodic_tilt_gap_lower=str(delta[0]),
         periodic_tilt_gap_decimal_display=float(delta[0]),weighted_increment_product=list(map(str,C)),
         open_loop_bernoulli_shift=str(delta0),open_loop_gap_lower=str(gap[0]),
         open_loop_gap_decimal_display=float(gap[0]))


if __name__=='__main__':
    n,T=formula();v=[]
    for i in range(3):
        v.append(dict(shape=n,coefficients=verify(n,T)));n=n[1:]+n[:1];T=[W[1:]+W[:1]for W in T]
    print(json.dumps(dict(ring='Z',scalar_leaves=len(T),exact_matrix_child_calls=14,all_brent=v,**rate()),sort_keys=True))
