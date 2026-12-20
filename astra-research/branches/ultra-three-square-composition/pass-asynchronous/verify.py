#!/usr/bin/env python3
"""Integer arithmetic certificates for asynchronous Full/Mid length scheduling."""
from fractions import Fraction as F
from math import comb
from itertools import product
import json

S=10**30


def floorgrid(x):
    y=x*S
    return y.numerator//y.denominator


def ceilgrid(x):
    return -floorgrid(-x)


def power(x,e,high):
    assert x>0 and e>0
    p,q=e.numerator,e.denominator
    z=ceilgrid(x) if high else floorgrid(x)
    n=z**p*S**max(q-p,0);d=S**max(p-q,0)
    low,hi=0,1
    while hi**q*d<=n:hi*=2
    while hi-low>1:
        m=(low+hi)//2
        if m**q*d<=n:low=m
        else:hi=m
    return F(low+int(high),S)


def half_matrix(c):
    beta=F(1,c);gamma=1+2*beta
    d=beta*beta+4*gamma
    return (beta+power(d,F(1,2),False))/2, (beta+power(d,F(1,2),True))/2


def pressure(c,d,Lmul,tau):
    lam0,lam1=half_matrix(c); alpha=tau/3
    w=sum((comb(d,a)*(c+1)**(d-a))**2 for a in range(d+1))
    u=c**(2*d)
    L=-((-Lmul*w).numerator//(-Lmul*w).denominator)
    approx=sum(((j+1)*w//64-j*w//64)*
               power(F(L-(j+1)*w//64+1,u),alpha,False)
               for j in range(64))/L
    ratio=F(floorgrid(approx/lam1**(2*d)),S)
    assert ratio>1
    t=64
    while ratio**(t//64)<=t+1:t*=2
    if c==2:
        # Even the fully width-optimized equal-reset recipe cannot pass
        # pressure at tau=3 with the old rho=4; w/u < 4^d.
        assert w < (4**d)*u
    return dict(c=c,d=d,w=str(w),u=str(u),L=str(L),tau=str(tau),
                moment_margin_lower=str(ratio),finite_type_depth=t,
                length_growth_lower=str(lam0),length_growth_upper=str(lam1))


def length_check(c,k):
    lo,hi=half_matrix(c)
    a=b=1
    logs=[]
    for i in range(1,k+1):
        inc=(a+2*b-1+c-1)//c
        assert c*(inc-1)<a+2*b-1<=c*inc
        A=a-F(1,3);B=b-F(1,3)
        new=(b+inc,a)
        AA=new[0]-F(1,3); BB=new[1]-F(1,3)
        assert AA>=F(A,c)+(1+F(2,c))*B and BB==A
        assert AA<F(A,c)+(1+F(2,c))*B+1
        assert (AA*BB)**2*(AA+BB)**8 >= (A*B)**2*(A+B)**8*(1+F(2,c))**9
        a,b=new
        if i in (1,2,4,8,16,32,64):logs.append([i,a,b])
    # Simple positive-eigenvector growth-bound counterpart.
    assert lo**k/2 < a+b < 10*(c+1)*hi**k
    return [c,logs]


def residual(t):
    M=8-4*t-3*t*t;D=4-5*t
    out=M*M-3*t*M*D-4*D*D
    assert out==36*t*t*(1-t*t)
    return out


L=[length_check(c,64) for c in (1,2,3,4,8,31,32,64)]
N=0
for c,a,b in product(range(1,29),range(1,20),range(1,27)):
    A=F(a,7);B=F(b,11);gamma=1+F(2,c);BB=gamma*B+F(A,c)
    assert (A*BB)**2*(A+BB)**8 >= (A*B)**2*(A+B)**8*gamma**9
    N+=1
T=[residual(F(i,1024)) for i in range(513)]
assert all(x>=0 for x in T)
P=[pressure(1,32,F(5,2),F(19,8)),pressure(2,32,F(5,2),F(241,100)),
   pressure(2,64,F(5,2),F(2343,1000))]
print(json.dumps(dict(lengths=L,potential_grid=N,derivative_residual_checks=len(T),
                      pressure=P),sort_keys=True,indent=2))
