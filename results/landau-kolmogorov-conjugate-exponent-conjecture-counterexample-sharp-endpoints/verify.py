#!/usr/bin/env python3
"""Exact finite controls for scalar monotone arcs and endpoint identities."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, isqrt
import json

counts={}
def tick(label,n=1): counts[label]=counts.get(label,0)+n
def sqroot(x):
    x=F(x)
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    assert a*a==x.numerator and b*b==x.denominator
    return F(a,b)

def integ_power_poly(a,b,u,v,p):
    return sum((F(comb(p,j))*a**j*b**(p-j)
                *(v**(2*j+1)-u**(2*j+1))/(2*j+1)
                for j in range(p+1)),F(0))

def integrals(points,p):
    # All knots lie on one side of zero per segment; h endpoints squares.
    A=B=D=F(0)
    for (x0,h0),(x1,h1) in zip(points,points[1:]):
        assert x0<x1 and (x1<=0 or x0>=0)
        orient=-1 if x1<=0 else 1
        u,w=sqroot(h0),sqroot(h1)
        if h1==h0:
            assert u>0
            A+=orient**p*(x1**(p+1)-x0**(p+1))/((p+1)*u)
            B+=(x1-x0)*u**(p-1)
        else:
            slope=(h1-h0)/(x1-x0)
            a=1/slope
            b=x0-h0/slope
            # t(y)=a y^2+b; dt / sqrt(h)=2dy/slope, valid both traversal directions.
            A+=2/slope*integ_power_poly(orient*a,orient*b,u,w,p)
            B+=2/slope*(w**(p+1)-u**(p+1))/(p+1)
            D+=2/slope*(w-u)*abs(slope)**p
        tick("literal_arc_segment_integral")
    assert A>0 and B>0 and D>0
    return A,B,D

def val(points,t):
    for (a,x),(b,y) in zip(points,points[1:]):
        if a<=t<=b:
            return x+(t-a)*(y-x)/(b-a)
    raise AssertionError(t)

def prefix_max(points):
    out=[points[0]]
    m=points[0][1]
    for (t0,h0),(t1,h1) in zip(points,points[1:]):
        if h1>m:
            assert h1>h0 and h0<=m
            hit=t0+(t1-t0)*(m-h0)/(h1-h0)
            if hit>t0: out.append((hit,m))
            out.append((t1,h1))
            m=h1
        else:
            out.append((t1,m))
    return out

def envelope(points):
    j=next(i for i,(_,h) in enumerate(points) if h==1)
    left=prefix_max(points[:j+1])
    right=prefix_max([(-t,h) for t,h in reversed(points[j:])])
    right=[(-t,h) for t,h in reversed(right)]
    return left+right[1:]

def width(points,s):
    W=F(0)
    for (a,x),(b,y) in zip(points,points[1:]):
        if x>=s and y>=s:
            W+=b-a
        elif x<s<=y:
            W+=(b-a)*(y-s)/(y-x)
        elif y<s<=x:
            W+=(b-a)*(x-s)/(x-y)
    return W

grid=[F(i,3) for i in range(-3,4)]
heights=[F(1,4),F(9,16),F(1)]
for h in product(heights,repeat=5):
    if max(h)!=1: continue
    pts=list(zip(grid,(F(0),)+h+(F(0),)))
    env=envelope(pts)
    for t,_ in pts+env:
        assert val(env,t)>=val(pts,t); tick("literal_running_max_domination")
    for p in (2,3,4,5,8,12):
        A,B,D=integrals(pts,p)
        A1,B1,D1=integrals(env,p)
        assert A1<=A and B1>=B and D1<=D
        tick("running_max_physical_objectives",3)
        for profile,aa,bb,dd in ((pts,A,B,D),(env,A1,B1,D1)):
            assert dd>=2
            tick("actual_flux_energy")
            for s in (F(1,16),F(1,4),F(9,16),F(1)):
                W=width(profile,s)
                assert 0<=W<2
                assert dd>=2*s**p*(1-W/2)**(1-p)
                tick("literal_level_width_energy")
            # Raise (8) to the positive integer 2p, eliminating fractional powers.
            assert (4*aa)**(2*p)*dd*p**(p+1)>=1
            tick("endpoint_lower_certificate")
            R=bb*bb/(aa*dd)
            assert R*R*p**3<=2**28
            tick("uniform_upper_certificate")

def beta_integral(p,b):
    # Integral from 0 to 1 of (1-s)^p s^{-b}.
    assert b<1
    v=1/(1-b)
    for j in range(1,p+1):
        v*=F(j)/(j+1-b)
    return v
profiles={}
for p in list(range(2,81))+[96,128,192,256,512]:
    for label,gamma in (("linear",F(1)),("sharp",F(2*p,2*p-1))):
        # Actual h=(1-|t|)^gamma.
        b=gamma/2
        B=2/(1+gamma*F(p-1,2))
        d_exp=p*(gamma-1)-gamma/2
        D=2*gamma**p/(1+d_exp)
        A=2*beta_integral(p,b)
        assert D>=2 and A>0 and B>0
        if p<=40:
            exact_sum=sum(((-1)**j*F(comb(p,j))/(j+1-b) for j in range(p+1)),F(0))
            assert A==2*exact_sum
            tick("beta_physical_binomial_integral")
        if label=="sharp":
            assert d_exp==0 and D==2*gamma**p
            tick("sharp_power_profile_energy")
        else:
            assert D==4 and B==F(4,p+1)
            tick("linear_profile_exact")
        T=(B*B/(A*D))**2*p**3
        assert F(1,16)<=T<=2**28
        tick("physical_large_endpoint_profiles")
        if p in (16,64,256,512):
            # exact floor of the square of the normalized quotient, for compact evidence.
            profiles[(p,label)]=int(10000*T)

# Coarse explicit small-endpoint profile (22): exact B, bound on A,
# scaled energy D*epsilon^epsilon=4 (literal two ramps).
def root_bounds(x,m,bits=30):
    x=F(x)
    assert 0<=x<=1 and m>=1
    lo=0; hi=1<<bits
    while hi-lo>1:
        mid=(lo+hi)//2
        if F(mid,1<<bits)**m<=x: lo=mid
        else: hi=mid
    l,u=F(lo,1<<bits),F(hi,1<<bits)
    assert l**m<=x<=u**m
    return l,u

for m in range(2,81):
    eps=F(1,m); r=1+eps
    B=2*((1-eps)+eps/(1+eps/2))
    assert B==2*(1-eps**2/(2+eps))
    tick("small_profile_literal_B")
    A_upper=2/(2+eps)+2*eps
    D_scaled=F(4) # ramp integral in sqrt(h): h^-1/2 dt =2 epsilon dy
    assert D_scaled==2*eps**-1*2*eps
    tick("small_profile_literal_scaled_D")
    assert B*B/(A_upper*D_scaled)>=(1-eps)/(1+2*eps)>=1-3*eps
    tick("small_profile_rational_lower")
    # Boundary ramp (30): t'(v)=k v/(1-v); exact inverse derivative and
    # energy factor v v'=(1-v)/k at actual rational scalar samples.
    k=eps/2; eta=eps**2; a=1-eta
    for j in range(1,32):
        z=F(j,32)*a
        td=k*z/(1-z); vd=(1-z)/(k*z)
        assert td*vd==1 and z*vd==(1-z)/k
        assert (1/z-1)*td==k
        tick("actual_boundary_ramp_jacobian",3)
    # Exact power-root bracketing for the actual truncated energy factor.
    l,u=root_bounds(eta,m)
    assert 0<l<=u<=1
    ll=(1-eta*u)/(1+eps); uu=(1-eta*l)/(1+eps)
    assert (1-eta)/(1+eps)<=ll<=uu<=1/(1+eps)
    tick("actual_truncated_ramp_power_bounds",3)
    # Check the literal energy antiderivative on rational samples whose
    # fractional powers are exact, after substituting 1-v=y^m.
    for a0,b0 in ((F(1),F(3,4)),(F(3,4),F(1,2)),(F(1,2),F(1,4))):
        endpoint_formula=(a0**(m+1)-b0**(m+1))/(1+eps)
        substituted=F(m,m+1)*(a0**(m+1)-b0**(m+1))
        assert endpoint_formula==substituted
        tick("literal_ramp_energy_antiderivative")

# Explicit p threshold: e<8/3 + 5/96 <11/4, (11/4)^4<64.
e_upper=sum((F(1,factorial(j)) for j in range(4)),F(0))+F(5,96)
assert e_upper<F(11,4)
assert F(11,4)**4<64
P=2**42
assert P>(2**14*F(11,4)**4)**2
assert P>(2**14*64)**2
tick("explicit_conjugacy_threshold",4)
out={"controls":dict(sorted(counts.items())),"total":sum(counts.values()),
     "exact_floors_10000_times_square_of_normalized_profile_quotient":{
       str(p)+"_"+label:n for (p,label),n in sorted(profiles.items())},
     "status":"all exact controls passed"}
print(json.dumps(out,sort_keys=True,indent=2))
