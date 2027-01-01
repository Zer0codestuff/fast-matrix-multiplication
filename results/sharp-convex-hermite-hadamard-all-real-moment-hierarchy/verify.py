#!/usr/bin/env python3
"""Exact scalar algebra and analytic rectangular moment controls."""
from fractions import Fraction as F
from itertools import product
from math import gcd, prod
import json

counts = {}
def test(name, ok):
    if not ok:
        raise AssertionError(name)
    counts[name] = counts.get(name, 0) + 1

# Concave tangent at t=T**b, evaluation at s=S**b.
roots = [F(i,j) for j in range(1,7) for i in range(1,9)]
roots = sorted(set(roots))
sroots = sorted({F(0), F(1), *(x for x in roots if x <= 1)})
for b in range(2, 11):
    for a in range(1, b):
        if gcd(a,b) != 1:
            continue
        alpha = F(a,b)
        for T in roots:
            bound = alpha*T**(a-b) + (1-alpha)*T**a
            vals = []
            for R in sroots:
                v = alpha*T**(a-b)*(1-R**b) + R**a
                vals.append(v)
                test("tangent_inequality", v <= bound)
                if T > 1:
                    test("strict_taper", v < bound)
                if R == T:
                    test("literal_tangency", v == bound)
            if T <= 1:
                test("attained_sampled_support", max(vals) == bound)
            else:
                test("support_endpoint", max(vals) == 1)

# Powers at the extremizing scales; synthetic rational input quantities.
# I=i**b and J=j**b give exact epsilon**p, w and I**(p-1)/J**p.
for b in range(1, 7):
    for a in range(b, 5*b+1):
        if gcd(a,b) != 1:
            continue
        p = F(a,b)
        for m in ((1,) if p == 1 else tuple(a//b+k for k in (1,2,4))):
            d = F(m)-p
            if p > 1:
                alpha = (p-1)/(m-1)
                test("taper_volume_exponent", alpha*(m-1) == p-1)
                test("taper_first_coefficient", (m-1)*alpha/(p-1) == 1)
                test("taper_second_coefficient", (m-1)*(1-alpha) == d)
                test("strict_alpha", 0 < alpha < 1 and d > 0)
            for n in range(1, 11):
                D=n+m
                q=F(D)-p
                test("integer_lift_dimension", D == p+q and q == n+d)
                for i,j,s,c in (
                    (F(1),F(2),F(3,2),F(1)),
                    (F(2,3),F(3,2),F(5,3),F(2,7)),
                    (F(5,4),F(1,2),F(1,3),F(3,2)),
                ):
                    I=i**b; J=j**b
                    w=s**n*j**a/i**(a-b)
                    S=n*I*s
                    h=1/s
                    e=J/I
                    ep=(j/i)**a
                    P=c*ep*(h*S+d*I)+p*c*(ep/e)*J
                    V=c*ep*I
                    test("relative_perimeter_power", P**D == D**D*(h**n*w*c)*V**(D-1))
                    test("epsilon_stationarity", q*J == e*(h*S+d*I))
                    test("final_power_identity", S**(n*b)*J**a == n**(n*b)*w**b*I**((n-1)*b+a))
                    # Move epsilon away from its minimizer, keep the same exact input.
                    for u in (F(1,2),F(2),F(3,4),F(4,3)):
                        # Use e' = e*u**b so its p-th power is rational.
                        ee=e*u**b; eep=ep*u**a
                        PP=c*eep*(h*S+d*I)+p*c*(eep/ee)*J
                        VV=c*eep*I
                        test("strict_offscale_epsilon", PP**D > D**D*(h**n*w*c)*VV**(D-1))

# Physical box moments with psi(v)=sum r_i |v_i|. Its Wulff volume
# is product(2*r_i). A positive affine or convex ramp in x_1 is integrated
# in closed form; all endpoints are perfect b-th powers.
def mean_affine(A,B,rnum,b):
    if rnum == 0:
        return F(1)
    if A == B:
        return A**rnum
    rr=F(rnum,b)
    return (B**(rnum+b)-A**(rnum+b))/((rr+1)*(B**b-A**b))

def mean_ramp(B,rnum,b,cut):
    if rnum == 0:
        return F(1)
    return (1-cut)*B**rnum/(1+F(rnum,b))

for n in range(1,9):
    for b in range(1,7):
        for a in range(b,5*b+1):
            if gcd(a,b) != 1:
                continue
            for rscale, tweak in ((F(1),F(1)),(F(3,2),F(1)),(F(2,3),F(2))):
                weights=[F(1+(j%3), 1+(j%2)) for j in range(n)]
                lengths=[2*rscale*r for r in weights]
                if n>1:
                    lengths[-1] *= tweak
                w=prod(2*r for r in weights)
                V=prod(lengths)
                is_wulff=all(lengths[j]/weights[j] == lengths[0]/weights[0] for j in range(n))
                for A,B,cut in (
                    (F(1),F(1),F(0)),
                    (F(2,3),F(2,3),F(0)),
                    (F(0),F(2),F(0)),
                    (F(1,2),F(3,2),F(0)),
                    (F(2),F(1,3),F(0)),
                    (F(0),F(3,2),F(2,5)),
                    (F(0),F(2,3),F(3,4)),
                ):
                    nonconstant=A!=B or cut>0
                    if cut:
                        mp=mean_ramp(B,a,b,cut)
                        mj=mean_ramp(B,a-b,b,cut)
                    else:
                        mp=mean_affine(A,B,a,b)
                        mj=mean_affine(A,B,a-b,b)
                    I=V*mp
                    J=V*mj
                    S=weights[0]*V/lengths[0]*(A**a+B**a)
                    S+=sum(2*weights[j]*V/lengths[j]*mp for j in range(1,n))
                    lhs=S**(n*b)*J**a
                    rhs=n**(n*b)*w**b*I**((n-1)*b+a)
                    test("box_literal_moment_bound", lhs >= rhs)
                    if a>b:
                        test("strict_holder_gain" if nonconstant else "holder_constant_equality",
                             (V**b*I**(a-b)>J**a) if nonconstant else (V**b*I**(a-b)==J**a))
                        test("box_equality_class", (lhs==rhs)==(is_wulff and not nonconstant))
                    elif is_wulff and not cut:
                        test("p1_wulff_affine_equality", lhs==rhs)
                    elif is_wulff and cut:
                        test("p1_wulff_strict_ramp", lhs>rhs)
                    else:
                        test("p1_nonwulff_box", lhs>rhs)

print(json.dumps({"checks":counts, "total":sum(counts.values()),"status":"PASS"}, indent=2, sort_keys=True))
