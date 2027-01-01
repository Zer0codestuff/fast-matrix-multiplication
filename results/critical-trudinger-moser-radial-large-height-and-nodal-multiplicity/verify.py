#!/usr/bin/env python3
"""Exact scalar algebraic controls; deliberately no ODE integration or floating point."""
from fractions import Fraction as Q
from math import factorial
from collections import Counter
import json

c = Counter()
def ck(name, condition):
    assert condition, name
    c[name] += 1

# In the Liouville coordinate y=s^2/(8+s^2), dy/dt=2y(1-y).
for den in range(1,81):
    for num in range(den+1):
        y=Q(num,den)
        yd=2*y*(1-y)
        ydd=2*(1-2*y)*yd
        W0d=-4*y
        W0dd=-4*yd
        K=8*y*(1-y)
        ck("physical_liouville_profile",W0dd==-K)
        phi=2-4*y
        phidd=-4*ydd
        ck("linearized_scaling_solution",phidd+K*phi==0)
        ck("profile_flux",-4<=W0d<=0)

# Check the actual formal second-order core source by multiplying truncated
# exact polynomials, independently of the direct expansion formula.
def add(x,y):
    return [x[i]+y[i] for i in range(3)]
def mul(x,y):
    return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(3)]
for w0n in range(-48,1):
    for w1n in range(-24,25):
        for den in (1,2,7):
            w0,w1=Q(w0n,den),Q(w1n,den)
            y=[w0,w1,Q(0)]
            eta=[Q(0),Q(1),Q(0)]
            y2=mul(y,y)
            exp_arg=add([Q(0),w1,Q(0)],mul(eta,[v/4 for v in y2]))
            exp_arg2=mul(exp_arg,exp_arg)
            E=add([Q(1),Q(0),Q(0)],add(exp_arg,[v/2 for v in exp_arg2]))
            P=add([Q(1),Q(0),Q(0)],mul(eta,[v/2 for v in y]))
            series=mul(P,E)
            lin=w1+w0*w0/4
            ck("core_source_first_order",series[1]==lin+w0/2)
            ck("core_source_second_order",series[2]==w0*w1/2+lin*lin/2+w0*lin/2+w1/2)

# Exact moments from integration by parts.
def moment(b,j):
    return Q(factorial(j),(b-1)**(j+1))
for b in range(2,101):
    for j in range(1,13):
        ck("moment_integration_by_parts",(b-1)*moment(b,j)==j*moment(b,j-1))
I2=2*moment(3,2)-moment(2,2)
I1=2*moment(3,1)-moment(2,1)
ck("flux_log_second",I2==Q(-3,2))
ck("flux_log_first",I1==Q(-1,2))
ck("flux_correction",4*(I2-I1)==-4)

# Literal neck coordinates and bounded errors delta in w=-4t+delta.
for A in (4,5,8,11,16,25,32,49,64,100,128,256):
    eta=Q(1,A*A)
    for i in range(101):
        t=Q(A*A*i,400)
        for delta in map(Q,range(-4,5)):
            w=-4*t+delta
            P=2*t+w+eta*w*w/4
            base=-2*t+4*eta*t*t
            ck("early_neck_exponent",base<=-t)
            ck("early_bounded_correction",abs(P-base)<=10)
            ck("early_prefactor",abs(1+eta*w/2)<=2)
    for z in [Q(A*A*i,400) for i in range(101)]+[Q(-i,8) for i in range(1,17)]:
        t=Q(A*A,2)-z
        for delta in map(Q,range(-4,5)):
            w=-4*t+delta
            P=2*t+w+eta*w*w/4
            ck("late_exact_square_completion",P==-2*z+eta*(w+2*A*A)**2/4)
            ck("late_exponent_bound",P<=-z+10)
            ck("late_small_prefactor",abs(1+eta*w/2)<=2*eta*(1+abs(z)))
            ck("late_linear_term",2*t-A*A==-2*z)

# Formal phase cancellation in the independent symbol L=log(8).
for A in range(6,101):
    eta=Q(1,A*A)
    for lden in range(1,12):
        L=Q(23,lden)
        K=(L-1)/2
        t=Q(A*A,2)+K
        line=-4*(1+eta)*t+2*L
        ck("first_zero_phase",line+2*A*A==-4*eta*K)

# Uniform choice C=2/kappa ensures the limiting energy coefficient negative.
for den in range(2,101):
    for num in range(1,den):
        k=Q(num,den)
        C=2/k
        ck("negative_energy_coefficient",1/(C*C)-k<0)

# Constant damping comparison: rational parameterization of both roots
# and literal derivative/second derivative of the positive fundamental
# solution expressed as two independent exponential values P,Q.
for den in range(1,81):
    for num in range(1,den+1):
        rp=Q(num,den)
        rm=-1-rp
        cc=rp*(rp+1)
        for P,V in [(Q(1),Q(1)),(Q(2),Q(1,3)),(Q(7),Q(1,5))]:
            f=(P-V)/(rp-rm)
            fd=(rp*P-rm*V)/(rp-rm)
            fdd=(rp*rp*P-rm*rm*V)/(rp-rm)
            ck("constant_damping_homogeneous",fdd+fd-cc*f==0)
            ck("constant_damping_positive_kernel",f>=0 and fd>0)
            if P==V==1:
                ck("forward_green_normalization",f==0 and fd==1)
        delta=Q(num,den)
        anti=lambda s:s*s/2
        ck("excursion_energy_coefficient",anti(delta)-anti(delta/2)==3*delta*delta/8)

# Exact rescaling of the exponential series, including the cubic limit.
for den in range(2,64):
    for num in range(1,den):
        lam=Q(num,den)
        kap=1-lam
        th=kap/lam
        for j in range(1,9):
            ck("scaled_nonlinearity_coefficient",(lam/kap)*th**j/factorial(j)==th**(j-1)/factorial(j))
        ck("cubic_coefficient",(lam/kap)*th==1)

# Piecewise scalar Dirichlet Green kernel: evaluate its constituent
# exponential modes independently and differentiate by their rates.
def mode_sum(modes,order):
    return sum(coef*value*rate**order for coef,value,rate in modes)
for den in range(1,71):
    for num in range(1,den+1):
        a=Q(num,den)
        for P in [Q(0),Q(1,9),Q(1,2),Q(1)]:
            left=[(-1/(2*a),Q(1),a),(1/(2*a),P,-a)]
            right=[(-1/(2*a),Q(1),-a),(1/(2*a),P,-a)]
            ck("tail_green_continuity",mode_sum(left,0)==mode_sum(right,0))
            ck("tail_green_unit_derivative_jump",mode_sum(right,1)-mode_sum(left,1)==1)
            boundary=[(-1/(2*a),P,a),(1/(2*a),P,-a)]
            ck("tail_green_dirichlet",mode_sum(boundary,0)==0)
            for modes in (left,right):
                ck("tail_green_homogeneous_modes",mode_sum(modes,2)==a*a*mode_sum(modes,0))

print(json.dumps({"scope":"exact algebraic controls only; no numerical trajectory","counts":dict(sorted(c.items())),"total":sum(c.values())},sort_keys=True,indent=2))
