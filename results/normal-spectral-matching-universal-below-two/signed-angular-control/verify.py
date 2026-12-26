#!/usr/bin/env python3
"""Integer DP certificate for the signed radial kernel, no floating path."""
import json
from fractions import Fraction as F
from math import factorial, lcm

# Separation scale is one, angular speed is d.
d=F(103,200)
H=200
T=128
N=T*H
eta=d/H
Q=1<<32
m=200
# Antiderivative of k(t)=8 J_3(t)/t^2:
# sum (-1)^j t^(2j+2)/[(2j+2)4^j j!(j+3)!].
# Common integer denominator for values at i/H.
den=[(2*j+2)*4**j*factorial(j)*factorial(j+3)*H**(2*j+2)
     for j in range(m+1)]
L=lcm(*den)
coeff=[(-1)**j*(L//den[j]) for j in range(m+1)]
j=m+1
tail=F(T**(2*j+2),(2*j+2)*4**j*factorial(j)*factorial(j+3))
assert tail < F(1,2**80)
# next term / this term <= T^2/[4(j+1)(j+4)].
assert T*T < 4*(j+1)*(j+4)
weights=[]
previous=0
for i in range(1,N+1):
    x=i*i
    v=coeff[-1]
    for a in reversed(coeff[:-1]):
        v=v*x+a
    v*=x
    # floor of the literal exact signed integral of polynomial.
    weights.append(((v-previous)*Q)//L)
    previous=v

# Overgrant every integer angle state up to ceil((22/7)/eta).
jmax=-(-(F(22,7)/eta).numerator//(F(22,7)/eta).denominator)
assert jmax*eta < F(16,5)
mc=12
Ecos=F(16,5)**(2*mc+2)/factorial(2*mc+2)
assert Ecos < F(1,Q)
cosbank=[]
for j in range(jmax+1):
    t=j*eta
    y=sum(F((-1)**k,factorial(2*k))*t**(2*k) for k in range(mc+1))
    cosbank.append((y*Q).numerator//(y*Q).denominator)

# At first midpoint the floor state must be zero.
# Adjacent true floor states differ by at most one.
# Dynamic programming deliberately grants all such paths, not only
# trajectories realizable by actual matrices.
INF=1<<200
v=[INF]*(jmax+1)
v[0]=weights[0]*cosbank[0]
for w in weights[1:]:
    u=[0]*(jmax+1)
    u[0]=min(v[0],v[1])+w*cosbank[0]
    for j in range(1,jmax):
        u[j]=min(v[j-1],v[j],v[j+1])+w*cosbank[j]
    u[-1]=min(v[-2],v[-1])+w*cosbank[-1]
    v=u
opt=min(v)
# Rigorous total integral lower, including angle rounding, approximation of
# cos, interval-integral rounding, and the entire infinite Fourier tail.
# L1(k) <=3/2; tail L1 after T <=7/(3T).
err=F(3,2)*(F(3,2)*eta+F(2,Q))+2*N*(2*tail+F(1,Q))
# Sharpen all remaining tail from exact S(T) <= 1/64.
S_upper=F(0)
for nu in range(4):
    z=sum(F((-1)**j*(T//2)**(2*j+nu),factorial(j)*factorial(j+nu))
          for j in range(m+1))
    e=F((T//2)**(2*m+2+nu),factorial(m+1)*factorial(m+1+nu))
    assert T*T < 4*(m+2)*(m+2+nu)
    S_upper+=(1 if nu in (0,3) else 2)*(abs(z)+e)**2
assert S_upper < F(1,64)
tailL1=F(7,24*T)
bound=F(opt,Q*Q)-err-tailL1
assert bound > F(1,1000), (str(F(opt,Q*Q)),str(bound))
# An independent small DP brute comparator.
smallweights=weights[:8]
def alltiny(i,j,cost):
    if i==len(smallweights):return cost
    return min(alltiny(i+1,k,cost+smallweights[i]*cosbank[k])
               for k in range(max(0,j-1),min(jmax,j+1)+1))
exacttiny=alltiny(1,0,smallweights[0]*cosbank[0])
p=[INF]*(jmax+1);p[0]=smallweights[0]*cosbank[0]
for w in smallweights[1:]:
    p=[min(p[max(0,j-1):min(jmax,j+1)+1])+w*cosbank[j]
       for j in range(jmax+1)]
assert min(p)==exacttiny
print(json.dumps({
    "candidate_constant":str(1/d),"angular_speed":str(d),
    "grid_step":str(F(1,H)),"angle_step":str(eta),
    "T":T,"signed_integral_cells":N,"angle_states":jmax+1,
    "antiderivative_degree":2*m+2,"common_denominator_bits":L.bit_length(),
    "fixed_grid_Q":Q,"weight_polynomial_tail":str(tail),
    "integer_DP_opt":str(opt),
    "DP_floor_1e9":(F(opt,Q*Q)*10**9).numerator//(F(opt,Q*Q)*10**9).denominator,
    "whole_line_lower_floor_1e9":(bound*10**9).numerator//(bound*10**9).denominator,
    "whole_line_lower_gt":"1/1000",
    "S_T_upper_lt":"1/64",
    "refined_tail_L1_upper":str(tailL1),
    "DP_transitions_upper":3*N*(jmax+1),
    "tiny_brute_exact":True,"status":"PASS"
},indent=2,sort_keys=True))

