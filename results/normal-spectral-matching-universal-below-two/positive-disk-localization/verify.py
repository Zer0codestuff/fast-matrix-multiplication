#!/usr/bin/env python3
"""Exact certificate of the disk spectral-localization margin."""
import json
from fractions import Fraction as F
from math import factorial, comb

a, c, T, m = F(4,5), F(200,221), F(33,10), 11
assert m % 2 == 1 and c*T < 3
# Confirm angular moment via concrete binomial coefficient identity:
# (e^{i theta}+e^{-i theta})^{2j}/2^{2j}; constant coefficient.
moments = []
for j in range(m+1):
    mul = {0: 1}
    for _ in range(2*j):
        nxt = {}
        for k,v in mul.items():
            for d in (-1,1):
                nxt[k+d] = nxt.get(k+d,0) + v
        mul = nxt
    M = F(mul.get(0,0), 2**(2*j))
    assert M == F(comb(2*j,j),4**j)
    moments.append(M)

def conv(x,y):
    z = [F(0)]*(len(x)+len(y)-1)
    for i,xi in enumerate(x):
        for j,yj in enumerate(y):
            z[i+j] += xi*yj
    return z

def integral(z,b):
    # polynomial in t^2, integrate with weight t.
    return sum(v*b**(2*j+2)/F(2*j+2) for j,v in enumerate(z))

profile = [1+a,-a]
Z = integral(conv(profile,profile),F(1))
assert Z == F(151,150) == F(1,2)+a/2+a*a/6
M0 = integral(profile,F(1))
assert M0 == F(7,10)
P = [F((-1)**j,4**j*factorial(j)**2) *
     (F(1,2*j+2)+a*(F(1,2*j+2)-F(1,2*j+4)))
     for j in range(m+1)]
assert P == [F((-1)**j, factorial(2*j))*moments[j]*
             integral([F(0)]*j+profile,F(1)) for j in range(m+1)]
Q = [F((-1)**j,factorial(2*j))*c**(2*j) for j in range(m+1)]
Q[0] += 1
# Ratio of omitted consecutive cosine terms is at most this for all t<=T.
assert (c*T)**2 < (2*m+3)*(2*m+4)
I = integral(conv(conv(P,P),Q),T)
I_direct = sum(P[i]*P[j]*Q[k]*T**(2*(i+j+k)+2)/F(2*(i+j+k)+2)
       for i in range(m+1) for j in range(m+1) for k in range(m+1))
assert I == I_direct
E0 = M0*T**(2*m+2)/factorial(2*m+2)
L = I-T*T*E0*(2*M0+E0)
margin = L-Z
assert margin > F(1,1000)
# Additional simpler constants: indicator + C=7/3, and affine + C=20/9.
controls=[]
for aa, cc, TT, mm in [(F(0),F(6,7),F(3),9),(F(4,5),F(9,10),F(3),9)]:
    z=integral(conv([1+aa,-aa],[1+aa,-aa]),F(1))
    w=integral([1+aa,-aa],F(1))
    p=[F((-1)**j,4**j*factorial(j)**2)*
        (F(1,2*j+2)+aa*(F(1,2*j+2)-F(1,2*j+4))) for j in range(mm+1)]
    q=[F((-1)**j,factorial(2*j))*cc**(2*j) for j in range(mm+1)]
    q[0]+=1
    e=w*TT**(2*mm+2)/factorial(2*mm+2)
    ell=integral(conv(conv(p,p),q),TT)-TT*TT*e*(2*w+e)
    assert cc*TT < 3 and mm%2 == 1 and ell-z > F(1,200)
    controls.append({"matching_constant":str(2/cc),"certified_margin_gt":"1/200"})
# Output exact rational margin and floor for readability, no floating path.
print(json.dumps({
    "matching_constant":"221/100",
    "profile_alpha":str(a),
    "T":str(T),
    "taylor_index":m,
    "cos_argument_bound":str(c*T),
    "radial_mass_Z":str(Z),
    "uniform_G_remainder":str(E0),
    "poly_integral":str(I),
    "exact_lower_margin":str(margin),
    "lower_margin_floor_1e9":(margin*10**9).numerator//(margin*10**9).denominator,
    "certified_margin_gt":"1/1000",
    "angular_moment_checks":len(moments),
    "direct_monomial_terms":(m+1)**3,
    "simpler_constant_controls":controls,
    "status":"PASS"
},indent=2,sort_keys=True))

