#!/usr/bin/env python3
from fractions import Fraction as Q
import json
d=330
A=Q(21,10)
delta=Q(923,1000)
rho=Q(757,10000)
dd=delta/A
arg=Q(37,10000)
assert Q(1,16)<1-delta<Q(1,2)
assert (1-delta)*(1-Q(11,2)/d)>rho
assert dd*(1-dd)>(Q(1,2)-arg)**2
assert 10000**10 < 37**10*2**81
upper=(Q(81,10)+Q(3,2))*arg
assert upper==Q(111,3125)
assert rho/A>upper
print(json.dumps(dict(status='PASS',degree=d,ratio=str(A),outer_distance=str(delta),outer_rate=str(rho),inner_distance=str(dd),binary_rate_lower=str(rho/A),lp_rate_upper=str(upper),certified_rate_gap=str(rho/A-upper)),indent=2))
