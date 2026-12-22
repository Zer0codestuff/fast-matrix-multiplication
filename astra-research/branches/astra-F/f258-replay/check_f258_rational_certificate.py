#!/usr/bin/env python3
from fractions import Fraction as Q
import json
A=Q(83,40);delta=Q(467,500);rho=Q(539,10000);dd=delta/A
assert dd==Q(934,2075)
assert Q(33,500)>Q(1,16)
assert Q(33,500)-Q(33,500)*Q(11,2)/30 == rho
assert dd*(1-dd)>Q(199,400)**2
assert 400**10<2**87
assert (Q(87,10)+Q(3,2))/400==Q(51,2000)
assert rho/A>Q(51,2000)
print(json.dumps(dict(status='PASS',ratio=str(A),outer_distance=str(delta),outer_rate=str(rho),inner_distance=str(dd),binary_rate_lower=str(rho/A),lp_rate_upper=str(Q(51,2000)),certified_rate_gap=str(rho/A-Q(51,2000))),indent=2))
