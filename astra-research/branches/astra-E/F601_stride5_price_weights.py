#!/usr/bin/env python3
from fractions import Fraction as Q
import json
from pathlib import Path
p=Path(__file__).parent
def poly(l):return l**7-19*l**5-6160*l*l+22864
L=Q(6);H=Q(7)
assert poly(L)<0<poly(H)
for i in range(110):
    m=(L+H)/2
    if poly(m)<0:L=m
    else:H=m
def w(l):
    a=18/(l*l-19)
    return 1,a,(2+2*a)/l,2/l
lo=w(H);hi=w(L)
scale=10**27
ab=[(Q(x*scale).__floor__(),Q(y*scale).__ceil__()) for x,y in zip(lo,hi)]
(p/'F601_EXACT_WEIGHTS_BRACKET.txt').write_text('\n'.join(f'{a} {b}' for a,b in ab)+'\n')
(p/'F601_LAMBDA5_EXACT_BRACKET.json').write_text(json.dumps({'lambda_low':str(L),'lambda_high':str(H),'weight_low':list(map(str,lo)),'weight_high':list(map(str,hi))},indent=1)+'\n')
