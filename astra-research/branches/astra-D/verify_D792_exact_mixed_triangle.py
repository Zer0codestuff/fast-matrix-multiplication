#!/usr/bin/env python3
"""Exact elimination and rational numerical certificate for the mixed triangle constant."""
from fractions import Fraction as F
import sympy as sp
from pathlib import Path
import json

q,v=sp.symbols('q v')
A=v*v+v+q
B=v*v+(q-v*v)**2
P=sp.expand(sp.diff(A,q)*B+A*sp.diff(B,q)/2)
Q=sp.expand(v*sp.diff(A,v)*B+v*A*sp.diff(B,v)/2-3*A*B)
target=-4*v**6*(v-1)*(2*v*v+2*v+1)
assert sp.expand(sp.resultant(P,Q,q)-target)==0
assert sp.expand(P.subs(v,1)-q*(2*q-1))==0
H=(v+sp.Rational(1,2))**2*(v*v+sp.Rational(1,4))/v**3
cub=8*v**3-4*v*v-2*v-3
assert sp.cancel(sp.diff(H,v)-(2*v+1)*cub/(16*v**4))==0
h=lambda z:8*z**3-4*z*z-2*z-3
l,u=F('1.065197717'),F('1.065197721')
# Isolate without binary floats: exact bisection independent of the displayed rounded decimal.
l,u=F(1),F(2)
for i in range(75):
    r=(l+u)/2
    if h(r)<0:l=r
    else:u=r
assert h(l)<0<h(u)
lo=(l+F(1,2))**2*(l*l+F(1,4))/u**3
hi=(u+F(1,2))**2*(u*u+F(1,4))/l**3
a,b=F('4.44628869'),F('4.44628870')
assert (a-1)**6<27*lo**4<=27*hi**4<(b-1)**6
assert F(45,16)**2<8
report=dict(deriv_q=sp.sstr(P),deriv_v=sp.sstr(Q),resultant=sp.sstr(target),
            isosceles_stationary_cubic=sp.sstr(cub),
            root_bracket=[str(l),str(u)],root_approx=(float(l)+float(u))/2,
            mixed_triangle_squared_bounds=[str(lo),str(hi)],
            recursive_global_lower_interval=[str(a),str(b)],
            mixed_gap_to_D791_upper_fraction_of_upper_less_than_percent=str((F('4.470367')-a)*100/F('4.470367')))
Path('verify-D792-exact-mixed-triangle.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
