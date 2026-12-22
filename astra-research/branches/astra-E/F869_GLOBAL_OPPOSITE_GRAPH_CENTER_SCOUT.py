#!/usr/bin/env python3
"""Degree-bounded global graph countermodels: exact epsilon saturation on D chart."""
import sympy as sp
from itertools import product
x,y,e,h=sp.symbols('x y e h')
def scan(sx,sy,k):
    f=x**4*y**4+e**sx*x**4+e**sy*y**4
    z=x**3*y**3-e**k
    I=sp.groebner([f,z,1-h*e],h,e,x,y,order='lex')
    sat=[p for p in list(I)if not p.has(h)]
    I0=sp.groebner([p.subs(e,0)for p in sat],x,y,order='lex')
    monos=all(len(sp.Poly(F,x,y).terms())==1 for F in I0)
    print(sx,sy,k,'initial',list(I0),'mono',monos,flush=True)
    if monos:
        mon=[sp.Poly(F,x,y).monoms()[0]for F in I0]
        n=sum(not any(i>=a and j>=b for a,b in mon)for i,j in product(range(26),repeat=2))
        print('mono length',n,'sat',sat,flush=True)
for sx,sy,k in [(10,11,9),(11,10,9),(8,9,7),(9,8,7),(12,13,10),(10,15,12),(15,10,12),(13,14,11),(14,13,11),(15,16,13),(16,15,13),(16,17,14),(17,16,14),(17,18,14),(18,17,14),(9,10,8),(10,9,8)]:
    scan(sx,sy,k)
