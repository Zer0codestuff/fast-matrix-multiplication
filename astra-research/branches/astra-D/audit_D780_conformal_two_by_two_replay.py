#!/usr/bin/env python3
"""Replay the three exact side-two conformal formulas in D780."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import json
import sympy as s
I=s.I
K=s.diag(1,-1)
def M(z):
    z=s.expand_complex(z)
    return s.Matrix([[s.re(z),-s.im(z)],[s.im(z),s.re(z)]])
def σ(z,e):return s.conjugate(z) if e else z
def pack(a,b,c,l,e,d):
    return M(a)*K**e, M(σ(b,e))*K**d, l*(M(c)*K**((e+d)%2)).T
def aligned(nodes):
    return [pack(a,a,a*a,p/(s.Abs(a)**4),e,d)
            for e,d in product(range(2),repeat=2) for a,p in nodes]
real_nodes=[(s.Integer(1),s.Rational(1,3)),((-1+s.sqrt(3)*I)/2,s.Rational(1,3)),((-1-s.sqrt(3)*I)/2,s.Rational(1,3))]
dyadic_nodes=[(a,s.Rational(1,4)) for a in map(s.sympify,(1,1+I,I,-1+I))]
gauss=[pack(a,b,c,s.Rational(1,4),e,d)
       for e,d in product(range(2),repeat=2) for a,b,c in [(1,1,1-I),(I,I,-1-I),(1+I,1+I,I)]]
def tensor(ts):
    C=defaultdict(lambda:s.Integer(0))
    for A,B,D in ts:
        for i,j,k,l,m,n in product(range(2),repeat=6):
            C[i,j,k,l,m,n]+=A[i,j]*B[k,l]*D[m,n]
    return {k:x for k,v in C.items() if (x:=s.simplify(v))}
def gram(M):
    G=s.simplify(M.T*M);a=G[0,0]
    assert a.is_positive and G==a*s.eye(2)
    return a
want={(i,j,j,k,k,i):s.Integer(1) for i,j,k in product(range(2),repeat=3)}
out={}
for name,ts in [('gauss_dyadic',gauss),('aligned_real',aligned(real_nodes)),('aligned_dyadic',aligned(dyadic_nodes))]:
    assert tensor(ts)==want
    amplitude=s.simplify(sum(s.sqrt(gram(A)*gram(B)*gram(C)) for A,B,C in ts))
    if name.endswith('dyadic'):
        assert all(x.is_Rational and int(x.q)&(int(x.q)-1)==0 for tr in ts for M0 in tr for x in M0), (name, {x for tr in ts for M0 in tr for x in M0})
    if name.startswith('aligned'):assert amplitude==4
    else:assert amplitude==2+2*s.sqrt(2)
    out[name]={'products':len(ts),'sum_operator_norm_products':str(amplitude),'equations':64,'nonzero_target':len(want)}
Path('audit-D780-conformal-two-by-two.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
