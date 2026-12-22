#!/usr/bin/env python3
"""Exact p-adic diagonal matrix-multiplication gauge feasibility; individual summands integral."""
from F757_verify_width6_geometric_upper19 import *
from math import gcd
from functools import reduce

def vp(x,p):
    c=0;n=x.numerator;d=x.denominator
    while n%p==0:c+=1;n//=p
    while d%p==0:c-=1;d//=p
    return c
def normalize(row,rhs):
    g=reduce(gcd,row,0)
    if g:
        return tuple(v//g for v in row),Fraction(rhs,g)
    return tuple(row),Fraction(rhs)
def put(eq,row,rhs):
    row,rhs=normalize(row,rhs)
    if row not in eq or rhs>eq[row]:eq[row]=rhs
def test(eq):
    if not eq:return []
    w=len(next(iter(eq)))
    if eq.get((0,)*w,0)>0:return None
    if w==0:return []
    def parts(i):
        pos=[r for r in eq if r[i]>0];neg=[r for r in eq if r[i]<0];zer=[r for r in eq if r[i]==0]
        return pos,neg,zer
    allp=[parts(i) for i in range(w)]
    i=min(range(w),key=lambda j:len(allp[j][0])*len(allp[j][1])+len(allp[j][2]))
    pos,neg,zer=allp[i];ne={}
    dd=lambda r:r[:i]+r[i+1:]
    for r in zer:put(ne,dd(r),eq[r])
    for a,b in product(pos,neg):
        put(ne,dd(tuple(a0*(-b[i])+b0*a[i] for a0,b0 in zip(a,b))),eq[a]*(-b[i])+eq[b]*a[i])
    y=test(ne)
    if y is None:return None
    if len(y)<w-1:y += [Fraction(0)]*(w-1-len(y))
    bnd=lambda r:(eq[r]-sum(x*v for x,v in zip(dd(r),y)))/r[i]
    l=max(map(bnd,pos),default=None);u=min(map(bnd,neg),default=None)
    assert l is None or u is None or l<=u
    z=l if l is not None else (u if u is not None else Fraction(0))
    return y[:i]+[z]+y[i:]

for p in (2,3,5,7):
    for X,(m,n,b) in ((X8,(3,2,2)),(X11,(2,4,2))):
        eq={}; labels=[(j,i) for j,d in enumerate((m,n,b)) for i in range(2,d+1)]
        for A,B,C in X:
            for a,x,y in product(A,B,C):
                ab,ai=divmod(a[0],10);bi,bc=divmod(x[0],10);cb,cc=divmod(y[0],10)
                u=(ab,ai,bc);v=(cb,bi,cc)
                row=[int(u[j]==i)-int(v[j]==i) for j,i in labels]
                put(eq,row,-vp(A[a]*B[x]*C[y],p))
        z=test(eq)
        if z is not None:assert all(sum(a*x for a,x in zip(u,z))>=rhs for u,rhs in eq.items())
        print(p,len(X),len(eq),'feasible' if z is not None else 'infeasible',z)
