#!/usr/bin/env python3
from fractions import Fraction as F

class I:
    def __init__(self,l,u=None): self.l=F(l);self.u=self.l if u is None else F(u)
    def __add__(a,b):
        if not isinstance(b,I):b=I(b)
        return I(a.l+b.l,a.u+b.u)
    __radd__=__add__
    def __neg__(a):return I(-a.u,-a.l)
    def __sub__(a,b):return a+-b if isinstance(b,I) else a+I(-F(b))
    def __rsub__(a,b):return I(b)+-a
    def __mul__(a,b):
        if not isinstance(b,I):b=I(b)
        x=[a.l*b.l,a.l*b.u,a.u*b.l,a.u*b.u]
        return I(min(x),max(x))
    __rmul__=__mul__
    def __truediv__(a,b):
        if not isinstance(b,I):b=I(b)
        assert not b.l<=0<=b.u
        return a*I(1/b.u,1/b.l)
    def __rtruediv__(a,b):return I(b)/a

def ln(x,n=120):
    x=F(x)
    assert x>0
    y=(x-1)/(x+1);p=y
    out=F(0)
    for k in range(n):
        out+=p/(2*k+1)
        p*=y*y
    err=2*abs(p)/((2*n+1)*(1-y*y))
    return I(2*out-err,2*out+err)

LN2=ln(2)
def log2(x):return ln(x)/LN2
def H(x):
    x=F(x)
    return I(0) if x in (0,1) else -x*log2(x)-(1-x)*log2(1-x)

eps,b=F(3,10),F(13,2000)
v=1-eps;th=b/v
a=1-th*log2(3);R=th/a
bounds=[(F(0),F(1,8),F(".4578")),(F(1,8),F(1,4),F(".4485")),(F(1,4),F(3,8),F(".4442")),(F(3,8),F(1,2),F(".4429")),(F(1,2),F(1,2),F(".4429"))]
for lo,upper_h,delta in bounds:
    hgap=1-R*H(upper_h)-H(delta)
    bnd=eps/v+th+th*lo*log2(F(2,3))-a*delta
    assert hgap.l>0 and bnd.u<F("-.00055")
    print("mixed bin",str(lo),"h-gap lower",float(hgap.l),"bank upper",float(bnd.u))
for eps,b,v,d,widthmult in [(F(".30"),F(".0074"),F(".70"),F(".4394"),1),(F(".375"),F(".0014"),F(".8125"),F(".465"),2)]:
    private=v*(1-H(d))-widthmult*b
    bank=v*d-eps-widthmult*b
    assert private.l>0 and bank>0
    print("single threshold",float(eps),float(b),float(v),float(d),"private gap",float(private.l),"bank gap",float(bank))
print("ALL EXACT RATIONAL ENCLOSURES PASS")

