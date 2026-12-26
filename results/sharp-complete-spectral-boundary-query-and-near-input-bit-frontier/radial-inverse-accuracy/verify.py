from fractions import Fraction as F
from math import comb
import json

class C:
    __slots__=('a','b')
    def __init__(self,a=0,b=0): self.a=F(a); self.b=F(b)
    def __add__(self,z):
        z=z if isinstance(z,C) else C(z)
        return C(self.a+z.a,self.b+z.b)
    __radd__=__add__
    def __neg__(self):return C(-self.a,-self.b)
    def __sub__(self,z):return self+-asC(z)
    def __rsub__(self,z):return asC(z)+-self
    def __mul__(self,z):
        z=asC(z)
        return C(self.a*z.a-self.b*z.b,self.a*z.b+self.b*z.a)
    __rmul__=__mul__
    def n2(self):return self.a*self.a+self.b*self.b
    def inv(self):return C(self.a/self.n2(),-self.b/self.n2())
    def __truediv__(self,z):return self*asC(z).inv()
    def __rtruediv__(self,z):return asC(z)*self.inv()
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        r=C(1);b=self
        while n:
            if n&1:r=r*b
            b=b*b;n//=2
        return r
    def __eq__(self,z):
        z=asC(z);return self.a==z.a and self.b==z.b
def asC(z):return z if isinstance(z,C) else C(z)

counts=dict(cap=0,shift=0,mass=0,tilt=0,bank=0,anchor=0)
us=[C(1),C(-1),C(F(3,5),F(4,5)),C(0,-1)]
# Every lambda tested is either filtered by exact cap membership or known
# inside the unit disk; distances are exact squared rationals.
args=[C(0),C(-1),C(1),C(0,1),C(F(3,5),F(4,5)),C(F(-4,5),F(3,5)),C(F(1,2),F(1,4)),C(F(7,8))]
for c1 in [F(1),F(3,2),F(7,4)]:
    t=c1/2;eta=(1-t)/2
    for e in [F(1,4),F(1,16),F(1,32)]:
        rho=eta*e/2;B=(t+1-eta)*e;rmax=rho+B;a=eta*e/rmax;s=1+eta*e/2
        # choose uniform safe number of equal steps.
        M=1
        while 2*(B/M)/(a*rho)>F(1,4):M*=2
        h=B/M
        for u in us:
            for depth in [0,c1*e/2,c1*e]:
                w=(1-depth)*u;z0=w+t*e*u;p=w+B*u;pmag=1-depth+B
                assert pmag>=1+eta*e and p.n2()==pmag**2
                for z in args:
                    if (z-z0).n2()<e*e:continue
                    for i in [0,1,M//2,M-1,M]:
                        pi=w+i*h*u
                        assert (z-pi).n2()>=(eta*e)**2
                        counts['cap']+=1
                # Several literal pole-shift truncations for p_i in the
                # interior of the cap corridor, using actual rational complex values.
                for i in [0,M//2,M-1]:
                    old=w+i*h*u;new=old+h*u;rr=rho+i*h;rn=rr+h;v=h/rn
                    for m in [1,3]:
                        for L in [2,6]:
                            co=[(1-v)**m*comb(m+l-1,l)*v**l for l in range(L)]
                            assert sum(co)<=1;counts['mass']+=1
                            tail=(2/a)**m*(2*v/a)**L/(1-2*v/a)
                            for z in args[:5]:
                                if (z-z0).n2()<e*e:continue
                                trunc=sum(co[l]*(-u)**l*(rn/(z-new))**(m+l) for l in range(L))
                                err=(rr/(z-old))**m-trunc
                                assert err.n2()<=tail*tail;counts['shift']+=1
                # Exterior pole Taylor expansion and tilted negative binomial
                # tail using pmag exact because u is a rational unit vector.
                for m in [1,2,4]:
                    for L in [2,8,24]:
                        Btail=s**(-L)*(rmax/(pmag-s))**m
                        assert pmag-s>=eta*e/2
                        for z in args[:5]:
                            trunc=(rmax/(-p))**m * sum(comb(m+l-1,l)*(z/p)**l for l in range(L))
                            err=(rmax/(z-p))**m-trunc
                            assert err.n2()<=Btail*Btail
                            counts['tilt']+=1
# Actual shared polynomial evaluation using rational complex arithmetic.
# Assemble a literal finite exterior Taylor sum and the exact q(w)=1
# normalization, then apply to several nonnormal triangular similarities.
def mv(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
def vadd(x,y):return [a+b for a,b in zip(x,y)]
def vs(a,x):return [a*b for b in x]
for u in us:
    w=F(7,8)*u;p=F(9,8)*u;rho=F(1,64);r=F(3,16)
    P=[sum(C(F(1,3))*(r/(-p))**m*comb(m+l-1,l)/p**l for m in [1,2,3]) for l in range(9)]
    q=[C(1)]+[C(0)]*len(P)
    for l,a in enumerate(P):
        q[l]=q[l]+w*a/rho;q[l+1]=q[l+1]-a/rho
    assert sum(a*w**j for j,a in enumerate(q))==1;counts['anchor']+=1
    for lo in [C(F(1,2)),F(7,8)*u]:
        for sh in [F(0),F(1,8),F(-3,4)]:
            hi=C(F(1,2),F(1,4));A=[[hi,sh*(lo-hi)],[C(0),lo]]
            g=[C(F(2,3),F(-1,5)),C(F(3,7))]
            powers=[g]
            for j in range(len(q)-1):powers.append(mv(A,powers[-1]))
            bybank=[C(0),C(0)]
            for a,x in zip(q,powers):bybank=vadd(bybank,vs(a,x))
            direct=[C(0),C(0)]
            for a in reversed(q):direct=vadd(mv(A,direct),vs(a,g))
            assert direct==bybank;counts['bank']+=2
print(json.dumps(counts,sort_keys=True))
