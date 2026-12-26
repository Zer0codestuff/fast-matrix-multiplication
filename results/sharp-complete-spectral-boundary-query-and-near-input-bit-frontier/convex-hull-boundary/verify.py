from fractions import Fraction as F
from math import comb, factorial, ceil
import json

class C:
    __slots__=('a','b')
    def __init__(self,a=0,b=0):self.a=F(a);self.b=F(b)
    def __add__(self,z):
        z=asC(z);return C(self.a+z.a,self.b+z.b)
    __radd__=__add__
    def __neg__(self):return C(-self.a,-self.b)
    def __sub__(self,z):return self+-asC(z)
    def __rsub__(self,z):return asC(z)+-self
    def __mul__(self,z):
        z=asC(z);return C(self.a*z.a-self.b*z.b,self.a*z.b+self.b*z.a)
    __rmul__=__mul__
    def n2(self):return self.a*self.a+self.b*self.b
    def n1(self):return abs(self.a)+abs(self.b)
    def star(self):return C(self.a,-self.b)
    def inv(self):return self.star()/self.n2() if False else C(self.a/self.n2(),-self.b/self.n2())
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
def mv(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
def vadd(x,y):return [a+b for a,b in zip(x,y)]
def vs(a,x):return [a*b for b in x]
def n2v(x):return sum(z.n2() for z in x)

# Rational Taylor approximation to exp with rigorously controlled absolute
# complex error. |z|<=n1(z), tail<=2^-L exp(2|z|)<=2^(-L+4 ceil(n1(z))).
def ex(z,prec=70):
    z=asC(z);L=prec+4*ceil(z.n1())+2
    s=C(1);term=C(1)
    for j in range(1,L):
        term=term*z/j;s=s+term
    return s,F(1,2**prec)

counts=dict(shift_bank=0,shift_radius=0,grid_centers=0,support_log_bracket=0,diameter=0,halfplane=0,integral=0,laplace_tail=0,integrated_bank=0,moment=0,antipodal=0,strict_margin=0)
# Shared shifted powers and guarded spectral radius on exact triangular
# nonnormal similarities, including translation.
for gamma in [F(0),F(1,8),F(-1,4)]:
    for ls in [(C(-1),C(F(1,2),F(1,4))),(C(2,1),C(3,1))]:
        l0,l1=ls;A=[[l0,gamma*(l1-l0)],[C(0),l1]]
        # physical g=V * eigen-coefficient vector (both nonzero)
        eig=[C(1,F(1,4)),C(F(1,2),F(-1,3))]
        g=[eig[0]+gamma*eig[1],eig[1]]
        powers=[g]
        for j in range(8):powers.append(mv(A,powers[-1]))
        K=(1+abs(gamma))**2
        # Coarse direct guards use ||V|| and ||V^-1||<=1+|gamma|.
        for xi in [C(0),C(F(1,3),F(-1,4)),C(2,2),C(-1)]:
            B=[[l0-xi,gamma*(l1-l0)],[C(0),l1-xi]]
            R2=max((l-xi).n2() for l in ls)
            direct=g
            for m in range(1,9):
                direct=mv(B,direct)
                bybank=[C(0),C(0)]
                for j in range(m+1):
                    bybank=vadd(bybank,vs(comb(m,j)*(-xi)**(m-j),powers[j]))
                assert bybank==direct;counts['shift_bank']+=2
                lo=min(z.n2() for z in eig)/(1+abs(gamma))**2
                hi=(1+abs(gamma))**2*n2v(eig)
                assert lo*R2**m<=n2v(direct)<=hi*R2**m;counts['shift_radius']+=1
# Exact offline relative grid stop on a diagonal two-label case. Compare
# powers rather than extracting the real 2m-th root. Search an actual grid.
ls=[C(F(-1,2),F(1,8)),C(F(1,2),F(1,8))];D2=(ls[0]-ls[1]).n2();m=4
for level in range(1,10):
    h=F(1,2**level);best=None;center=None
    for i in range(-2**level,2**level+1):
        for j in range(-2**level,2**level+1):
            z=C(i*h,j*h)
            val=sum((l-z).n2()**m for l in ls)/2
            if best is None or val<best:best=val;center=z
            counts['grid_centers']+=1
    if (16*h)**(2*m)<=best:break
else:raise AssertionError('grid stop')
R2=max((l-center).n2() for l in ls)
assert (R2/4)**m<=best<=((9*D2)/4)**m
# Support exponentials: actual Taylor vector compared against the analytic
# endpoint growth after direct similarity. Scalar exp enclosed exactly.
us=[C(1),C(0,1),C(F(3,5),F(4,5)),C(F(-4,5),F(3,5))]
labels=[C(F(-1,2),F(-1,4)),C(F(3,4),F(1,8))]
for gma in [F(0),F(1,4),F(-1,8)]:
    g=[C(1)+gma*C(F(1,2)),C(F(1,2))]
    for u in us:
        u0=u.star();hh=max((u0*l).a for l in labels)
        for T in [1,3,7]:
            a0,er0=ex(T*u0*labels[0]);a1,er1=ex(T*u0*labels[1])
            vg=[a0+gma*a1/2,a1/2]
            eh,erh=ex(T*hh);bnd=eh.a
            # ||V^-1|| <=1+|gma|, min eigen coefficient =1/2;
            # exact approximated scalar/vector error guards are conservative.
            err=er0+(1+abs(gma))*er1/2
            lo=(bnd-erh)/(2*(1+abs(gma)))-err
            hi=2*(1+abs(gma))*(bnd+erh)+err
            assert lo>0 and lo*lo<=n2v(vg)<=hi*hi
            counts['support_log_bracket']+=1
# Actual lower diameter from directional widths, comparing to exact squared
# maximum pair distance; include an antipodal case and a nonaxis segment.
for pts in [[C(-1),C(1),C(0,1)],[C(0),C(F(3,5),F(4,5)),C(F(1,5),F(2,5))]]:
    D2=max((x-y).n2() for x in pts for y in pts)
    widths=[max((u.star()*z).a for z in pts)-min((u.star()*z).a for z in pts) for u in us]
    assert max(widths)**2==D2;counts['diameter']+=1
# Halfplane final pole geometry, exact far-set segment distances.
for c1 in [F(1),F(3,2),F(7,4)]:
    t=c1/2;eta=(1-t)/2
    for e in [F(1,4),F(1,8)]:
        B=(t+1-eta)*e
        for u in us:
            for w in [C(0),C(F(1,4),F(1,8)),F(3,4)*u]:
                z0=w+t*e*u;p=w+B*u
                for lam in [C(0),C(1),C(-1),C(0,1),C(F(1,3),F(1,2))]:
                    if (u.star()*(lam-w)).a>c1*e or (lam-z0).n2()<e*e:continue
                    Z=u.star()*(p-lam)
                    assert Z.a>=eta*e
                    for j in range(9):assert (lam-w-F(j,8)*B*u).n2()>=(eta*e)**2
                    counts['halfplane']+=10
# Exact integrated Taylor coefficient recursion and actual rational exp
# enclosure for Laplace tail at moderately sized complex Z.
def integral(Z,k,T):
    v=Z*T;x,err=ex(-v)
    S=sum(v**j/factorial(j) for j in range(k+1))
    f=factorial(k)/Z**(k+1)
    ans=f*(1-x*S)
    return ans,f.n1()*S.n1()*err
for Z in [C(F(1,4)),C(F(1,2),F(1,4)),C(1,F(-1,2))]:
    for T in [F(1),F(3),F(8)]:
        E,ee=ex(-Z*T)
        for k in range(5):
            I,er=integral(Z,k,T)
            if k:
                prev,per=integral(Z,k-1,T)
                rec=(k*prev-T**k*E)/Z
                assert (I-rec).n2()<=(er+(k*per+T**k*ee)*Z.inv().n1())**2
                counts['integral']+=1
            r=F(1,8);m=k+1
            trunc=r**m*I/factorial(k)
            truth=(r/Z)**m
            et,eet=ex(-Z.a*T/2)
            cap=(2*r/Z.a)**m*(et.a+eet)+r**m*er/factorial(k)
            assert cap>=0 and (truth-trunc).n2()<=cap*cap
            counts['laplace_tail']+=1
# Actual integrated coefficient polynomial, anchored exactly at w, then
# shared matrix power bank on an explicit nonnormal triangular matrix.
w=C(F(1,8),F(1,4));u=C(F(3,5),F(4,5));B=F(1,2);r=F(1,4);rho=F(1,16);T=2
for m in [1,2,3]:
    pc=[]
    for j in range(6):
        I,er=integral(C(B),m+j-1,T)
        pc.append((-r*u.star())**m*(u.star()**j)*I/(factorial(m-1)*factorial(j)))
    P=[sum(pc[j]*comb(j,k)*(-w)**(j-k) for j in range(k,len(pc))) for k in range(len(pc))]
    q=[C(1)]+[C(0)]*len(P)
    for j,a in enumerate(P):q[j]=q[j]+w*a/rho;q[j+1]=q[j+1]-a/rho
    assert sum(a*w**j for j,a in enumerate(q))==1
    A=[[C(F(1,4)),C(F(1,8),F(-1,16))],[C(0),C(F(1,2))]];g=[C(1),C(F(1,3))]
    powers=[g]
    for _ in range(len(q)-1):powers.append(mv(A,powers[-1]))
    bybank=[C(0),C(0)]
    for a,z in zip(q,powers):bybank=vadd(bybank,vs(a,z))
    direct=[C(0),C(0)]
    for a in reversed(q):direct=vadd(mv(A,direct),vs(a,g))
    assert direct==bybank;counts['integrated_bank']+=2
# Cyclotomic arithmetic at p a power of two: Q[x]/(x^p+1), exact
# antipodal half-rotated roots of -1. Fourier moment identities.
for p in [4,8,16]:
    q=p//2-1;zero=(F(0),)*p
    def mon(k):
        k%=2*p;s=1
        if k>=p:k-=p;s=-1
        return tuple(F(s if i==k else 0) for i in range(p))
    one=mon(0)
    def add(a,b):return tuple(x+y for x,y in zip(a,b))
    def sc(a,v):return tuple(a*x for x in v)
    def asum(terms):
        a=zero
        for z in terms:a=add(a,z)
        return a
    def shift(a,k):return asum(sc(x,mon(i+k)) for i,x in enumerate(a) if x)
    r=F(7,8)
    aa=[sc(F(1,p),add(one,asum(sc(r**a,add(mon((2*j+1)*a),mon(-(2*j+1)*a))) for a in range(1,q+1)))) for j in range(p)]
    for b in range(q+1):
        assert asum(shift(aa[j],(2*j+1)*b) for j in range(p))==sc(r**b,one);counts['moment']+=1
    for j in range(p):
        z=mon(2*j+1)
        assert z!=one and mon((2*j+1)*p)==sc(-1,one)
        assert mon((2*((j+p//2)%p)+1))==sc(-1,z)
        counts['antipodal']+=1
        assert sc(r,add(sc(2,one),sc(-1,add(z,mon(-(2*j+1))))))!=zero
        counts['strict_margin']+=1
print(json.dumps(counts,sort_keys=True))
