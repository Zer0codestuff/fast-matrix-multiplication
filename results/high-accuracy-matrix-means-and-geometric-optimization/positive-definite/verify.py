import json
from fractions import Fraction as F
from math import isqrt
from random import Random
rng=Random(601)
# Exact affine expressions a+b log 2.
class L:
    def __init__(self,a=0,b=0): self.a=F(a); self.b=F(b)
    def __add__(self,o):
        o=asL(o);return L(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return L(-self.a,-self.b)
    def __sub__(self,o):return self+-asL(o)
    def __rsub__(self,o):return asL(o)+-self
    def __mul__(self,o):return L(self.a*F(o),self.b*F(o))
    __rmul__=__mul__
    def __truediv__(self,o):return self*(1/F(o))
    def __eq__(self,o):o=asL(o);return (self.a,self.b)==(o.a,o.b)
def asL(o):return o if isinstance(o,L) else L(o)
def p2(e):return F(2**e) if e>=0 else F(1,2**(-e))
# rational interval with exact endpoints
class I:
    def __init__(self,a=0,b=None):self.a=F(a);self.b=F(a if b is None else b);assert self.a<=self.b
    def __add__(self,o):
        o=asI(o);return I(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return I(-self.b,-self.a)
    def __sub__(self,o):return self+-asI(o)
    def __rsub__(self,o):return asI(o)+-self
    def __mul__(self,o):
        o=asI(o);v=[a*b for a in (self.a,self.b) for b in(o.a,o.b)];return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=asI(o);assert o.a*o.b>0;return self*I(1/o.b,1/o.a)
    def __rtruediv__(self,o):return asI(o)/self
def asI(o):return o if isinstance(o,I) else I(o)
nlog=180; q=F(1,3)
lo=2*sum(q**(2*k+1)/(2*k+1) for k in range(nlog))
hi=lo+2*q**(2*nlog+1)/((2*nlog+1)*(1-q*q))
ln2=I(lo,hi)
def ev(x):return I(x.a)+ln2*x.b
def sq(x): # exact interval square
    x=asI(x);return I(0 if x.a<=0<=x.b else min(x.a*x.a,x.b*x.b),max(x.a*x.a,x.b*x.b))
def absupper(x):return max(abs(x.a),abs(x.b))
def rootlo(x):
    assert x>=0
    return F(isqrt((x*p2(512)).numerator//(x*p2(512)).denominator),2**256)
def positive_sq(x):
    assert x.a>=0;return x
def dot(A,B):return sum(x*y for a,b in zip(A,B) for x,y in zip(a,b))
def sym(n,rand=True):
    A=[[F(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            v=F(rng.randrange(-8,9),4) if rand else F(0)
            A[i][j]=A[j][i]=v
    return A
def diag(d):return [[x if i==j else F(0) for j in range(len(d))]for i,x in enumerate(d)]
def mm(A,B):return [[sum(x*y for x,y in zip(a,b))for b in zip(*B)]for a in A]
def scale(A,c):return [[x*c for x in a]for a in A]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def trmul(A,B):return dot(A,B)
def h(e,i,j):
    s=e[i]-e[j]
    if not s:return L(1)
    a=p2(e[i]);b=p2(e[j])
    return L(0,F(s,2)*(a+b)/(a-b))
def hp(e,i,j):
    s=e[i]-e[j]
    if not s:return L(0)
    a=p2(e[i]);b=p2(e[j]);return L((a+b)/(2*(a-b)),-s*a*b/(a-b)**2)
def lf1(e,i,j):
    a=p2(e[i]);b=p2(e[j])
    return L(1/a) if a==b else L(0,F(e[i]-e[j])/(a-b))
def lf2(e,i,j,k):
    # symmetric divided difference, reorder repeated abscissae so x!=z.
    inds=sorted([i,j,k],key=lambda t:e[t])
    i,j,k=inds;a=p2(e[i]);b=p2(e[k])
    if a==b:return L(-1/(2*a*a))
    return (lf1(e,i,j)-lf1(e,j,k))/(a-b)
def Hess(e,U,V):
    n=len(e);return sum((h(e,i,j)*(U[i][j]*V[i][j]) for i in range(n)for j in range(n)),L())
def grouped(e,W,U):
    n=len(e);assert len(set(e))==n
    t=sum((hp(e,i,j)*((-W[i][i]+W[j][j])*U[i][j]**2) for i in range(n)for j in range(n)),L())
    for i in range(n):
        for j in range(n):
            for k in range(n):
                if i==k:continue
                a=p2(e[k]);b=p2(e[i]);K=(a+b)*W[k][i]/(2*(a-b))
                t+=(h(e,i,j)-h(e,k,j))*(2*U[i][j]*U[k][j]*K)
    return t
def frechet(e,W,U):
    n=len(e); a=diag([p2(x)for x in e])
    def ant(X,Y):return scale(add(mm(X,Y),mm(Y,X)),F(-1,2))
    E=ant(W,a);J=ant(U,a);K=ant(U,E)
    # covariant derivative of -<U,Dlog[A]J>. Formula no eigenframe differentiation.
    t=L()
    for i in range(n):
        for j in range(n):
            d=lf1(e,i,j)*K[i][j]
            for k in range(n):
                d+=lf2(e,i,k,j)*(E[i][k]*J[k][j]+J[i][k]*E[k][j])
            t-=d*U[i][j]
    return t
def radial(e,U):
    z2=sum(x*x for x in e)
    return F(sum(e[i]*U[i][i] for i in range(len(e)))**2,z2) if z2 else F(0)
def check_mixed(e,W,U):
    t=frechet(e,W,U); hu=Hess(e,U,U);hw=Hess(e,W,W)
    if len(set(e))==len(e):assert t==grouped(e,W,U)
    vu=ev(hu);vw=ev(hw); te=ev(t)
    ru=ev(hu-radial(e,U));rw=ev(hw-radial(e,W))
    assert min(vu.a,vw.a,ru.a,rw.a)>=0
    nu=dot(U,U);nw=dot(W,W)
    assert absupper(te)<=rootlo(nw)*vu.a+2*rootlo(nu*vu.a*vw.a)
    assert absupper(te)<=2*rootlo(nw)*ru.a+4*rootlo(nu*ru.a*rw.a)
    E=diag([F(x)for x in e])
    assert frechet(e,W,E)==0
    return t
# Independent rational-interval barrier derivatives from Phi=R S-f.
def check_barrier(e,W,U,t):
    # f = 2 f0, gradient at identity df(U)=-2 sum z_i U_ii.
    f=sq(ln2)*sum(x*x for x in e)
    fu=ln2*(-2*sum(e[i]*U[i][i]for i in range(len(e))))
    fw=ln2*(-2*sum(e[i]*W[i][i]for i in range(len(e))))
    hu=2*ev(Hess(e,U,U));hw=2*ev(Hess(e,W,W));hwu=2*ev(Hess(e,W,U))
    tt=2*ev(t)
    sb=p2(rng.randrange(-7,8));slack=p2(rng.randrange(-12,10))
    rb=f.b/sb+slack
    psi=I(rb)-f/sb; phi=rb*sb-f
    assert min(psi.a,phi.a)>0
    ur,us,wr,ws=[F(rng.randrange(-5,6),4)for _ in range(4)]
    du=ur*sb+rb*us-fu;dw=wr*sb+rb*ws-fw
    uu=2*ur*us-hu;ww=2*wr*ws-hw;wu=wr*us+ur*ws-hwu
    Hu=sq(du/phi)-uu/phi+hu;Hw=sq(dw/phi)-ww/phi+hw
    Tu=-2*dw*sq(du)/(phi*phi*phi)+(dw*uu+2*du*wu)/(phi*phi)+tt/phi+tt
    # Compare to direct decomposition Hess B = A²+B²+C²+D².
    cup=F(us,sb); cw=F(ws,sb)
    psu=ur-fu/sb+f*us/(sb*sb)
    psw=wr-fw/sb+f*ws/(sb*sb)
    b2u=(hu-2*fu*cup+2*f*cup*cup)/(sb*psi)
    b2w=(hw-2*fw*cw+2*f*cw*cw)/(sb*psi)
    au=ev(Hess(e,U,U)-radial(e,U))*2/(sb*psi)
    aw=ev(Hess(e,W,W)-radial(e,W))*2/(sb*psi)
    # interval overlap used for two distinct expressions; certify PSD under exact bounds
    assert min(b2u.a,b2w.a,Hu.a,Hw.a)>=0
    H2u=sq(psu/psi)+b2u+cup*cup+hu
    H2w=sq(psw/psi)+b2w+cw*cw+hw
    assert max(H2u.a,Hu.a)<=min(H2u.b,Hu.b)
    assert max(H2w.a,Hw.a)<=min(H2w.b,Hw.b)
    assert b2u.a>=au.b or max(b2u.a,au.a)<=min(b2u.b,au.b)
    assert b2w.a>=aw.b or max(b2w.a,aw.a)<=min(b2w.b,aw.b)
    assert absupper(Tu)<=32*rootlo(Hw.a)*Hu.a
    dB=-du/phi+fu
    assert absupper(dB)**2<=(2+2*f.a)*Hu.a
# Rational QP, exact active halfspace and literal bisection dual-gap certificate.
def solve(A,b):
    n=len(b);M=[list(a)+[b[i]]for i,a in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n)if M[k][i]);M[i],M[k]=M[k],M[i]
        a=M[i][i];M[i]=[x/a for x in M[i]]
        for k in range(n):
            if k!=i:
                a=M[k][i];M[k]=[x-a*y for x,y in zip(M[k],M[i])]
    return [a[-1]for a in M]
def vd(a,b):return sum(x*y for x,y in zip(a,b))
def qval(H,g,u):return vd(g,u)+F(1,2)*vd(u,[vd(a,u)for a in H])
def opt(H,g,b,c,r2,P):
    n=len(g);calls=0
    def ev(lam):
        nonlocal calls
        calls+=1
        A=[[H[i][j]+(lam*P[i] if i==j else 0)for j in range(n)]for i in range(n)]
        u=solve(A,[-x for x in g])
        if b is not None and vd(b,u)>-c:
            v=solve(A,b);t=(vd(b,u)+c)/vd(b,v);u=[x-t*y for x,y in zip(u,v)]
        assert b is None or vd(b,u)<=-c
        return u,vd(u,[p*x for p,x in zip(P,u)])
    u,s=ev(F(0))
    if s<=r2:return u,F(0),F(0),calls
    l=F(0);h=F(1)
    while True:
        u,s=ev(h)
        if s<=r2:break
        h*=2
    tol=p2(-45)
    while h*(r2-s)/2 > tol:
        m=(l+h)/2;v,t=ev(m)
        if t<=r2:h=m;u=v;s=t
        else:l=m
        assert calls<500
    return u,h,h*(r2-s)/2,calls
checks=distinct=repeat=barriers=0
for n in (2,3,4,5):
    spectra=[list(range(n)),[(-1)**i*(i+1)*32 for i in range(n)],[128]*n, [0 if i%2==0 else 300 for i in range(n)], [0]*n]
    for e in spectra:
        for i in range(4):
            W=sym(n);U=sym(n)
            # Purely off-diagonal and mostly radial variations exercise correction.
            if i==1:
                for j in range(n):U[j][j]+=e[j]*3
            if i==2:
                for j in range(n):W[j][j]+=e[j]*2
            t=check_mixed(e,W,U);checks+=1
            if len(set(e))==n:distinct+=1
            else:repeat+=1
            # avoid exact zero-decrement equality degeneracies in finite interval comparisons
            check_barrier(e,W,U,t);barriers+=1
# exact radial cancellation at nonzero scalar spectrum/identity also counted
qchecks=qcalls=active=0
for n in (2,3,6):
    for k in range(12):
        C=[[F(rng.randrange(-4,5),4)for _ in range(n)]for _ in range(n)]
        P=[F(1+i%2)for i in range(n)]
        H=add(mm(C,list(map(list,zip(*C)))),diag(P))
        g=[F(rng.randrange(-64,65),8)for _ in range(n)]
        if k%4==0:g=[F(0)]*n
        b=None if k%2==0 else [F(3)]+[F(rng.randrange(-8,9),8)for _ in range(n-1)]
        c=F(1,32) if b else F(0);r2=F(1,16)
        u,lam,gap,calls=opt(H,g,b,c,r2,P)
        norm=vd(u,[p*x for p,x in zip(P,u)]);assert norm<=r2
        assert b is None or vd(b,u)<=-c
        assert gap==lam*(r2-norm)/2 and gap<=p2(-45)
        # Exact stationarity with correct halfspace multiplier.
        grad=[vd(H[i],u)+g[i]+lam*P[i]*u[i]for i in range(n)]
        if b is not None and vd(b,u)==-c:
            mu=-grad[0]/b[0];assert mu>=0
            assert all(x+mu*y==0 for x,y in zip(grad,b));active+=1
        else:assert all(x==0 for x in grad)
        qchecks+=1; qcalls+=calls
# Complex Hermitian test, comparing grouped complex derivative to the exact
# realified Frechet computation, where every eigenvalue is repeated.
def hmt(n):
    re=sym(n);im=[[F(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            x=F(rng.randrange(-7,8),4);im[i][j]=x;im[j][i]=-x
    return re,im
def realify(Z):
    re,im=Z;n=len(re)
    return [re[i]+[-x for x in im[i]]for i in range(n)]+[im[i]+re[i]for i in range(n)]
def cgrouped(e,W,U):
    Wr,Wi=W;Ur,Ui=U;n=len(e)
    t=sum((hp(e,i,j)*((-Wr[i][i]+Wr[j][j])*(Ur[i][j]**2+Ui[i][j]**2))for i in range(n)for j in range(n)),L())
    for i in range(n):
        for j in range(n):
            for k in range(n):
                if i==k:continue
                a=p2(e[k]);b=p2(e[i]);q=(a+b)/(2*(a-b))
                tr=(Ur[i][j]*Ur[k][j]+Ui[i][j]*Ui[k][j])*Wr[k][i]-(Ui[i][j]*Ur[k][j]-Ur[i][j]*Ui[k][j])*Wi[k][i]
                t+=(h(e,i,j)-h(e,k,j))*(2*q*tr)
    return t
cx=0
for n in (2,3,4,5):
    for e in (list(range(n)),[(-1)**i*(i+1)*32 for i in range(n)]):
        for k in range(5):
            W=hmt(n);U=hmt(n);Wr=realify(W);Ur=realify(U)
            t=cgrouped(e,W,U)
            assert t==frechet(e+e,Wr,Ur)/2
            hu=Hess(e+e,Ur,Ur)/2;hw=Hess(e+e,Wr,Wr)/2
            vu=ev(hu);vw=ev(hw);te=ev(t)
            ru=ev(hu-radial(e+e,Ur)/2);rw=ev(hw-radial(e+e,Wr)/2)
            nu=dot(Ur,Ur)/2;nw=dot(Wr,Wr)/2
            assert min(vu.a,vw.a,ru.a,rw.a)>=0
            assert absupper(te)<=rootlo(nw)*vu.a+2*rootlo(nu*vu.a*vw.a)
            assert absupper(te)<=2*rootlo(nw)*ru.a+4*rootlo(nu*ru.a*rw.a)
            E=diag([F(x)for x in e+e]);assert frechet(e+e,Wr,E)==0
            cx+=1

print(json.dumps(dict(complex_symbolic_equalities=cx,mixed_third_checks=checks,distinct_exact_symbolic_derivative_equalities=distinct,repeated_spectrum_mixed_checks=repeat,radial_cancellation_checks=checks,barrier_interval_checks=barriers,qp_exact_gap_checks=qchecks,qp_exact_rational_systems=qcalls,qp_active_halfspaces=active,ln2_positive_series_terms=nlog,qp_gap_bits=45),sort_keys=True,indent=2))

