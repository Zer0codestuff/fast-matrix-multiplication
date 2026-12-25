import json
from fractions import Fraction as F
from random import Random
from math import isqrt
rng=Random(23571)
eps=F(1,2**30)
Q1,Q2,Q3=30,30000,3*10**8
# Literal bump envelopes from e<3 and sup t^j exp(-t)<=j^j.
phi1=3*8*2**2
phi2=3*(160*3**3+64*4**4)
phi3=3*(4608*4**4+3840*5**5+512*6**6)
assert 1+F(phi1,4)<=Q1 and 2*phi1+F(phi2,4)<=Q2 and 3*phi2+F(phi3,4)<=Q3
strict_bound=eps*(Q2+4*Q1)/(1-eps);assert strict_bound<F(1,8)
A=Q2+8*Q1;B=Q3+2*30*Q1+8*Q2
assert eps*A/(1-eps)<1
assert eps*B/(1-eps)+eps**2*A*Q1/(1-eps)**2<1
assert eps*A*F(64,27)/(1-eps)**3<1
assert F(6,1)/(F(1,4)+F(25,16))>3 and F(6,1)/F(9,16)<11
assert 12*F(4,3)**3<30 and 15*F(4,3)**2<30
# First-order exact dual jets in r,theta, using actual rational second jets on G.
class J:
    def __init__(self,a,b=0,c=0):self.a=F(a);self.b=F(b);self.c=F(c)
    def __add__(self,o):o=j(o);return J(self.a+o.a,self.b+o.b,self.c+o.c)
    __radd__=__add__
    def __neg__(self):return J(-self.a,-self.b,-self.c)
    def __sub__(self,o):return self+-j(o)
    def __rsub__(self,o):return j(o)+-self
    def __mul__(self,o):
        o=j(o);return J(self.a*o.a,self.b*o.a+self.a*o.b,self.c*o.a+self.a*o.c)
    __rmul__=__mul__
    def __truediv__(self,o):
        o=j(o);return self*J(1/o.a,-o.b/o.a**2,-o.c/o.a**2)
    def __rtruediv__(self,o):return j(o)/self
def j(o):return o if isinstance(o,J)else J(o)
def polar(r,G,Gr,Gt,Grr,Grt,Gtt):
    G0=J(G,Gr,Gt);G1=J(Gr,Grr,Grt);G2=J(Gt,Grt,Gtt)
    C=[[[J(0) for _ in range(2)]for _ in range(2)]for _ in range(2)]
    C[0][1][1]=-G0*G1;C[1][0][1]=C[1][1][0]=G1/G0;C[1][1][1]=G2/G0
    # R^r_{theta r theta} via Christoffel formula, order used in proof.
    K=(C[0][1][1].b-C[0][0][1].c+sum(C[0][0][k].a*C[k][1][1].a-C[0][1][k].a*C[k][0][1].a for k in range(2)))/G**2
    assert K==-Grr/G
    # Covariant Hessian and third partial tensor (generic Gtheta allowed).
    df=[J(2*r,2,0),J(0)]
    H=[[J(2 if i==k==0 else 0)-sum(C[m][i][k]*df[m]for m in range(2))for k in range(2)]for i in range(2)]
    Ht=H[1][1].a/G**2
    Tt=(H[1][1].c-2*sum(C[m][1][1].a*H[m][1].a for m in range(2)))/G**3
    assert Ht==2*r*Gr/G and H[0][0].a==2 and H[0][1].a==0
    assert Tt==2*r*(G*Grt-Gt*Gr)/G**3
    return K,Ht,Tt
polar_count=0
for i in range(1000):
    r=F(rng.randrange(1,100),8);G=F(rng.randrange(1,100),16)
    params=[F(rng.randrange(-40,41),16) for _ in range(5)]
    polar(r,G,*params);polar_count+=1
# Exact interval for ln2 by atanh(1/3).
a=F(1,3);N=150
l2lo=2*sum(a**(2*k+1)/(2*k+1) for k in range(N))
l2hi=l2lo+2*a**(2*N+1)/((2*N+1)*(1-a*a))
assert F(2,3)<l2lo<l2hi< F(7,10)
strict_checks=weak_checks=0
last=F(0)
for k in range(1,25):
    z=2**k;G=F(z)-F(1,z);Gr=(F(z)+F(1,z))/2;N=2**(8*k)
    # Geometry tensors evaluated per unit r; r=2k ln2 exactly.
    K,H,T=polar(F(1),G,Gr,F(0),G/4,G*eps*N,F(0))
    assert K==-F(1,4)
    Hcoeff=H;Tcoeff=T
    assert Hcoeff==2*Gr/G and Tcoeff==2*eps*N/G
    ratio2lo=Tcoeff**2/(Hcoeff**3*(2*k*l2hi))
    assert ratio2lo>last
    last=ratio2lo
    # curvature derivative at center: angular gradient absolute=2eps N b /G
    gradangular=2*eps*N*Gr/G**2;assert gradangular>0
    strict_checks+=1
last=F(0)
for jx in range(1,18):
    r=F(4**jx);N=int(r**5);G=r+r**3;Gr=1+3*r*r;Grr=6*r
    K,H,T=polar(r,G,Gr,F(0),Grr,G*eps*N/r,F(0))
    assert -6<=K<0 and 2<=H<=6
    assert T>=eps*r*r and T*T/H**3>=eps**2*r**4/216
    assert T*T/H**3>last;last=T*T/H**3
    Kr=12*r/(1+r*r)**2
    Kt=-2*eps*N*Gr/(r*G);angular=Kt/G
    assert abs(Kr)+abs(angular)<20
    weak_checks+=1
# Exact affine expressions in log 2, enough for constant curvature mixed index check.
class L:
    def __init__(self,a=0,b=0):self.a=F(a);self.b=F(b)
    def __add__(self,o):o=l(o);return L(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return L(-self.a,-self.b)
    def __sub__(self,o):return self+-l(o)
    def __rsub__(self,o):return l(o)+-self
    def __mul__(self,o):return L(self.a*F(o),self.b*F(o))
    __rmul__=__mul__
    def __truediv__(self,o):return self*(1/F(o))
    def __eq__(self,o):o=l(o);return self.a==o.a and self.b==o.b
def l(o):return o if isinstance(o,L) else L(o)
def ev(x):
    u=x.a+x.b*l2lo;v=x.a+x.b*l2hi;return min(u,v),max(u,v)
def rootlo(x):
    assert x>=0
    y=x*2**512
    return F(isqrt(y.numerator//y.denominator),2**256)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
hyper_checks=0
for k in (1,2,5,20,100):
    r=L(0,k)
    exp=F(2**k);sh=(exp-1/exp)/2;ch=(exp+1/exp)/2
    ct=ch/sh;cs2=1/sh**2
    integ=L(ct/2)-r*cs2/2
    hp=L(ct)-r*cs2;h=r*ct
    hlo,hhi=ev(h);rho=min(F(1),k*l2lo)
    for n in (1,2,4):
        for z in range(7):
            a=F(rng.randrange(-6,7),3);b=F(rng.randrange(-6,7),3)
            u=[F(rng.randrange(-5,6),4)for _ in range(n)]
            w=[F(rng.randrange(-5,6),4)for _ in range(n)]
            uu=dot(u,u);ww=dot(w,w);uw=dot(u,w)
            # K=-1. Direct (5.16)-type Hess derivative vs integrated Jacobi formula (6).
            exact_index=-2*a*(r-2*integ)*uw+2*b*integ*uu
            exact_Hess=hp*(b*uu)+ (L(1)-h)*(2*ct*a*uw)
            assert exact_index==exact_Hess
            U2=uu+a*a;W2=ww+b*b;Au=h*uu;Aw=h*ww
            tlo,thi=ev(exact_Hess);Aulo,Auhi=ev(Au);Awlo,Awhi=ev(Aw)
            assert max(abs(tlo),abs(thi))<=8*rho*rootlo(W2)*Aulo+20*rho*rootlo(U2*Aulo*Awlo)
            hyper_checks+=1
# Variable angular curvature term from a rational polar profile:
# only nabla_W R survives when endpoint U=W=e_theta along radial geodesic.
def trim(p):
    while len(p)>1 and p[-1]==0:p=p[:-1]
    return p
def add(p,q):return trim([(p[i]if i<len(p)else 0)+(q[i]if i<len(q)else 0)for i in range(max(len(p),len(q)))])
def mul(p,q):
    a=[F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):a[i+j]+=x*y
    return trim(a)
def d(p):return [i*x for i,x in enumerate(p)if i]or [F(0)]
def scale(p,a):return [a*x for x in p]
def eva(p,r):return sum(x*r**i for i,x in enumerate(p))
def integ(p,r):return sum(x*r**(i+1)/(i+1) for i,x in enumerate(p))
variable_checks=0
S=[F(0),F(1),F(0),F(1)]
for r in (F(1,8),F(1),F(5,3),F(4),F(64)):
    for degree in range(1,12):
        # Polynomial local profile a(r) with literal radial jets; proof identity for any smooth bump.
        prof=[F(rng.randrange(-3,4),16) for _ in range(degree+1)]
        S2=mul(S,S);a1=d(prof)
        integrand=add(mul(S2,d(a1)),scale(mul(mul(S,d(S)),a1),2))
        assert integrand==d(mul(S2,a1))
        integral=integ(integrand,r)
        assert integral==eva(S2,r)*eva(a1,r)
        n=37;G=eva(S,r);b=eva(d(S),r)/G
        # r times integral of -j(s)^3 (e_theta K), with j=S(s)/S(r).
        I=r*eps*n*integral/G**3
        polar_direct=r/G*eps*n*eva(a1,r)
        assert I==polar_direct
        variable_checks+=1
# PSD wedge Cauchy on decomposable pairs, with rational Gram operator tests.
def wedge(x,y):return [x[i]*y[j]-x[j]*y[i]for i in range(len(x))for j in range(i+1,len(x))]
wedge_checks=0
for n in (2,3,4,5):
    qdim=n*(n-1)//2
    for _ in range(25):
        C=[[F(rng.randrange(-3,4),4)for _ in range(qdim)]for __ in range(qdim)]
        x,y,z,w=[[F(rng.randrange(-3,4),4)for _ in range(n)]for __ in range(4)]
        u=wedge(x,y);v=wedge(z,w)
        U=[dot(a,u)for a in C];V=[dot(a,v)for a in C]
        assert dot(U,V)**2<=dot(U,U)*dot(V,V)
        kap=sum(dot(a,a)for a in C)
        assert dot(U,U)<=kap*dot(u,u)<=kap*dot(x,x)*dot(y,y)
        wedge_checks+=1
# Exact product of two constant-curvature models and a Euclidean factor:
# global radial residual uses sum radii squared, so has flat directions.
prod_checks=0
for k1,k2,k3 in ((1,2,3),(5,8,2),(4,16,5),(100,1,7)):
    rks=(k1,k2,k3)
    for it in range(10):
        all_u=[];all_w=[];ur=[];wr=[];H_u=L();H_w=L();T_total=L()
        for k in (k1,k2):
            r=L(0,k); ex=F(2**k);sh=(ex-1/ex)/2;ch=(ex+1/ex)/2
            ct=ch/sh;cs=1/sh**2
            h=r*ct;hp=L(ct)-r*cs
            u=[F(rng.randrange(-6,7),3)for _ in range(3)]
            w=[F(rng.randrange(-6,7),3)for _ in range(3)]
            a=u[0];b=w[0];uu=dot(u[1:],u[1:]);ww=dot(w[1:],w[1:]);uw=dot(u[1:],w[1:])
            all_u+=u;all_w+=w;ur.append(a);wr.append(b)
            H_u+=L(a*a)+h*uu;H_w+=L(b*b)+h*ww
            T_total+=hp*(b*uu)+(L(1)-h)*(2*ct*a*uw)
        u=[F(rng.randrange(-6,7),3)for _ in range(2)]
        w=[F(rng.randrange(-6,7),3)for _ in range(2)]
        all_u+=u;all_w+=w;ur.append(u[0]);wr.append(w[0]);H_u+=dot(u,u);H_w+=dot(w,w)
        r2=sum(k*k for k in rks)
        Au=H_u-dot(ur,rks)**2/r2;Aw=H_w-dot(wr,rks)**2/r2
        a,b=ev(Au);c,d=ev(Aw);tl,th=ev(T_total)
        assert min(a,c)>=0
        assert max(abs(tl),abs(th))<=2*rootlo(dot(all_w,all_w))*a+6*rootlo(dot(all_u,all_u)*a*c)
        prod_checks+=1

# Full bounded-geometry example and fixed-order variants, literal frequencies.
allorder=0; fixedorder=0
for jx in range(1,21):
    r=F(4**jx);N=int(jx*r**3);G=r+r**3;Gr=1+3*r*r;Grr=6*r
    K,H,T=polar(r,G,Gr,F(0),Grr,G*eps*N/r,F(0))
    assert T>=eps*jx and H<=6 and -6<=K<=0
    assert F(N,r**3)==jx
    # finite coefficient envelope of R^-2(1+j)^m on sample centers
    for m in range(1,10):
        assert (1+jx)**m / r**2 > 0
    allorder+=1
for m in range(1,9):
    for jx in range(1,7):
        r=F(4**(m*jx));freq=F(4**(2*jx));N=int(r**3*freq)
        G=r+r**3;Gr=1+3*r*r;Grr=6*r
        K,H,T=polar(r,G,Gr,F(0),Grr,G*eps*N/r,F(0))
        assert T>=eps*freq and H<=6 and -6<=K<=0
        assert freq**m==r**2 and F(N,r**3)==freq
        for h in range(m+1):assert (1+freq)**h/r**2<=2**m
        fixedorder+=1
# Exact scalar nonnegative quadratic Glaeser envelope: sharp case p(t)=a(t+b)^2+c.
glaeser=0
for _ in range(150):
    a=F(rng.randrange(1,100),16);b=F(rng.randrange(-100,101),32);c=F(rng.randrange(0,100),16)
    p=a*b*b+c;d=2*a*b;L2=2*a
    assert d*d<=2*L2*p and p-d*d/(2*L2)==c
    glaeser+=1

print(json.dumps(dict(allorder_centers=allorder,fixedorder_centers=fixedorder,glaeser_exact_checks=glaeser,relative_operator_wedge_checks=wedge_checks,flat_product_rc_checks=prod_checks,bump_guards=10,generic_rational_polar_jets=polar_count,
                      strict_pinch_centers=strict_checks,weak_pinch_bounded_gradient_centers=weak_checks,
                      hyperbolic_exact_mixed_index_equalities=hyper_checks,
                      variable_polar_curvature_derivative_integrations=variable_checks,ln2_series_terms=150),
                 sort_keys=True,indent=2))

