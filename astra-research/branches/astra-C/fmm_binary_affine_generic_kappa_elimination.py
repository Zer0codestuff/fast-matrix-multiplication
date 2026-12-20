"""Generate C811 polynomial numerators using fixed-factor denominators (no gcd arithmetic)."""
import sympy as s,sys
from sympy.polys.rings import ring
from sympy.polys.orderings import grevlex
from sympy.polys.groebnertools import groebner
rot,sgn,sd=map(int,sys.argv[1:4])
mod=int(sys.argv[4]) if len(sys.argv)>4 else 0
E=s.I*s.sqrt(3); dom=s.GF(mod) if mod else s.QQ.algebraic_field(E)
if mod:
 eps=dom(next(i for i in range(mod) if (i*i+3)%mod==0))
else:eps=dom.from_sympy(E)
R,k0,r0,N0,x0,z0=ring("k,r,N,x,z",dom,grevlex)
a0=(eps-3)/6;D0=sd*eps/2;cd0=-eps/3
xi0=1-(-1)**rot*3*k0;Z0=1+r0-(a0+1)*N0
p0=((2 if rot==0 else -1)+sgn)*k0-1;q0=-2*sgn*k0
B0=(p0+q0)*r0+6*D0*(1-sgn)*k0
fac=[k0,xi0,Z0,x0,p0,B0]
ZERO=(0,)*len(fac)
class RF:
    def __init__(self,num,den=ZERO):self.n=R(num);self.d=den
    def __add__(a,b):
        if not isinstance(b,RF):b=RF(b)
        den=tuple(max(x,y) for x,y in zip(a.d,b.d))
        def grow(x):
            p=x.n
            for i,j in enumerate(den):
                if j>x.d[i]:p=p*fac[i]**(j-x.d[i])
            return p
        return RF(grow(a)+grow(b),den)
    __radd__=__add__
    def __neg__(a):return RF(-a.n,a.d)
    def __sub__(a,b):return a+-b
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if not isinstance(b,RF):b=RF(b)
        return RF(a.n*b.n,tuple(x+y for x,y in zip(a.d,b.d)))
    __rmul__=__mul__
    def __pow__(a,b):
        assert b>=0
        return RF(a.n**b,tuple(x*b for x in a.d))
    def __truediv__(a,b):return a*RF(dom.one/dom(b))
    def numer(a):
        p=a.n
        for f in fac:
            while p and p.rem([f])==0:p=p.div([f])[0][0]
        return p

def Inv(i):
    d=list(ZERO);d[i]=1;return RF(1,tuple(d))
ik,ixi,iZ,ix,ip,iB=map(Inv,range(len(fac)))
k,r,N,x,z=map(RF,[k0,r0,N0,x0,z0])
a,D,cd=map(RF,[a0,D0,cd0]);xi,Z,p,B=map(RF,[xi0,Z0,p0,B0])
G=(2 if not rot else -1)*k-1
K=(xi-1)*ixi;iK=xi*ik/(3*(-1)**(rot+1));L=(3 if not rot else 6)*k
dw=sgn*D*k*2/3
v0=9-2*D*r;u0=(-9-2*sgn*D*r)*k*2/3
rr=u0*v0*ip
chi=x;psi=ix*ip*RF(1/cd0)
U=u0*chi*iK*iZ;V=v0*psi*iK*iZ
nd=(p*N+u0*v0*(chi+psi)*iK*iZ)*iB/2
ell=-V-2*D*nd;mu=-U-2*dw*nd
norm=2*nd*nd+2*ell*mu*ip
T1=mu*r-mu*dw*v0*ip+ell*dw*u0*ip-nd*u0
T2=ell*r+mu*D*v0*ip-nd*v0-ell*D*u0*ip
terms=[
 ('cube',2*(r*r+rr)+54+cd*N*N*Z),
 ('Bmargin',(G+xi*xi-5*k-B-xi*xi*r)*Z*Z-xi*xi*rr*(Z+a*N)),
 ('Norm', norm+(1+ixi)*U*V+(3*a+1)*N*iZ),
 ('Mixed1',T1+U*(L-B)-N*(dw+cd*(mu-p*U)*chi)),
 ('Mixed2',T2+V*(L-B)-N*(D+cd*(ell-p*V)*psi)),
]
N0_raw=N0
N0=norm+2*U*V
E2=(N0+U*V*(G+1-r-B+2*L-5*k)
    -N*(2*nd+(N-2*nd*r)*iK*iZ-U*V*(ix+cd*p*x))
    -2*cd*K*U*V*N0*Z+cd*N0*N0*(Z-a*N)+RF(a0/(cd0*cd0))*N-2*a*N0*N)
terms.append(('Both',E2))
terms.append(('Sat',1-z*k*xi*Z*N*x*p*B*u0*v0))
# Cube is linear in k.  Since u0*v0 !=0, its denominator for solving k cannot vanish.
Ac=2*(r0*r0+27)+cd0*N0_raw*N0_raw*Z0
Wc=dom(4)/3*(9-2*D0*r0)*(-9-2*sgn*D0*r0)
Dc=((2 if rot==0 else -1)+sgn)*Ac+Wc
def sk(f):
    deg=f.degrees()[0]; out=R.zero
    ap=[Ac**j for j in range(deg+1)]; dp=[Dc**j for j in range(deg+1)]
    for (ik,ir,iN,ix,iz),c in f.terms():
        out+=ap[ik]*dp[deg-ik]*R.from_dict({(0,ir,iN,ix,iz):c})
    for g in [Ac,Dc,Wc,Z0,N0_raw,x0]:
        while out and out.rem([g])==0:out=out.div([g])[0][0]
    return out
R4,rrr,NNN,xxx,zzz=ring("r,N,x,z",dom,grevlex)
polys=[]
for name,eq in terms:
 if name=='Both' and len(sys.argv)>5:continue
 ff=sk(eq.numer())
 print(name,'terms',len(ff),'degrees',ff.degrees(),flush=True)
 if ff:polys.append(R4.from_dict({mon[1:]:coef for mon,coef in ff.terms()}))
if mod:
 gb=groebner(polys,R4,method='f5b')
 print('BASIS',len(gb),[len(p) for p in gb],flush=True)
 for poly in gb[:3]:print(poly.as_expr(),flush=True)
