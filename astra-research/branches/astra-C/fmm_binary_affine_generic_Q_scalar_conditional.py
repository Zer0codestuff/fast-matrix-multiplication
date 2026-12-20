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
u00=(-9-2*sgn*D0*r0)*k0*2/3;v00=9-2*D0*r0
bs0=(B0+r0)*xi0-(xi0-1)*Z0
fac=[k0,xi0,Z0,x0,p0,B0,bs0,u00,v00,N0]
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
        for i,f in enumerate(fac):
            if i==6:continue  # D_s may vanish in Q-aligned version.
            while p and p.rem([f])==0:p=p.div([f])[0][0]
        return p

def Inv(i):
    d=list(ZERO);d[i]=1;return RF(1,tuple(d))
ik,ixi,iZ,ix,ip,iB=map(Inv,range(6))
k,r,N,x,z=map(RF,[k0,r0,N0,x0,z0])
a,D,cd=map(RF,[a0,D0,cd0]);xi,Z,p,B,q=map(RF,[xi0,Z0,p0,B0,q0])
G=(2 if not rot else -1)*k-1
K=(xi-1)*ixi;iK=xi*ik/(3*(-1)**(rot+1));L=(3 if not rot else 6)*k
dw=sgn*D*k*2/3
v0=9-2*D*r;u0=(-9-2*sgn*D*r)*k*2/3
rr=u0*v0*ip
is0,iu0,iv0,iN=map(Inv,range(6,10))
UV=rr*RF(dom.one/cd0)*iK*iK*iZ*iZ
J=3*a+1
N0known=K*UV-J*N*iZ
n0=p*N*iB/2;n1=u0*v0*iK*iZ*iB/2
Cs=(N0known+UV*(G+1-r-B+2*L-5*k)
    -N*(2*n0*(1-r*iK*iZ)+N*iK*iZ)
    -2*cd*K*UV*N0known*Z+cd*N0known*N0known*(Z-a*N)+RF(a0/(cd0*cd0))*N-2*a*N0known*N)
As=N*u0*v0*(B+r-K*Z)*iB*iK*iK*iZ*iZ
basic=[
 ('cube',2*(r*r+rr)+54+cd*N*N*Z),
 ('Bmargin',(G+xi*xi-5*k-B-xi*xi*r)*Z*Z-xi*xi*rr*(Z+a*N)),
]
if "--exception" in sys.argv:
 terms=basic+[('SumCoeff',B+r-K*Z),('SumConst',Cs)]
else:
 S=(G+B-5*k-Z)*RF(dom.one/cd0)*ip*iN
 nd=n0+n1*S
 C0=RF(dom.one/cd0)*ip
 A1=u0*iK*iZ; A2=v0*iK*iZ
 F1=N*cd*(1+p)*A1;F2=N*cd*(1+p)*A2
 T10=-2*dw*nd*(r-dw*v0*ip)-2*D*nd*dw*u0*ip-nd*u0
 T20=-2*D*nd*(r-D*u0*ip)-2*dw*nd*D*v0*ip-nd*v0
 E1x=A1*(-r+dw*v0*ip+L-B)+2*N*cd*dw*nd+F1*S
 E1y=-A2*dw*u0*ip
 E10=T10-N*dw-F1*C0
 E2x=-A1*D*v0*ip
 E2y=A2*(-r+D*u0*ip+L-B)+2*N*cd*D*nd+F2*S
 E20=T20-N*D-F2*C0
 E3x=4*D*nd*A1*ip
 E3y=4*dw*nd*A2*ip
 E30=2*nd*nd*(1+q*ip)+2*UV*ip+(1+ixi)*UV+J*N*iZ
 j1=E1x-E1y;k1=E10+E1y*S
 j2=E2x-E2y;k2=E20+E2y*S
 j3=E3x-E3y;k3=E30+E3y*S
 terms=basic+[('SumFromQ',Cs+As*S),('lin12',j1*k2-j2*k1),('lin13',j1*k3-j3*k1),('lin23',j2*k3-j3*k2),
              ('prod1',C0*j1*j1+S*j1*k1+k1*k1),('prod2',C0*j2*j2+S*j2*k2+k2*k2),
              ('prod3',C0*j3*j3+S*j3*k3+k3*k3)]
Ac=2*(r0*r0+27)+cd0*N0*N0*Z0
Wc=dom(4)/3*(9-2*D0*r0)*(-9-2*sgn*D0*r0)
Dc=((2 if rot==0 else -1)+sgn)*Ac+Wc
def sk(f):
    deg=f.degrees()[0]; out=R.zero
    ap=[Ac**j for j in range(deg+1)]; dp=[Dc**j for j in range(deg+1)]
    for (ik,ir,iN,ix,iz),c in f.terms():
        out+=ap[ik]*dp[deg-ik]*R.from_dict({(0,ir,iN,ix,iz):c})
    for g in [Ac,Dc,Wc,Z0,N0,9-2*D0*r0,-9-2*sgn*D0*r0]:
        while out and out.rem([g])==0:out=out.div([g])[0][0]
    return out
R2,rrr,NNN=ring("r,N",dom,grevlex)
polys=[]
for name,eq in terms:
 ff=sk(eq.numer())
 print(name,'terms',len(ff),'degrees',ff.degrees(),flush=True)
 if ff:polys.append((name,R2.from_dict({mon[1:3]:coef for mon,coef in ff.terms()})))
if mod or '--exact' in sys.argv:
 from sympy.polys.agca.extensions import MonogenicFiniteExtension,ExtElem
 DC=dom.frac_field("tt"); tt=DC.gens[0]; n0s=s.Symbol('eta'); t0s=s.Symbol('tt')
 def qpoly(f):
  kk={}
  for (i,j),c in f.terms():kk[j]=kk.get(j,DC.zero)+DC.field(c)*tt**i
  return s.Poly.from_dict(kk,n0s,domain=DC)
 f1=qpoly(polys[0][1])
 g=None
 for name,poly in polys[1:4]:
  this=f1.rep.resultant(qpoly(poly).rep).numer
  if this==0:continue
  g=this if g is None else g.gcd(this)
  print("RESULTANT",name,this.degree(),g.degree(),flush=True)
  if g.degree()<=0:break
 assert g is not None
 if g.degree()<=0:
  print("UNIT exact" if not mod else "UNIT modular",flush=True);raise SystemExit
 GFs=s.Poly.from_dict(dict(g),t0s,domain=dom)
 def toR2(expr):
  return R2.from_dict({mon[1:3]:coef for mon,coef in expr.terms()})
 # Product of already-proved nonzero factors, after clearing denominators of k=A_c/D_c.
 forbidden=[Ac,Dc,Wc,Z0,N0, (Dc-(-1)**rot*3*Ac),
            ((((2 if rot==0 else -1)+sgn)-2*sgn)*Ac-Dc)*r0+6*D0*(1-sgn)*Ac,
            9-2*D0*r0,-9-2*sgn*D0*r0]
 ss=[toR2(f) for f in forbidden]
 print("R factors",[(f.degree(),power) for f,power in GFs.factor_list()[1]],flush=True)
 for f,power in GFs.factor_list()[1]:
  Ext=MonogenicFiniteExtension(f.monic())
  T=Ext.generator
  def evaluate_poly(p):
   vals={}
   for (i,j),c in p.terms():vals[j]=vals.get(j,Ext.zero)+ExtElem(f.rep.mul_ground(dom.zero).add_ground(c),Ext)*T**i
   return s.Poly.from_dict(vals,n0s,domain=Ext)
  hn=None
  for label,poly in polys:
   hp=evaluate_poly(poly)
   if hp.is_zero:continue
   hn=hp.monic() if hn is None else hn.gcd(hp)
   if hn.degree()==0:break
  if hn is None:print('EXCEPTION all equations zero',f.as_expr(),flush=True);continue
  before=hn.degree()
  for den in ss:
   hh=evaluate_poly(den)
   if hh.is_zero:hn=s.Poly(1,n0s,domain=Ext);break
   while hn.degree()>0:
    g2=hn.gcd(hh)
    if g2.degree()==0:break
    hn=hn.exquo(g2)
  print("CONDITIONAL",f.degree(),before,hn.degree(),flush=True)
  if hn.degree()>0:print("SURVIVES",f.as_expr(),hn.as_expr(),flush=True)
