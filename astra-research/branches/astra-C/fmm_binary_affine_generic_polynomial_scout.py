"""Generate exact C811 polynomials; optional modular-only exploration."""
import sympy as s
from sympy.polys.fields import field
from sympy.polys.orderings import grevlex
from sympy.polys.polytools import parallel_poly_from_expr
import sys
rot=int(sys.argv[1]); sign=int(sys.argv[2]); sd=int(sys.argv[3])
Pmod=int(sys.argv[4]) if len(sys.argv)>4 else 0
E=s.I*s.sqrt(3); dom=s.QQ.algebraic_field(E) if not Pmod else s.GF(Pmod)
F,k,r,N,x,z=field("k r N x z",dom)
if Pmod:
 rt=next(i for i in range(Pmod) if (i*i+3)%Pmod==0)
 eps=F(rt)
else:eps=F(dom.from_sympy(E))
a=(eps-3)/6; D=sd*eps/2; cd=-eps/3
b=3/(2*k); dw=sign*D/b
G=(2 if not rot else -1)*k-1
xi=1-(3 if not rot else -3)*k
K=(xi-1)/xi; L=(3 if not rot else 6)*k
p=((2 if not rot else -1)+sign)*k-1; q=-2*sign*k
u0=(-9-2*sign*D*r)/b;v0=9-2*D*r
rr=u0*v0/p; B=(p+q)*r+9*D*(1-sign)/b
Z=1+r-(a+1)*N
chi=x;psi=1/(cd*p*x)
U=u0*chi/(K*Z);V=v0*psi/(K*Z)
nd=(p*N+u0*v0*(chi+psi)/(K*Z))/(2*B)
ell=-V-2*D*nd;mu=-U-2*dw*nd
norm=2*nd*nd+2*ell*mu/p
T1=mu*r-mu*dw*v0/p+ell*dw*u0/p-nd*u0
T2=ell*r+mu*D*v0/p-nd*v0-ell*D*u0/p
terms=[
 ('cube',2*(r*r+rr)+54+cd*N*N*Z),
 ('Bmargin',(G+xi*xi-5*k-B-xi*xi*r)*Z*Z-xi*xi*rr*(Z+a*N)),
 ('Norm', norm+(1+1/xi)*U*V+(3*a+1)*N/Z),
 ('Mixed1',T1+U*(L-B)-N*(dw+cd*(mu-p*U)*chi)),
 ('Mixed2',T2+V*(L-B)-N*(D+cd*(ell-p*V)*psi)),
]
# Extra marginal (L2,W2), derived from full ordered sparse product. See C811.
N0=norm+2*U*V
E2=(N0+U*V*(G+1-r-B+2*L-5*k)
    -N*(2*nd+(N-2*nd*r)/(K*Z)-U*V*(1/chi+1/psi))
    -2*cd*K*U*V*N0*Z+cd*N0*N0*(Z-a*N)+a*N/(cd*cd)-2*a*N0*N)
terms.append(('Both',E2))
terms.append(('Sat',1-z*k*xi*Z*N*x*p*B*u0*v0))
for name,p0 in terms:
 print(name,'terms',len(p0.numer.terms()),'degrees',p0.numer.degrees(),flush=True)
 if name in ['Norm','Mixed1','Mixed2']:
  rr=s.Poly(p0.numer.as_expr(),s.Symbol('x'))
  print('  coeff terms',[(j,len(s.Poly(c,s.Symbol('k'),s.Symbol('r'),s.Symbol('N')).terms())) for j,c in rr.terms()],flush=True)
if not Pmod:raise SystemExit
VARS=s.symbols('k r N x z')
# Premodular output only; no characteristic-zero conclusions.
from sympy.polys.rings import PolyRing
from sympy.polys.groebnertools import groebner
ring=PolyRing(VARS,dom,grevlex)
polys=[ring.from_dict(dict(p0.numer)) for name,p0 in terms]
gb=groebner(polys,ring,method='f5b')
print('BASIS',len(gb),[len(p) for p in gb],flush=True)
for poly in gb[:3]:print(poly.as_expr(),flush=True)
