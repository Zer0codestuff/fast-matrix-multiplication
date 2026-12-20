"""B=0 special chart of C811. Polynomial scouts, no unsupported global inference."""
import sympy as s
from sympy.polys.fields import field
import sys
rot=int(sys.argv[1]); sign=int(sys.argv[2]); sd=int(sys.argv[3])
Pmod=int(sys.argv[4]) if len(sys.argv)>4 else 0
E=s.I*s.sqrt(3); dom=s.QQ.algebraic_field(E) if not Pmod else s.GF(Pmod)
F,k,N,z=field("k N z",dom)
if Pmod:
 rt=next(i for i in range(Pmod) if (i*i+3)%Pmod==0)
 eps=F(rt)
else:eps=F(dom.from_sympy(E))
a=(eps-3)/6; D=sd*eps/2; cd=-eps/3
b=3/(2*k); dw=sign*D/b
G=(2 if not rot else -1)*k-1
xi=1-(3 if not rot else -3)*k
K=(xi-1)/xi; L=(3 if not rot else 6)*k
p=((2 if not rot else -1)+sign)*k-1; q=-2*sign*k; J0=p+q
S=-6*k/(k+G); r=S*D*(1-sign)
j=-108*k/(k+G); rr=j/2-r*r
Z=1+r-(a+1)*N
beta=S/(cd*K*Z)
M=cd*p
sumXY=N/(S*beta*b); Diff2=sumXY*sumXY-4*M
UV=-beta*beta*b*M
# Subtract the second mixed margin (divided by b) from the first.
coef=-S*J0*sumXY/(beta*M)+2*S*sumXY*D*(sign-1)/p
rhs=2*L+N*(1+p)*sumXY/p
# Keep denominator/split explicit. In fact J0 may vanish at isolated k.
print("coef",coef,flush=True)
nd=-rhs/coef
A=nd*S*J0/(beta*M)+N*(1+p)/p
C=nd*2*N*D*(1+sign)/(b*beta*p)-2*S*D*(1+sign)
normbase=2*nd*nd*(1+q/p)+2*UV/p
normreq=-(1+1/xi)*UV-(3*a+1)*N/Z
terms=[
 ('cube',cd*N*N*Z+j+54),
 ('Bmargin',(G+xi*xi-5*k-xi*xi*r)*Z*Z-xi*xi*rr*(Z+a*N)),
]
if sign==-1:
 terms.append(('Norm', normbase+4*nd*beta*D*sumXY/p-normreq))
 terms.append(('SumSq',A*A*Diff2))
else:
 # Difference X-Y is a parameter. Combine A*(Y-X)+C=0 with Norm difference.
 v0=4*nd*beta*D/p
 w0=normreq-normbase
 terms.extend([('NormAndSum',A*w0+C*v0),('NormSq',w0*w0-v0*v0*Diff2),('SumSq',C*C-A*A*Diff2)])
terms.append(('Sat',1-z*k*(G+k)*(G-k)*xi*Z*N*p*coef))
for name,p0 in terms:
 print(name,'terms',len(p0.numer.terms()),'degrees',p0.numer.degrees(),flush=True)
if not Pmod:
    # Resultant in N over Q(sqrt(-3))(k); common k-roots survive the gcd.
    C=dom.frac_field("kk"); kk=C.gens[0]
    NN=s.Symbol("N")
    def as_pol(f):
        K={}
        for (di,dj,dz),c in f.terms():
            assert dz==0
            K[dj]=K.get(dj,C.zero)+C.field(c)*kk**di
        return s.Poly.from_dict(K,NN,domain=C)
    def rr(f,g):
        ans=f.rep.resultant(g.rep)
        return ans.numer
    p0=as_pol(terms[0][1].numer)
    gg=None
    for name,f in terms[1:-1]:
        res=rr(p0,as_pol(f.numer))
        gg=res if gg is None else gg.gcd(res)
        print("RES",name,"degree",res.degree(),"GCD",gg.degree(),gg.as_expr(),flush=True)
        if gg.degree()<=0:break
    assert gg != 0
    kk_num=kk.numer
    for excluded in [kk_num,3*kk_num-1,kk_num-1,2*kk_num+1]:
        while gg.degree()>0 and gg.rem([excluded])==0:
            gg=gg.div([excluded])[0][0]
    assert gg.degree()==0,gg
    print("END",gg.as_expr(),flush=True)
    raise SystemExit
from sympy.polys.rings import PolyRing
from sympy.polys.groebnertools import groebner
from sympy.polys.orderings import grevlex
ring=PolyRing(s.symbols('k N z'),dom,grevlex)
polys=[ring.from_dict(dict(p0.numer)) for name,p0 in terms]
gb=groebner(polys,ring,method='f5b')
print('BASIS',len(gb),[len(p) for p in gb],flush=True)
for poly in gb[:3]:print(poly.as_expr(),flush=True)
