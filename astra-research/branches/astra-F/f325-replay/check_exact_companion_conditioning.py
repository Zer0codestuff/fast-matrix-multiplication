from fractions import Fraction as Q
from decimal import Decimal as D, localcontext
from dataclasses import dataclass
from itertools import product
import json

@dataclass(frozen=True)
class Z:
    r:Q=Q()
    i:Q=Q()
    def __add__(a,b):
        if not isinstance(b,Z):b=Z(Q(b))
        return Z(a.r+b.r,a.i+b.i)
    __radd__=__add__
    def __neg__(a):return Z(-a.r,-a.i)
    def __sub__(a,b):return a+-b
    def __mul__(a,b):
        if not isinstance(b,Z):b=Z(Q(b))
        return Z(a.r*b.r-a.i*b.i,a.r*b.i+a.i*b.r)
    __rmul__=__mul__
    def sq(a):return a.r*a.r+a.i*a.i
    def inv(a):return Z(a.r/a.sq(),-a.i/a.sq())
    def __truediv__(a,b):return a*b.inv()
    def __pow__(a,r):
        b=Z(Q(1))
        for _ in range(r):b=b*a
        return b

def mul(a,b):
    C=[Z()]*(len(a)+len(b)-1)
    for i,j in product(range(len(a)),range(len(b))):C[i+j]+=a[i]*b[j]
    return C

def monic(roots):
    s=[Z(Q(1))]
    for m in roots:s=mul(s,[-m,Z(Q(1))])
    return s

def exact_fixture(roots,field,t):
    d=len(roots);P=monic(roots);assert P[-1]==Z(Q(1))
    RC=[]
    for i,a in enumerate(roots):
        v=monic(roots[:i]+roots[i+1:]);s=sum((v[j]*a**j for j in range(d)),Z())
        v=tuple(z/s for z in v)
        u=tuple(a**j for j in range(d))
        RC.append((a,u,v))
    for (a,u,_),(b,_,v) in product(RC,repeat=2):
        assert sum((x*y for x,y in zip(u,v)),Z())==Z(Q(a==b))
    for i,j in product(range(d),repeat=2):
        val=sum((u[i]*v[j]for _,u,v in RC),Z())
        grad=sum((a*u[i]*v[j]for a,u,v in RC),Z())
        assert val==Z(Q(i==j))
        assert grad==(-P[j]if i==d-1 else Z(Q(i+1==j)))
    eps2=sum(z.sq()for z in P[:-1])
    atom2=max((1+a.sq())*sum(x.sq()for x in u)*sum(x.sq()for x in v)for a,u,v in RC)
    e=2 if field=='real'else d
    assert (t**(2*e))/4<eps2 < (d*d)**4*t**(2*e)
    assert Q(1,(4*d)**(4*d))< atom2*t**(2*(d-1)) < (4*d)**(4*d)
    if field=='real':
        assert not P[-2].sq()
        vals=[a.r for a in roots]
        assert P[-3].r==-sum(a*a for a in vals)/2
    return dict(field=field,d=d,t=str(t),error_over_t_power_approx=float(eps2/t**(2*e))**.5,
                max_product_over_t_pow_approx=float(atom2*t**(2*(d-1)))**.5,
                exact_reconstruction_coefficients=2*d*d)

def decimal_circle(d,j):
    with localcontext() as ctx:
        ctx.prec=105
        pi=D('3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067982148086513')
        x=2*pi*D(j)/d
        s,co,ss,cc=x,D(1),x,D(1)
        for k in range(1,151):
            s*=-(x*x)/((2*k)*(2*k+1));co*=-(x*x)/((2*k-1)*(2*k))
            ss+=s;cc+=co
        return Q(cc),Q(ss)

def proposed_complex(d,t,tb):
    den=2**(d*tb+26)
    vals=[]
    for j in range(d):
        a,b=decimal_circle(d,j)
        vals.append(Z(Q(round(a*t*den),den),Q(round(b*t*den),den)))
    return vals

ans=[]
for d in range(2,10):
    for tb in (3,6):
        t=Q(1,2**tb)
        real=[Z(t*Q(2*j-d+1))for j in range(d)]
        ans.append(exact_fixture(real,'real',t))
        ans.append(exact_fixture(proposed_complex(d,t,tb),'Q(i)',t))
print(json.dumps(dict(status='PASS',cases=len(ans),coefficients=sum(x['exact_reconstruction_coefficients']for x in ans),
                      exact_cases=ans),indent=2))
