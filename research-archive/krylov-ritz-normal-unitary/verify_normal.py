"""Exact Q(i) radial feedback and iid-pair simulation identities. No numerical timing or probability simulation."""
from fractions import Fraction as F
import json, random

class G:
    __slots__=('a','b')
    def __init__(self,a=0,b=0):
        if isinstance(a,G): self.a,self.b=a.a,a.b
        else: self.a,self.b=F(a),F(b)
    def __add__(self,v):
        v=G(v);return G(self.a+v.a,self.b+v.b)
    __radd__=__add__
    def __neg__(self):return G(-self.a,-self.b)
    def __sub__(self,v):return self+-G(v)
    def __rsub__(self,v):return G(v)+-self
    def __mul__(self,v):
        v=G(v);return G(self.a*v.a-self.b*v.b,self.a*v.b+self.b*v.a)
    __rmul__=__mul__
    def abs2(self):return self.a*self.a+self.b*self.b
    def inv(self):
        a=self.abs2();assert a
        return G(self.a/a,-self.b/a)
    def __truediv__(self,v):return self*G(v).inv()
    def __rtruediv__(self,v):return G(v)*self.inv()
    def __pow__(self,k):
        if k<0:return self.inv()**(-k)
        z=G(1);b=self
        while k:
            if k%2:z=z*b
            k//=2
            if k:b=b*b
        return z
    def conj(self):return G(self.a,-self.b)
    def __bool__(self):return bool(self.a or self.b)
    def __eq__(self,v):
        v=G(v);return self.a==v.a and self.b==v.b

def solve_det(A,b):
    a=[list(x)+[y] for x,y in zip(A,b)];n=len(a);d=G(1)
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i])
        if i!=j:a[i],a[j]=a[j],a[i];d=-d
        d=d*a[i][i];v=a[i][i].inv();a[i]=[x*v for x in a[i]]
        for j in range(n):
            if j!=i and a[j][i]:
                v=a[j][i];a[j]=[x-v*y for x,y in zip(a[j],a[i])]
    return [x[-1] for x in a],d

def unit(t):return G((1-t*t)/(1+t*t),2*t/(1+t*t))
def moment(z,w,t):return sum((a*b**t for a,b in zip(w,z)),G())
def gram(z,w,k):return [[moment(z,w,j-i) for j in range(k)] for i in range(k)]
def poly(z,w,k):
    if not k:return [G(1)],G(1)
    p,d=solve_det(gram(z,w,k),[-moment(z,w,k-i) for i in range(k)])
    return p+[G(1)],d
def ev(p,z):
    r=G()
    for x in reversed(p):r=r*z+x
    return r
def overlap(z,w,p,q):return sum((a*ev(p,x).conj()*ev(q,x) for a,x in zip(w,z)),G())
def kernel(polys,norms,k,z,v):
    return sum((ev(polys[i],z)*ev(polys[i],v).conj()/norms[i] for i in range(k)),G())
def rev(p):return [v.conj() for v in reversed(p)]
def trim(a):
    a=list(a)
    while len(a)>1 and not a[-1]:a.pop()
    return a
def rem(a,b):
    a=trim(a);b=trim(b)
    assert any(b)
    while len(a)>=len(b) and any(a):
        i=len(a)-len(b);r=a[-1]/b[-1]
        for j,x in enumerate(b):a[i+j]=a[i+j]-r*x
        a=trim(a)
    return a
def gcd(a,b):
    a,b=trim(a),trim(b)
    while any(b):a,b=b,rem(a,b)
    return a
def quotient_linear(p,x):
    q=[G() for _ in range(len(p)-1)]
    for i in range(len(q)-1,-1,-1):q[i]=p[i+1]+(x*q[i+1] if i+1<len(q) else G())
    assert p[0]+x*q[0]==0
    return q


def mulp(p,q):
    out=[G() for _ in range(len(p)+len(q)-1)]
    for i,x in enumerate(p):
        for j,y in enumerate(q):out[i+j]=out[i+j]+x*y
    return out
def deriv(p):return [p[i]*i for i in range(1,len(p))]
def divide_diff(p,x):
    k=len(p)-1;q=[G() for _ in range(k)]
    for i in range(k-1,-1,-1):q[i]=p[i+1]+(x*q[i+1] if i+1<k else G())
    assert p[0]+x*q[0]==ev(p,x)
    return q
def dot(u,v):return sum((x.conj()*y for x,y in zip(u,v)),G())
def norm2(u):
    z=dot(u,u);assert z.b==0;return z.a
def matcomb(cols,c):
    return [sum((a*v for a,v in zip(c,row)),G()) for row in zip(*cols)]
def project(cols,v):
    GG=[[dot(a,b) for b in cols] for a in cols]
    sol,_=solve_det(GG,[dot(a,v) for a in cols])
    z=matcomb(cols,sol);err=[a-b for a,b in zip(v,z)]
    assert all(dot(a,err)==0 for a in cols)
    return z
def inv_vander(z,v):return solve_det([[x**i for i in range(len(z))] for x in z],v)[0]

rng=random.Random(981021)
C={k:0 for k in ['weighted_fixtures','exact_moments','normalized_radial_gram','gram_projection','pair_weight_identities','actual_krylov_columns','limit_rank_checks','finite_projection_checks','finite_to_limit_checks','zero_limit_checks']}
# Four exact rational unit directions. Use base4 for integral h_i=4^(i^2/2),
# and base2 separately for the unnormalized main-theorem moment identity.
units=[G(1),G(0,1),G(-1),G(0,-1)]
for base in (2,4):
    for k in (1,2,3):
        for rep in range(3):
            M=4;z=[a*base**j for j in range(k+1) for a in units];m=len(z)
            # Exact rational starting values; their squares emulate arbitrary
            # nonzero realizations of the two raw spectral Gaussian magnitudes.
            b1=[G(1 if rep==0 else rng.randrange(1,5)) for _ in z]
            b2=[G(1 if rep==0 else rng.randrange(1,5)) for _ in z]
            Y=[x.abs2()*y.abs2()/(x.abs2()+y.abs2()) for x,y in zip(b1,b2)]
            w=[G(F(1,(base**(j*j))*M)*Y[j*M+a]) for j in range(k+1) for a in range(M)]
            C['weighted_fixtures']+=1
            for i in range(k+1):
                for l in range(k+1):
                    val=sum((G(F(base)**(j*(i+l)-j*j))*sum((G(Y[j*M+a])*units[a]**(l-i) for a in range(M)),G())/M for j in range(k+1)),G())
                    # Non-unit nodes: conjugate powers have radial factor,
                    # so use the actual Hermitian monomial moment, not unit-circle shortcut.
                    realval=sum((ww*zz.conj()**i*zz**l for ww,zz in zip(w,z)),G())
                    assert val==realval;C['exact_moments']+=1
                    if base==4:
                        sc=G(2**(i*i+l*l));norm=realval/sc
                        test=sum((G(F(4)**(j*(i+l)-j*j))*sum((G(Y[j*M+a])*units[a]**(l-i) for a in range(M)),G())/(M*sc) for j in range(k+1)),G())
                        assert norm==test;C['normalized_radial_gram']+=1
            # IMPORTANT: construct the monic orthogonal polynomial of arbitrary
            # radial nodes with the actual Gram, not the unit-circle convenience poly().
            def rg(i,l):return sum((ww*zz.conj()**i*zz**l for ww,zz in zip(w,z)),G())
            coeff,_=solve_det([[rg(i,l) for l in range(k)] for i in range(k)],[-rg(i,k) for i in range(k)])
            p=coeff+[G(1)]
            assert all(overlap(z,w,[G()]*i+[G(1)],p)==0 for i in range(k))
            for zz in (G(),G(F(1,3),F(1,4)),G(1)):
                q=divide_diff(p,zz)
                rv=[(v-zz)*ev(q,v)+ev(p,zz) for v in z]
                assert all(rv[s]==ev(p,z[s]) for s in range(m))
                for i in range(k):
                    assert sum((w[s]*z[s].conj()**i*rv[s] for s in range(m)),G())==0
                    C['gram_projection']+=1
            if base!=4:continue
            # Literal pair-cluster construction. P'(center) modulus is rational
            # because each full angular ring contains symmetric fourth roots.
            P=[G(1)]
            for zz in z:P=mulp(P,[-zz,G(1)])
            Pprime=deriv(P)
            delta=[]
            for s,zz in enumerate(z):
                pp=ev(Pprime,zz);j=s//M
                # derivative is on an axis; |P'| is an exact rational.
                assert not(pp.a and pp.b)
                d=F(1,2**(j*j)*2)/(abs(pp.a)+abs(pp.b));delta.append(d)
                # Project (0,b2) away from (b1,b2); exact pair norm.
                center=[b1[s],b2[s]]
                der=[G(),b2[s]]
                proj=[v*(b2[s].abs2()/norm2(center)) for v in center]
                rr=[x-y for x,y in zip(der,proj)]
                assert dot(center,rr)==0
                assert norm2(rr)==Y[s]
                factor=G(d)*pp
                assert factor.abs2()*Y[s]==w[s].a
                C['pair_weight_identities']+=1
            F0=[[v*z[s]**l for s in range(m) for v in (b1[s],b2[s])] for l in range(m)]
            T0=[[v for s in range(m) for v in (G(),b2[s]*G(delta[s])*ev(Pprime,z[s])*z[s]**l)] for l in range(k)]
            # Direct residual pair projections; center lines are pairwise disjoint.
            Wperp=[]
            for l,col in enumerate(T0):
                rr=[]
                for s in range(m):
                    center=[b1[s],b2[s]];part=col[2*s:2*s+2]
                    c=dot(center,part)/norm2(center)
                    rr.extend([x-c*v for x,v in zip(part,center)])
                Wperp.append(rr)
            D0=[x for x in z for _ in (0,1)]
            for i in range(k):
                assert all(dot(a,Wperp[i])==0 for a in F0)
                for l in range(k):
                    assert dot(Wperp[i],Wperp[l])==rg(i,l)
                    assert dot(Wperp[i],[a*v for a,v in zip(D0,Wperp[l])])==rg(i,l+1)
                    C['limit_rank_checks']+=2
            # Exhibit a limiting residual q_z vector using actual basis
            # coefficients. Choose z=0 in rotationally symmetric fixtures,
            # otherwise a rational nonzero point. At the exact limit,
            # compressed (D-z)q residual norm is |p(z)| ||1||.
            zz=G() if rep==0 else G(F(1,3),F(1,4))
            q=divide_diff(p,zz)
            fvals=[]
            for s in range(m):
                beta=b2[s].abs2()/(b1[s].abs2()+b2[s].abs2())
                fvals.append(-G(beta)*G(delta[s])*ev(Pprime,z[s])*ev(q,z[s]))
            coeff0=inv_vander(z,fvals)
            u=coeff0+q
            q0=matcomb(F0+T0,u)
            assert q0==matcomb(Wperp,q)
            rhs0=[(a-zz)*v for a,v in zip(D0,q0)]
            q1=matcomb(Wperp,[G(1)]+[G() for _ in range(k-1)])
            r0=[-ev(p,zz)*v for v in q1]
            assert all(dot(a,[x-y for x,y in zip(rhs0,r0)])==0 for a in F0+T0)
            ratio0=norm2(r0)/norm2(q0)
            if rep==0:
                assert ratio0==0
                C['zero_limit_checks']+=1
            # Exact small finite tau! Actual span columns and residual are
            # computed with exact arithmetic, no numerical orthonormalization.
            tau=F(1,2**(35+2*k))
            Z=[v for s in range(m) for v in (z[s],z[s]+G(tau*delta[s]))]
            bb=[v for s in range(m) for v in (b1[s],b2[s])]
            Ft=[[a*v**l for a,v in zip(bb,Z)] for l in range(m)]
            Tt=[[a*ev(P,v)*v**l/tau for a,v in zip(bb,Z)] for l in range(k)]
            # Independent direct polynomial-coefficient check on every
            # derivative column: tau^{-1} z^l P(z).
            for l,T in enumerate(Tt):
                coef=[G() for _ in range(l)]+[x/tau for x in P]
                assert T==[a*ev(coef,v) for a,v in zip(bb,Z)]
                C['actual_krylov_columns']+=len(T)
            Q=matcomb(Ft+Tt,u)
            R=[(a-zz)*v for a,v in zip(Z,Q)]
            PR=project(Ft+Tt,R);ratio=norm2(PR)/norm2(Q)
            C['finite_projection_checks']+=1
            assert abs(ratio-ratio0)<F(1,2**20)
            C['finite_to_limit_checks']+=1

print(json.dumps(C,sort_keys=True))
