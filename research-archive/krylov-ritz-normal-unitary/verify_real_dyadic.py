"""Exact Q(i) real realization and dyadic perturbation identities. No numerical timing or probability simulation."""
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

def round_dyadic(x,T):
    x=F(x)*2**T
    q=x.numerator//x.denominator
    if x-q>F(1,2):q+=1
    # no tie matters; this deterministic fixture uses floor at ties.
    return F(q,2**T)
def gd(x,T):return G(round_dyadic(x.a,T),round_dyadic(x.b,T))
def conj_index(j,a,M=4):return j*M+(-a)%M
def realcheck(cols,z,k):
    m=len(z)//2
    # For column vectors y in real physical coordinates the two complex
    # coordinates on a conjugate pair are conjugate. Verify their real
    # block action and their real inner products, removing a common sqrt2
    # only for the purpose of rational coordinate checks.
    c=0
    for q in cols:
        for s in range(m):
            j,a=divmod(s,4);t=conj_index(j,a)
            for p in (0,1):
                i=2*s+p;h=2*t+p
                assert q[h]==q[i].conj() and z[h]==z[i].conj()
                if a not in (0,2):
                    x,y=q[i].a,q[i].b;u,v=z[i].a,z[i].b
                    assert z[i]*q[i]==G(u*x-v*y,v*x+u*y)
                    c+=1
                else:
                    assert q[i].b==0 and z[i].b==0;c+=1
        # Exact real block norm (complex-pair scale sqrt2 squared =2).
        for r in cols[:2]:
            rt=F()
            for s in range(m):
                j,a=divmod(s,4)
                if a==3:continue
                for pp in (0,1):
                    i=2*s+pp
                    f=2 if a==1 else 1
                    rt+=f*(q[i].a*r[i].a+q[i].b*r[i].b)
            assert dot(q,r)==rt;c+=1
    return c

rng=random.Random(10371)
C={k:0 for k in ['fixtures','real_block_cells','conjugate_fourier_cells','same_weight_cells','dyadic_cells','actual_frame_projection','dyadic_residual_comparison']}
units=[G(1),G(0,1),G(-1),G(0,-1)]
for k in (1,2,3):
    for rep in range(2):
        M=4;base=4;z=[a*base**j for j in range(k+1) for a in units];m=len(z)
        b1=[];b2=[]
        for j in range(k+1):
            for bank in (b1,b2):
                v=G(rng.randrange(1,5),rng.randrange(1,5))
                bank.extend([G(rng.randrange(1,5)),v,G(rng.randrange(1,5)),v.conj()])
        Y=[a.abs2()*b.abs2()/(a.abs2()+b.abs2()) for a,b in zip(b1,b2)]
        for j in range(k+1):
            for a in range(M):
                assert Y[j*M+a]==Y[conj_index(j,a)]
                C['same_weight_cells']+=1
            for t in range(-k,k+1):
                full=sum((G(Y[j*M+a])*units[a]**t for a in range(M)),G())/M
                pairs=(G(Y[j*M])+G(Y[j*M+2])*(-1)**t+
                       G(2*Y[j*M+1]*(units[1]**t).a))/M
                assert full==pairs and full.b==0
                C['conjugate_fourier_cells']+=1
        P=[G(1)]
        for zz in z:P=mulp(P,[-zz,G(1)])
        assert all(a.b==0 for a in P)
        pp=deriv(P);ds=[]
        for s,v in enumerate(z):
            p=ev(pp,v);assert not(p.a and p.b)
            ds.append(F(1,2**((s//M)**2)*2)/(abs(p.a)+abs(p.b)))
        tau=F(1,2**45);Z=[v for s in range(m) for v in (z[s],z[s]+G(tau*ds[s]))]
        bb=[v for s in range(m) for v in (b1[s],b2[s])]
        def columns(nodes):
            return [[b*z**l for b,z in zip(bb,nodes)] for l in range(m)]+[
                [b*ev(P,z)*z**l/tau for b,z in zip(bb,nodes)] for l in range(k)]
        W=columns(Z)
        C['real_block_cells']+=realcheck(W,Z,k)
        # Exact finite node grid approximation, with the OLD P and tau.
        Zr=[gd(x,220) for x in Z]
        for s in range(m):
            j,a=divmod(s,4);t=conj_index(j,a)
            for p in (0,1):
                x=Zr[2*s+p];assert x==Zr[2*t+p].conj()
                assert (x-Z[2*s+p]).abs2()<=F(1,2**439)
                C['dyadic_cells']+=1
        assert all(a!=b for s,a in enumerate(Zr) for b in Zr[:s])
        Wr=columns(Zr)
        C['real_block_cells']+=realcheck(Wr,Zr,k)
        # Compare actual projected quotient on an exact polynomial basis
        # combination with nontrivial derivative direction and center removal.
        q=[G(rng.randrange(-2,3)) for _ in range(k-1)]+[G(1)]
        vals=[]
        for s in range(m):
            beta=b2[s].abs2()/(b1[s].abs2()+b2[s].abs2())
            vals.append(-beta*G(ds[s])*ev(pp,z[s])*ev(q,z[s]))
        u=inv_vander(z,vals)+q
        zr=G(F(1,5),F(1,7))
        ratios=[]
        for cols,nodes in ((W,Z),(Wr,Zr)):
            x=matcomb(cols,u)
            residual=[(a-zr)*v for a,v in zip(nodes,x)]
            y=project(cols,residual)
            ratios.append(norm2(y)/norm2(x));C['actual_frame_projection']+=1
        assert abs(ratios[1]-ratios[0])<F(1,2**20)
        C['dyadic_residual_comparison']+=1
        C['fixtures']+=1
print(json.dumps(C,sort_keys=True))
