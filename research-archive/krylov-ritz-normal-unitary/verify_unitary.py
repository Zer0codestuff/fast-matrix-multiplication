"""Exact Q(i) identities for arbitrary unit-circle nodes. No numerical timing or probability simulation."""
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

rng=random.Random(8270319)
counts={k:0 for k in ['fixtures','clustered_fixtures','orthogonality','cd_cells','affine_coefficient_cells','coprime_pairs','rank_one_complex_update_cells','omitted_nodes','rational_roots','projector_norm_identities','sensitivity_abs2_cells']}

def check_root(z,w,k,p,ps,norms,lam):
    assert ev(p,lam)==0
    q=quotient_linear(p,lam);dp=ev(q,lam)
    if not dp:return
    counts['rational_roots']+=1
    qn=overlap(z,w,q,q);hn=norms[k];gap=1-lam.abs2();assert gap>0
    assert hn==gap*qn
    s=ev(rev(p),lam);kd=kernel(ps,norms,k,lam,lam)
    assert hn*gap*kd==s.abs2()
    proj2=qn*kd/dp.abs2()
    common2=s.abs2()/(hn.abs2()*dp.abs2())
    assert proj2==common2*qn.abs2()
    assert proj2==s.abs2()/(gap*gap*dp.abs2())
    counts['projector_norm_identities']+=1
    for j,v in enumerate(z):
        deriv=ev(p,v)*kernel(ps,norms,k,lam,v)/dp
        assert deriv.abs2()/(v-lam).abs2()==common2*ev(q,v).abs2()**2
        counts['sensitivity_abs2_cells']+=1

for m in (3,4,5,6,7,8):
    for fixture in range(3):
        if fixture==1:
            base=F(rng.randrange(-3,4),7)
            ts=[base+F(i,2**(20+i%2)) for i in range(m)]
            # distinct even where alternating scale duplicates
            ts=[t+F(i,2**40) for i,t in enumerate(ts)]
            counts['clustered_fixtures']+=1
        else:ts=[F(i+1,m+fixture+3)-F(2,5) for i in range(m)]
        z=[unit(t) for t in ts]
        assert all(v.abs2()==1 for v in z) and all(a!=b for i,a in enumerate(z) for b in z[:i])
        w=[G(rng.randrange(1,10),0) for _ in z]
        ps=[poly(z,w,k)[0] for k in range(m)];norms=[overlap(z,w,p,p) for p in ps]
        counts['fixtures']+=1
        for k in range(1,m):
            p=ps[k];h=norms[k]
            for t in range(k):
                assert overlap(z,w,[G()]*t+[G(1)],p)==0
                counts['orthogonality']+=1
            for j in (0,m-1):
                v=z[j];x=G(F(1,3),F(-1,7))
                K=kernel(ps,norms,k,x,v)
                assert h*(1-x*v.conj())*K==ev(rev(p),x)*ev(rev(p),v).conj()-ev(p,x)*ev(p,v).conj()
                counts['cd_cells']+=1
                scale=G(rng.randrange(1,7));banks=[]
                for t in (G(1),G(2),G(4),G(2,F(1,3))):
                    wt=list(w);wt[j]=scale*t
                    pt,dt=poly(z,wt,k)
                    banks.append(([a*dt for a in pt],dt,pt,t))
                N1=[b-a for a,b in zip(banks[0][0],banks[1][0])]
                N0=[2*a-b for a,b in zip(banks[0][0],banks[1][0])]
                D1=banks[1][1]-banks[0][1];D0=banks[0][1]-D1
                for Nt,Dt,pt,t in banks:
                    assert Dt==D0+D1*t
                    for a,b,c in zip(N0,N1,Nt):
                        assert a+t*b==c;counts['affine_coefficient_cells']+=1
                assert len(gcd(N0,N1))==1;counts['coprime_pairs']+=1
                assert ev(N0,v)!=0 and ev(N1,v)==0;counts['omitted_nodes']+=1
                # Actual complex update from original positive w.
                t=G(F(3,2),F(1,5));shift=scale*t-w[j]
                wt=list(w);wt[j]=scale*t
                pn,_=poly(z,wt,k);kv=kernel(ps,norms,k,v,v)
                for x in (G(),G(1),v,G(F(1,2),F(-1,3))):
                    pred=ev(p,x)-shift*ev(p,v)*kernel(ps,norms,k,x,v)/(1+shift*kv)
                    assert ev(pn,x)==pred
                    counts['rank_one_complex_update_cells']+=1
            if k==1:check_root(z,w,k,p,ps,norms,-p[0])

for h in (2,3,4,5):
    for rep in range(3):
        z0=[unit(F(i+1,h+4)) for i in range(h)]
        w0=[G(rng.randrange(1,10)) for _ in z0]
        z=z0+[-v for v in z0];w=w0+w0
        ps=[poly(z,w,k)[0] for k in range(len(z))];norms=[overlap(z,w,p,p) for p in ps]
        counts['fixtures']+=1
        for k in range(1,len(z),2):
            check_root(z,w,k,ps[k],ps,norms,G())

print(json.dumps(counts,sort_keys=True))
