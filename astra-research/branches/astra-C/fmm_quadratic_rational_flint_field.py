"""Small exact field Q(t,s), s²=-3, using Flint-normalized rational polynomials."""
from flint import fmpq, fmpq_poly
from sympy import Rational
Z=fmpq_poly();O=fmpq_poly([1])
class K:
    __slots__=('a','b','d')
    def __init__(self,a=Z,b=Z,d=O):
        if not isinstance(a,fmpq_poly):a=fmpq_poly([a])
        if not isinstance(b,fmpq_poly):b=fmpq_poly([b])
        if not isinstance(d,fmpq_poly):d=fmpq_poly([d])
        if not (a or b): self.a=Z;self.b=Z;self.d=O;return
        assert d
        if d.degree()>0:
            g=d.gcd(a).gcd(b)
            if g.degree()>0:a//=g;b//=g;d//=g
        c=d.leading_coefficient()
        if c!=1:
            t=1/c;a*=t;b*=t;d*=t
        self.a=a;self.b=b;self.d=d
    def __bool__(self):return bool(self.a or self.b)
    def __eq__(self,x):
        if not isinstance(x,K):x=K(x)
        return self.a==x.a and self.b==x.b and self.d==x.d
    def __neg__(self):return K(-self.a,-self.b,self.d)
    def __add__(self,x):
        if not isinstance(x,K):x=K(x)
        if not self:return x
        if not x:return self
        if self.d==x.d:return K(self.a+x.a,self.b+x.b,self.d)
        return K(self.a*x.d+x.a*self.d,self.b*x.d+x.b*self.d,self.d*x.d)
    def __sub__(self,x): return self+-x
    def __radd__(self,x): return self+x
    def __rsub__(self,x): return -self+x
    def __mul__(self,x):
        if not isinstance(x,K):x=K(x)
        if not self or not x:return K()
        return K(self.a*x.a-3*self.b*x.b,self.a*x.b+self.b*x.a,self.d*x.d)
    def __rmul__(self,x):return self*x
    def inverse(self):
        return K(self.a*self.d,-self.b*self.d,self.a*self.a+3*self.b*self.b)
    def __truediv__(self,x):return self*(x.inverse() if isinstance(x,K) else K(fmpq(1,x)))
    def score(self):
        return (max(self.a.degree(),self.b.degree(),0)+self.d.degree(),sum(max(int(v.p).bit_length(),int(v.q).bit_length()) for p in (self.a,self.b,self.d) for v in p.coeffs()))
    def expr(self,t,s):
        return (show(self.a,t)+s*show(self.b,t))/show(self.d,t)
def show(p,t):return sum(Rational(int(v.p),int(v.q))*t**j for j,v in enumerate(p.coeffs()))
def polys(p):
    def coeffs(c):
        if hasattr(c,'to_list'):
            r=c.to_list()
            r=[fmpq(int(z.numerator),int(z.denominator)) for z in r]
            return ((r[-1] if r else 0),(r[-2] if len(r)>1 else 0))
        v=fmpq(int(c.numerator),int(c.denominator))
        return v,0
    d=p.to_dict()
    n=max([k[0]+1 for k in d],default=1)
    a=[fmpq(0)]*n;b=a.copy()
    for (i,),v in d.items():a[i],b[i]=coeffs(v)
    return fmpq_poly(a),fmpq_poly(b)
def convert(x):
    if hasattr(x,'numer'):
        a,b=polys(x.numer);c,d=polys(x.denom)
        return K(a*c+3*b*d,b*c-a*d,c*c+3*d*d)
    if hasattr(x,'to_list'):
        r=x.to_list();r=[fmpq(int(z.numerator),int(z.denominator)) for z in r]
        return K((r[-1] if r else 0),(r[-2] if len(r)>1 else 0))
    return K(fmpq(int(x.numerator),int(x.denominator)))
def rref(rows,nc,track=False):
    M={i:{j:c for j,c in r.items() if c} for i,r in rows.items()};remaining=set(M)
    C=[set(i for i,r in M.items() if j in r) for j in range(nc)]
    P=[];bad=[];delta=K(1)
    for j in range(nc):
        opts=C[j]&remaining
        if not opts:continue
        i=min(opts,key=lambda i:(len(M[i]),M[i][j].score(),i));R=M[i]
        p=R[j];bad.extend([p.a*p.a+3*p.b*p.b,p.d]);delta=delta*p;ip=p.inverse()
        for k in R:R[k]=R[k]*ip
        for k in opts-{i}:
            S=M[k];v=S.pop(j);C[j].discard(k)
            for s,x in R.items():
                if s==j:continue
                q=S.get(s,K())-v*x
                if q:S[s]=q;C[s].add(k)
                else:S.pop(s,None);C[s].discard(k)
        remaining.remove(i);P.append((i,j))
    # Do not revisit zero residual rows. For pivots in earlier columns,
    # use membership of pivot rows explicitly.
    done=set()
    for i,j in P[::-1]:
        R=M[i]
        for k in C[j]-{i}-done:
            S=M[k];v=S.pop(j)
            for s,x in R.items():
                if s==j:continue
                q=S.get(s,K())-v*x
                if q:S[s]=q
                else:S.pop(s,None)
        done.add(i)
    ret=([M[i] for i,j in P],[j for i,j in P],bad)
    return (*ret,[i for i,j in P],delta) if track else ret
