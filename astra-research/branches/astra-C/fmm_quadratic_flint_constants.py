"""Small exact quadratic field Q(s), s²=-3, Flint rational arithmetic."""
from flint import fmpq
from sympy import Rational
class K:
    __slots__=('a','b')
    def __init__(self,a=0,b=0):self.a=fmpq(a);self.b=fmpq(b)
    def __bool__(self):return bool(self.a or self.b)
    def __eq__(self,x):
        if not isinstance(x,K):x=K(x)
        return self.a==x.a and self.b==x.b
    def __neg__(self):return K(-self.a,-self.b)
    def __add__(self,x):
        if not isinstance(x,K):x=K(x)
        return K(self.a+x.a,self.b+x.b)
    def __sub__(self,x): return self+-x
    def __radd__(self,x): return self+x
    def __rsub__(self,x): return -self+x
    def __mul__(self,x):
        if not isinstance(x,K):x=K(x)
        return K(self.a*x.a-3*self.b*x.b,self.a*x.b+self.b*x.a)
    def __rmul__(self,x):return self*x
    def inverse(self):
        d=self.a*self.a+3*self.b*self.b
        return K(self.a/d,-self.b/d)
    def __truediv__(self,x):return self*(x.inverse() if isinstance(x,K) else K(fmpq(1,x)))
    def score(self):return sum(int(q.p).bit_length()+int(q.q).bit_length() for q in (self.a,self.b))
    def expr(self,t,s):return Rational(int(self.a.p),int(self.a.q))+s*Rational(int(self.b.p),int(self.b.q))
def convert(q):
    r=q.to_list()
    v=[fmpq(int(z.numerator),int(z.denominator)) for z in r]
    return K((v[-1] if v else 0),(v[-2] if len(v)>1 else 0))
def rref(rows,nc):
    M={i:{j:c for j,c in r.items() if c} for i,r in rows.items()};remaining=set(M)
    C=[set(i for i,r in M.items() if j in r) for j in range(nc)]
    P=[]
    for j in range(nc):
        opts=C[j]&remaining
        if not opts:continue
        i=min(opts,key=lambda i:(len(M[i]),M[i][j].score(),i));R=M[i]
        p=R[j];ip=p.inverse()
        for k in R:R[k]=R[k]*ip
        for k in opts-{i}:
            S=M[k];v=S.pop(j);C[j].discard(k)
            for s,x in R.items():
                if s==j:continue
                q=S.get(s,K())-v*x
                if q:S[s]=q;C[s].add(k)
                else:S.pop(s,None);C[s].discard(k)
        remaining.remove(i);P.append((i,j))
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
    return [M[i] for i,j in P],[j for i,j in P]
