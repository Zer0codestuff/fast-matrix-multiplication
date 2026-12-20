"""Uniform real/algebraic crown rank 3l upper, exact verification of witness."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import sympy as sp
import json,time,sys
def symbolic():
    l,x,s=sp.symbols('l x s')
    t=1-l/3;u=-t;h=u-l+1;k=u+(l-1)*u**2/(l-4);s3=-u**2/(l-4)
    poly=x**3-h*x*x+k*x-s3;Q=sp.cancel(poly/(x-t));disc=sp.factor(sp.discriminant(Q,x));n=sp.cancel(-1+(h-x)+(l-1)*(x*x-h*x+k))
    r=sp.factor(sp.resultant(sp.fraction(sp.together(n))[0],sp.fraction(sp.together(Q))[0],x));a=sp.factor(n.subs(x,t))
    print('Q',sp.factor(Q),'discriminant',disc,'n(t)',a,'resultant',r,flush=True)
    return dict(resultant=str(r),polynomial=str(Q),discriminant=str(disc),anchor_n=str(a))
class Quadratic:
    def __init__(self,d,a=0,b=0):self.d=d;self.a=F(a);self.b=F(b)
    def __add__(self,x):
        if not isinstance(x,Quadratic):return Quadratic(self.d,self.a+x,self.b)
        assert x.d==self.d
        return Quadratic(self.d,self.a+x.a,self.b+x.b)
    __radd__=__add__
    def __neg__(self):return Quadratic(self.d,-self.a,-self.b)
    def __sub__(self,x):return self+-x
    def __rsub__(self,x):return -self+x
    def __mul__(self,x):
        if not isinstance(x,Quadratic):return Quadratic(self.d,self.a*x,self.b*x)
        assert x.d==self.d
        return Quadratic(self.d,self.a*x.a+self.d*self.b*x.b,self.a*x.b+self.b*x.a)
    __rmul__=__mul__
    def __truediv__(self,x):
        if not isinstance(x,Quadratic):return Quadratic(self.d,self.a/x,self.b/x)
        z=x.a*x.a-self.d*x.b*x.b
        assert z
        return self*Quadratic(self.d,x.a/z,-x.b/z)
    def __rtruediv__(self,x):return Quadratic(self.d,x)/self
    def __pow__(self,p):
        if p==0:return Quadratic(self.d,1)
        return self*(self**(p-1))
    def __eq__(self,x):
        if isinstance(x,Quadratic):return self.d==x.d and (self.a,self.b)==(x.a,x.b)
        return (self.a,self.b)==(x,0)
    def encode(self):return (str(self.a),str(self.b))
def emit(l):
    lam=l-1;t=1-F(l,3);u=-t;h=u-l+1;s3=-u*u/(l-4)
    D=(h-t)**2-4*s3/t;assert D==F(l*(l*l+2*l-27),9*(l-4)) and D>0
    import math
    a,b=D.numerator,D.denominator;U=math.isqrt(a);V=math.isqrt(b)
    if U**2==a and V**2==b:
        R=F(U,V);D0=Quadratic(D,0)
        A=[Quadratic(D,x)for x in (t,(h-t+R)/2,(h-t-R)/2)]
    else:
        R=Quadratic(D,0,1);A=[Quadratic(D,t),(R+h-t)/2,(-R+h-t)/2]
    S=[]
    for i,x in enumerate(A):
        j,k=(q for p,q in enumerate(A)if p!=i);n=-1+j+k+lam*j*k
        assert n!=0
        S.append((n/((x-j)*(x-k)),x,(lam+j+k+lam*j*k)/n))
    assert all(sum(w*t**i for w,t,a in S)==(lam,-1,-1,lam)[i]for i in range(4))
    assert all(sum(w*t**i*a for w,t,a in S)==(lam,-1,lam)[i]for i in range(3))
    assert sum(w*a**3 for w,t,a in S)==lam
    T=[]
    for i in range(l):
        u=[F(int(i==j),1)-F(1,l)for j in range(l)]
        T.extend((w,[v+a/l for v in u]+[t*v+a/l for v in u])for w,t,a in S)
    Y={(i,i,i):l-1 for i in range(2*l)}
    for a,b in product(range(l),repeat=2):
        if a==b:continue
        d=l+b
        for g in ((a,a,d),(a,d,d)):
            for k in range(3):Y[g[k:]+g[:k]]=1
    for i,j,k in product(range(2*l),repeat=3):
        q=sum(w*x[i]*x[j]*x[k]for w,x in T);assert q==Y.get((i,j,k),0)
    return dict(l=l,sqrt_parameter=str(D),rank_upper=3*l,verified_equations=(2*l)**3,terms=[(w.encode(),[v.encode()for v in R])for w,R in T])
def main():
    H=symbolic();R=[]
    for l in map(int,sys.argv[1:] or [5,6,7,8,9,10]):R.append(emit(l));print('verified',l,R[-1]['sqrt_parameter'],R[-1]['verified_equations'],flush=True)
    Path('B-E35-CROWN-UNWEIGHTED-REAL-EXACT.json').write_text(json.dumps(dict(symbolic=H,cases=R),separators=(',',':'))+'\n')
if __name__=='__main__':main()
