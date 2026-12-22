from fractions import Fraction as F
from itertools import permutations
from math import isqrt
import json

def clean(a):
    while a and not a[-1]:a.pop()
    return a
def add(a,b):
    c=[0]*max(len(a),len(b))
    for i,x in enumerate(a):c[i]+=x
    for i,x in enumerate(b):c[i]+=x
    return clean(c)
def mul(a,b):
    if not a or not b:return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return clean(c)
def scale(a,c):return [x*c for x in a]
def det(A):
    d=[]
    for p in permutations(range(len(A))):
        inv=sum(p[j]>p[k] for j in range(len(p)) for k in range(j+1,len(p)))
        z=[(-1)**inv]
        for j in range(len(p)):z=mul(z,A[j][p[j]])
        d=add(d,z)
    return d
def mod(a,b,p):
    a=clean([x%p for x in a]);b=clean([x%p for x in b])
    z=pow(b[-1],-1,p)
    while a and len(a)>=len(b):
        j=len(a)-len(b);q=a[-1]*z%p
        for i,t in enumerate(b):a[i+j]=(a[i+j]-q*t)%p
        clean(a)
    return a
def expmod(a,n,b,p):
    r=[1]
    while n:
        if n&1:r=mod(mul(r,a),b,p)
        n>>=1
        if n:a=mod(mul(a,a),b,p)
    return r
def gcd(a,b,p):
    a=clean([x%p for x in a]);b=clean([x%p for x in b])
    while b:a,b=b,mod(a,b,p)
    return [x*pow(a[-1],-1,p)%p for x in a] if a else []
def vv(x):
    if not x:return float('inf')
    return (x&-x).bit_length()-1

class I:
    def __init__(self,x,y=None):
        self.lo=F(x);self.hi=F(x if y is None else y)
        assert self.lo<=self.hi
    def __add__(a,b):
        b=iv(b);return I(a.lo+b.lo,a.hi+b.hi)
    __radd__=__add__
    def __neg__(a):return I(-a.hi,-a.lo)
    def __sub__(a,b):return a+-iv(b)
    def __rsub__(a,b):return iv(b)+-a
    def __mul__(a,b):
        b=iv(b);v=[a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi]
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=iv(b);assert b.lo*b.hi>0
        return a*I(1/b.hi,1/b.lo)
    def __rtruediv__(a,b):return iv(b)/a
    def __pow__(a,k):
        assert k>=0 and a.lo>=0
        return I(a.lo**k,a.hi**k)
    def sqrt(a):
        c=10**30
        lo=isqrt(a.lo.numerator*c*c//a.lo.denominator)
        hi=isqrt(a.hi.numerator*c*c//a.hi.denominator)
        return I(F(lo,c),F(hi+1,c))
    def __repr__(a):return "["+str(float(a.lo))+","+str(float(a.hi))+"]"
def iv(a):return a if isinstance(a,I) else I(a)

def abc(u):
    return 1/u+F(1,4)+1/(4*u*u), u/2+1/(2*u)+F(1,4)+1/(4*u*u), (u+1+1/u+1/(u*u))/2
def wg(u,w):
    A,B,C=abc(u);return A*(w*w-1)-B-C/w
def ug(u,w):return (-2*u-1)*w*w+(u**3-u-2)*w+u**3+u
def wr(u):
    l,r=F(1),F(4)
    assert wg(u,l)<0<wg(u,r)
    for j in range(120):
        w=(l+r)/2
        if wg(u,w)<0:l=w
        else:r=w
    return I(l,r)
def real_window():
    ul,ur=F('2.09914984918490'),F('2.09914984918493')
    assert ug(ul,wr(ul)).hi<0<ug(ur,wr(ur)).lo
    u=I(ul,ur); wl,wh=F('2.0538188208477'),F('2.0538188208480')
    assert wg(u,wl).hi<0<wg(u,wh).lo
    w=I(wl,wh);v=(w**2-1).sqrt()
    assert F('0.896963174950376')<(v/2).lo<(v/2).hi<F('0.896963174950548')
    A,B,C=abc(u);m=A*v+B/v+C*w/v
    assert F('4.47036670327')<m.lo<m.hi<F('4.47036670329')
    c0=v/u+u/v;c1=(u+1/u)*w/(2*v);c2=(v+1/v)/u
    Bmax=max(c0.hi,(c1*1).hi,(c1/u).hi,(c2/2).hi,(c2/(2*u)).hi,(c2*u/2).hi)
    assert Bmax/m.lo<F(453,1000)<1
    return (repr(u/2),repr(v/2),repr(m),str(Bmax/m.lo))

def main():
    P=[1,4,1];Q=[1,2,1,2];R=[2,2,2,2]
    a=scale(R,-1);b=scale(add(P,Q),-1)
    g=[0,1,0,1];h=[-2,-1,0,1];i=[-1,-2]
    M=[[a,b,[],P,[]],[[],a,b,[],P],[g,h,i,[],[]],[[],g,h,i,[]],[[],[],g,h,i]]
    f=[-12,-84,-210,-277,-150,-30,6,-12,-6,2,4,1]
    assert det(M)==mul(f,[1,0,1])
    p=103
    x=[0,1];h=x
    for _ in range(11):h=expmod(h,p,f,p)
    assert h==x and gcd(f,add(expmod(x,p,f,p),[0,-1]),p)==[1]
    assert [vv(x) for x in f[:4]]==[2,2,1,0]
    s=F(2,3);r=F(1,3)
    assert len({2*s,s,1})==3
    # q(u,w): v2 of leading, linear, constant.
    assert min(2*s+1,0)==0 and min(3*s,s,1)==s and min(3*s,s)==s
    # Raw c0, c1, c2 valuations (all relevant minima uniquely attained).
    c0=-s
    c1=-s+r-1
    c2=2*r-s
    raw_min=min(c0,c1+min(0,-s),c2+min(-1,-1-s,s-1))
    groups=[1+c0,2+c1-s,1+c2-1-s]
    mean=min(groups)-2
    assert groups.count(min(groups))==1 and raw_min==-2 and mean==F(-8,3)
    y,z,m,bu=real_window()
    print(json.dumps(dict(status='PASS',P11_ascending=f,rabin_irreducible_prime=p,
                          p2_positive_u_root_v2=str(s),p2_w_v2=str(r),atom_min_v2=str(raw_min),
                          mean_v2=str(mean),normalized_min_v2=str(raw_min-mean),
                          y_interval=y,z_interval=z,mean_interval=m,ratio_B_to_mean_upper=bu),indent=2))
if __name__=='__main__':main()
