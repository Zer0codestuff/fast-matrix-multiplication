from fractions import Fraction as Q
from itertools import combinations_with_replacement,product
from math import isqrt
import json
class K:
    def __init__(self,a=0,b=0):self.a,self.b=Q(a),Q(b)
    def __add__(self,o):
        o=o if isinstance(o,K) else K(o)
        return K(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return K(-self.a,-self.b)
    def __sub__(self,o):return self+-o
    def __rsub__(self,o):return -self+o
    def __mul__(self,o):
        o=o if isinstance(o,K) else K(o)
        return K(self.a*o.a+self.b*o.b,self.a*o.b+self.b*o.a-self.b*o.b)
    __rmul__=__mul__
    def __truediv__(self,o):
        o=o if isinstance(o,K) else K(o)
        c=K(o.a-o.b,-o.b)
        d=(o*c).a
        assert d
        return self*c*Q(1,d)
    def __eq__(self,o):
        o=o if isinstance(o,K) else K(o)
        return (self.a,self.b)==(o.a,o.b)
    def sg(self):
        a=2*self.a-self.b;b=self.b
        if not b:return (a>0)-(a<0)
        if not a or (a>0)==(b>0):return (b>0)-(b<0)
        assert a*a!=5*b*b
        w=a if a*a>5*b*b else b
        return (w>0)-(w<0)
    def __lt__(self,o):return (self-o).sg()<0
    def __le__(self,o):return (self-o).sg()<=0
    def __repr__(self):return f'{self.a} + {self.b}τ'
T=K(0,1);root=1+2*T
A=T/root;B=K(1)/root;C=(1+T)/root
def V(r):return max(-r,2*T*(r-1),min(1-T-r,T*(2*r-1)))
def calc(m,p,r):return min(p-r-T*m,T*(2*r-2*p+m))
def P(r):
    if r<A:return -r
    if r<B:return T*(2*r-1)
    if r<C:return 1-T-r
    return 2*T*(r-1)
for r in [K(Q(i,202)) for i in range(203)]+[A,B,C,T]:
    assert V(r)==P(r)
    assert V(r)==max(calc(m,p,r) for m in range(13) for p in range(-2,13))
    for m in range(2,13):
        for p in range(-2,13):
            assert calc(m,p,r)<=calc(m-2,p-1,r)
    if K(0)<r<A:
        assert calc(0,0,r)==V(r)
        assert root*r<T
    if B<r<T:
        assert calc(1,1,r)==V(r)
        assert root*r-1<T*T

def tri(n,k):
    for r in combinations_with_replacement(range(n+1),n):
        if sum(r)!=k:continue
        f=(n,)+tuple(n-v for v in r)
        if max(i+f[i] for i in range(n+1))*n<2*k:continue
        dp=[-n*n]*(k+1);dp[0]=0
        for _ in range(n):
            dp=[max(dp[j-i]+f[i] for i in range(min(j,n)+1)) for j in range(k+1)]
        if dp[k]>=k:return True
    return False

rows=[]
for n in range(2,12):
    q=(isqrt(5*n*n)-n)//2;r=n*T-q
    z=(isqrt(5*n**4)-n*n)//2
    while not tri(n,z):z-=1
    base=max(n*q,n*n-(q+1)**2)
    if K(0)<r<A:assert z==n*q
    if B<r<T:assert z==(n-1)*(q+1)
    rows.append(dict(N=n,zero=z,old_C5=base))
samples=[0,0]
for n in range(20,2049):
    q=(isqrt(5*n*n)-n)//2;r=n*T-q
    if not (K(Q(1,20))<=r<=K(Q(1,4)) or K(Q(11,20))<=r<=K(Q(3,5))):continue
    choose=int(B<r<T);samples[choose]+=1
    y=q;z=q+choose;m=choose
    cx=(n-m)*y+n*m;cz=(n-m)*z;cc=n*n-y*z
    assert cx==cz+m and cc>=cz
    assert K(cc-cz)==(root*r if choose==0 else root*r-1)*n+(r*r*-1)+choose
    final=cz+1
    # Deficits in exact coordinate repairs, selecting one edge per
    # relevant missing bank in the normal-X, Y0/Z0 rectangles.
    assert max(0,final-cx)==1-m and max(0,final-cz)==1 and cc>=final
print(json.dumps({'exact_phase_grid_and_breaks':207,'small_true_zero_by_full_degree_DP':rows,
                  'capacity_and_slack_checks':samples},indent=2,sort_keys=True))
