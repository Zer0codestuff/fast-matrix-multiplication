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

D0=(2-2*T)/root;E0=(3-2*T)/root;G0=K(2)/root
cut=[K(0),A,D0,B,T,C,E0,G0,K(1)]
expected=[{(0,0,0)}, {(0,0,0),(0,1,0),(0,1,1),(1,1,1),(3,1,2)}, {(1,1,1),(3,1,2)},
          {(1,1,1)}, {(1,1,1)}, {(1,1,1),(0,2,1),(1,2,1),(1,2,2),(2,2,2),(4,2,3)},
          {(0,2,1),(2,2,2),(4,2,3)}, {(0,2,1),(2,2,2)}, {(0,2,1)}]
def normal_forms(r):
    ans=set()
    for m in range(10):
        for l in range(-2,5):
            if T*(2*r-l)<V(r):continue
            for a in range(-3,m+l+4):
                if min(a,m+l-a)-r-T*m<V(r):continue
                ans.add((m,l,a))
    return ans
tab=[]
for p,r in enumerate(cut):
    R=normal_forms(r)
    assert R==expected[p],(p,r,R)
    h=[a-r-T*m-V(r) for m,l,a in sorted(R)]
    if p in (0,2,3,6,7,8):
        for (m,l,a),z in zip(sorted(R),h):
            assert z<T and 2*z<1 and (m==0 or z<T*T)
        assert all(T*(2*r-l)==V(r) for m,l,a in R)
    tab.append({'r':repr(r),'forms':sorted(R),'slacks':list(map(repr,h))})
assert root*A==T and root*C-1==T
assert T<T+T*T and T<2*T*T
def qt(n):return (isqrt(5*n*n)-n)//2
def menu(N):
    q=qt(N);B=(N-1)*(q+1);D=(N-1)**2-(N-1)*q-q*q
    x=min(B+1,B+D)
    for m in range(min(4,N)+1):
        for u in range(m+1):
            for i,j in product(range(-1,4),repeat=2):
                y,z=q+i,q+j
                if 0<=y<=N and 0<=z<=N:
                    x=max(x,min((N-m)*y+N*u,(N-m)*z+N*(m-u),N*N-y*z))
    return x
counts=[0]*8
for n in range(512,4097):
    q=qt(n);r=n*T-q
    p=next((i for i,(a,b) in enumerate(zip(cut,cut[1:])) if a<r<b),None)
    if p is None or min(r-a if a<r else a-r for a in cut)<K(Q(1,50)):continue
    B=(n-1)*(q+1)
    check=(n*q,n*n-q*(q+1)+2,n*n-q*(q+1),B,B+1,n*n-q*(q+2)+3,
           n*n-q*(q+2),n*n-(q+1)**2)[p]
    assert menu(n)==check,(n,p,menu(n),check)
    counts[p]+=1
m,q=2,1;fib=[]
for j in range(3,37):
    n=m+1;B=m*(q+1)
    if j>=8:
        assert qt(n)==q
        assert menu(n)==B+(j%2)
        if j in (6,7,12,13,24,25,36):fib.append((j,n,menu(n)))
    m,q=m+q,m
print(json.dumps({'closed_junctions':tab,'compact_phase_menu_checks':counts,
                  'microphase_formula_fixtures':fib},indent=2,sort_keys=True))
