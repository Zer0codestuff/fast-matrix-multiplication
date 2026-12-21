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

D=(2-2*T)/root;E=(3-2*T)/root;G=K(2)/root
cuts=[K(0),A,D,B,T,C,E,G,K(1)]
assert all(s<t for s,t in zip(cuts,cuts[1:]))
def phase(r):
    for i,(s,t) in enumerate(zip(cuts,cuts[1:])):
        if s<r<t:return i
    return None
def normal_forms(r):
    ans=set()
    for m in range(13):
        for l in range(-2,7):
            if T*(2*r-l)<V(r):continue
            for a in range(-2,m+l+3):
                if min(a,m+l-a)-r-T*m<V(r):continue
                ans.add((m,l,a))
    return ans
count=[0]*8
solutions=[{(0,0,0)}, {(1,1,1),(3,1,2)}, {(1,1,1)}, {(1,1,1)}, {(1,1,1)},
           {(0,2,1),(2,2,2),(4,2,3)}, {(0,2,1),(2,2,2)}, {(0,2,1)}]
for z in range(1,501):
    r=K(Q(z,501)); i=phase(r)
    if i is None:continue
    N=normal_forms(r);count[i]+=1
    assert N==solutions[i],(r,i,N)
    for m,l,a in N:
        if i in (1,2,5,6,7):
            S=a-r-T*m-V(r)
            if m:assert 2*S<K(1)
            else:
                assert S<=T and 3*S<K(2)
                if i==7:assert 2*S<K(1)
        if i in (3,4):
            s=root*r-1
            assert s<T
            if i==3:assert s<T*T
            else:assert T*T<s and s<2*T*T
    if i in (1,2,5,6,7):
        ylo=min(j*(l-j) for m,l,a in N for j in range(a-m,a+1))
        assert ylo=={1:-2,2:0,5:-3,6:0,7:1}[i]
def integer_cap(N,i):
    q=(isqrt(5*N*N)-N)//2
    if i==0: return 0,0,q,q,N*q
    if i==1: return 0,3,q+2,q-1,N*N-q*(q+1)+2
    if i==2: return 0,1,q+1,q,N*N-q*(q+1)
    if i==3: return 1,0,q,q+1,(N-1)*(q+1)
    if i==4: return 1,0,q,q+1,(N-1)*(q+1)+1
    if i==5: return 0,4,q+3,q-1,N*N-q*(q+2)+3
    if i==6: return 0,2,q+2,q,N*N-q*(q+2)
    return 0,0,q+1,q+1,N*N-(q+1)**2
sizes=[0]*8; examples=[None]*8
for n in range(512,4097):
    q=(isqrt(5*n*n)-n)//2;r=n*T-q;i=phase(r)
    if i is None or min(min(r-s if s<=r else s-r for s in cuts),K(1))<K(Q(1,50)):continue
    u,v,y,z,cut=integer_cap(n,i)
    cx=(n-u-v)*y+n*u;cz=(n-u-v)*z+n*v;cc=n*n-y*z
    if i==4:cz+=1;cc-=n-y
    assert min(cx,cz,cc)==cut,(n,i,cx,cz,cc,cut)
    examples[i]=examples[i] or (n,cut)
    sizes[i]+=1
print(json.dumps(dict(envelope_grid_per_phase=count,witness_checks_per_phase=sizes,
                      first_checked_witness_per_phase=examples),indent=2,sort_keys=True))
