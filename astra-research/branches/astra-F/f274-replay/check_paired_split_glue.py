#!/usr/bin/env python3
from fractions import Fraction as Q
import itertools,json

def add(a,b):
    v=[(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    while v and not v[-1]:v.pop()
    return v
def scale(a,c):return [x*c for x in a] if c else []
def mul(a,b):
    if not a or not b:return []
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return v
def rem(a,f):
    w=list(a)
    while len(w)>=len(f):
        j=len(w)-len(f);c=w[-1]
        for i,z in enumerate(f):w[i+j]-=c*z
        while w and not w[-1]:w.pop()
    return w
def vp(x,p):
    if not x:return float('inf')
    a,b=Q(x).numerator,Q(x).denominator;j=0
    while a%p==0:a//=p;j+=1
    while b%p==0:b//=p;j-=1
    return j
def value(a,x):return sum(c*x**i for i,c in enumerate(a))
cases=[];cc=0
for p,m,L in [(3,1,1),(5,2,3),(7,3,2),(11,4,4),(11,5,6)]:
    cs=[p**L*(j+1) for j in range(m)]
    ps=[[-c*c,0,1] for c in cs]
    f=[1]
    for q in ps:f=mul(f,q)
    s=2*m
    tape=[]
    for j,c in enumerate(cs):
        H=[1]
        for k,q in enumerate(ps):
            if k!=j:H=mul(H,q)
        den=value(H,c)
        assert vp(den,p)==(s-2)*L and den==value(H,-c)
        ee=scale(H,Q(1,den))
        for k,u in enumerate(cs):
            assert value(ee,u)==value(ee,-u)==int(j==k)
        A=[Q(c)**i if not i%2 else Q(0) for i in range(s)]
        B=[Q(c)**(i-1) if i%2 else Q(0) for i in range(s)]
        D=[x+y for x,y in zip(A,B)]
        for a,w in [(A,[1,-1]),(B,[c*c,-1]),(D,[0,1])]:
            tape.append((a,rem(mul(ee,w),f)))
    for i,j in itertools.product(range(s),repeat=2):
        out=[]
        for a,w in tape:out=add(out,scale(w,a[i]*a[j]))
        assert out==rem([0]*(i+j)+[1],f)
        cc+=1
    assert min(vp(z,p) for a,w in tape for z in w)==-(s-2)*L
    cases.append(dict(p=p,degree=s,roots_depth=L,products=len(tape),
                      tight_before_threshold=(s-1)*L,paired_depth=(s-2)*L))
print(json.dumps(dict(status='PASS',basis_products=cc,cases=cases),indent=2))
