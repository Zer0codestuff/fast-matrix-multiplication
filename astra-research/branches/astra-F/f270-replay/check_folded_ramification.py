#!/usr/bin/env python3
from fractions import Fraction as Q
from math import comb
from itertools import product
import json

def add(a,b):
    v=[(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    while v and not v[-1]:v.pop()
    return v
def scale(a,c):return [x*c for x in a] if c else []
def mul(a,b):
    if not a or not b:return []
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:v[i+j]+=x*y
    return v
def div(a,b):
    a=list(a)
    out=[0]*max(0,len(a)-len(b)+1)
    assert b[-1]==1
    while len(a)>=len(b):
        j=len(a)-len(b);z=a[-1];out[j]=z
        for i,v in enumerate(b):a[i+j]-=z*v
        while a and not a[-1]:a.pop()
    return out,a
def rem(a,b):return div(a,b)[1]
def deriv(a):return [(i+1)*x for i,x in enumerate(a[1:])]
def shift(a,c):
    out=[0]*len(a)
    for i,b in enumerate(a):
        for j in range(i+1):out[j]+=b*comb(i,j)*c**(i-j)
    return out
def fold(d):
    if d==0:return [1]
    a,b=[1],[-1,1]
    for _ in range(1,d):a,b=b,add([0]+b,scale(a,-1))
    return b
def vp(x,p):
    if not x:return float('inf')
    u,v=Q(x).numerator,Q(x).denominator;j=0
    while u%p==0:u//=p;j+=1
    while v%p==0:v//=p;j-=1
    return j
def localval(a,p,d):return min(vp(c,p)+Q(j,d) for j,c in enumerate(a) if c)
def coeff(a,i):return a[i] if i<len(a) else 0
def mat(a,f):
    d=len(f)-1
    cols=[rem([0]*j+a,f) for j in range(d)]
    return [[Q(coeff(c,i)) for c in cols] for i in range(d)]
def invert(a,f):
    d=len(f)-1
    R=[row+[Q(i==0)] for i,row in enumerate(mat(a,f))]
    for i in range(d):
        k=next(k for k in range(i,d) if R[k][i])
        R[i],R[k]=R[k],R[i]
        z=R[i][i];R[i]=[x/z for x in R[i]]
        for k in range(d):
            if k!=i:
                z=R[k][i];R[k]=[x-z*y for x,y in zip(R[k],R[i])]
    return [r[-1] for r in R]
checks=traces=profiles=0;rows=[]
for p,k in [(3,4),(5,3),(7,3),(11,2)]:
    fk=shift(fold((p**k-1)//2),-2)
    last=[1];vals=[];degs=[]
    for i in range(1,k+1):
        this=shift(fold((p**i-1)//2),-2)
        q,r=div(this,last);assert not r
        d=(p-1)*p**(i-1)//2
        assert len(q)-1==d
        assert vp(q[0],p)==1 and all(vp(c,p)>=1 for c in q[:-1])
        qd=rem(deriv(q),q)
        assert localval(qd,p,d)==i-Q(1,p-1)-Q(1,2*d)
        assert localval(rem(deriv(fk),q),p,d)==k-Q(1,d)
        if d<=12:
            iq=invert(qd,q)
            for e in range(d):
                M=mat(rem([0]*e+iq,q),q)
                assert sum(M[j][j] for j in range(d))==int(e==d-1)
                traces+=1
        vals.append(localval(qd,p,d));degs.append(d);last=this;checks+=1
    for h in range(1,7):
        bound=max(h*k-i-(h-Q(1,2))/d+Q(1,p-1) for i,d in enumerate(degs,1))
        brute=max(sum(k-Q(1,degs[j]) for j in w)-vals[max(w)] for w in product(range(k),repeat=h))
        assert bound==brute
        profiles+=1
    rows.append(dict(p=p,k=k,dimension=(p**k-1)//2,degree_top=degs[-1],
                     exact_asym_depth_slope=str(k-Q(1,degs[-1]))))
print(json.dumps(dict(status='PASS',polynomial_factor_and_derivative_checks=checks,
                      top_trace_checks=traces,profile_optimizations=profiles,rows=rows),indent=2))
