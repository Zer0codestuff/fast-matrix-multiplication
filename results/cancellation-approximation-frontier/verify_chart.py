#!/usr/bin/env python3
from fractions import Fraction as F
import itertools as it
import json
from random import Random
r=Random(2359)
def tr(a):return list(zip(*a))
def dot(a,b):return sum(u*v for u,v in zip(a,b))
def mat(a,b):return [[dot(row,col) for col in tr(b)] for row in a]
def plus(a,b):return [[u+v for u,v in zip(x,y)] for x,y in zip(a,b)]
def scale(a,t):return [[v*t for v in x] for x in a]
def R(m,n):return [[F(r.randrange(-5,6)) for j in range(n)] for i in range(m)]
count=0
for m,k,n in it.product(range(1,11),range(2,10),range(1,5)):
    if k<2*n: continue
    for _ in range(10):
        B0=[[F(i==j) for j in range(n)] for i in range(n)]+R(k-n,n)
        S=[[F(i==j) for j in range(k)] for i in range(n)]
        Y=[[F(0) for j in range(n)] for i in range(n)]+R(k-n,n)
        Xs=[]
        for _ in range(2):
            T=R(m,k-n)
            Xs.append([p+q for p,q in zip(scale(mat(T,B0[n:]),-1),T)])
        X0,X=Xs
        Z=R(m,n)
        assert mat(X0,B0)==scale(Z,0) and mat(X,B0)==scale(Z,0)
        for t in (F(1,2),F(-2,3),F(4),F(0)):
            A=plus(scale(plus(X0,X),t),scale(mat(plus(Z,scale(mat(X0,Y),-1)),S),t*t))
            B=plus(B0,scale(Y,t))
            assert mat(A,B)==scale(plus(Z,mat(X,Y)),t*t)
            for i in range(m): assert A[i][n:]==scale(plus(X0,X),t)[i][n:]
            count+=m*n
# g(u,d)=d + d^3/[2(d^2+u^4+1)]; ratio error≤1/2, radial lead d.
# In g(u+x,d+xy) finite mixed coefficient equals g_d(u,d).
# Work in Q[x,y]/(x²,y²) with coefficient tuple 1,x,y,xy.
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def mul(a,b):
    return tuple(sum(a[i]*b[j] for i in range(4) for j in range(4) if not (i&j) and (i|j)==k) for k in range(4))
def inv(a):
    s=[F(1)/a[0],F(0),F(0),F(0)]
    for k in range(1,4):
        s[k]=-sum(a[i]*s[k^i] for i in range(1,4) if i&k==i)/a[0]
    return tuple(s)
def p(a,k):
    b=(F(1),F(0),F(0),F(0))
    for _ in range(k):b=mul(a,b)
    return b
num=0
for u,d in it.product(range(-14,15),repeat=2):
    a=1+u**4
    q=d**2+a
    U=(F(u),F(1),0,0)
    D=(F(d),0,0,F(1))
    den=add(add(p(D,2),p(U,4)),(F(1),0,0,0))
    G=add(D,mul(mul(p(D,3),inv(den)),(F(1,2),0,0,0)))
    assert G[3]==1+F(3*d*d*q-2*d**4,2*q*q)
    assert G[3]>=1
    num+=1
print(json.dumps(dict(affine_scaled_coefficients=count,nonhomogeneous_jacobians=num),sort_keys=True))
