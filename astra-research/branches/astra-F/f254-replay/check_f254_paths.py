#!/usr/bin/env python3
from math import gcd,prod
import json
def rem(a,b):
    while a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a
def gg(a,b):
    while b:a,b=b,rem(a,b)
    return a
def sq(a,f):
    b=0
    while a:
        i=(a&-a).bit_length()-1;a^=1<<i;b^=1<<(2*i)
    return rem(b,f)
def irr(f,n):
    x=2;g=0
    for j in range(1,n+1):
        x=sq(x,f)
        if j<=n//2:
            assert gg(f,x^2)==1
            g+=1
    assert x==2
    return g
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def ident(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def sub(A,B):return [[u-v for u,v in zip(a,b)] for a,b in zip(A,B)]
def add(A,B):return [[u+v for u,v in zip(a,b)] for a,b in zip(A,B)]
def raw(d,k):
    n=2*d
    out=[]
    for i in range(1,n+1):
        u=[0]*n
        for j in range(-k,k+1,2):
            a=(i+j)%(2*(n+1))
            if a in (0,n+1):continue
            if a<=n:u[a-1]+=1
            else:u[2*(n+1)-a-1]-=1
        out.append(u)
    return out
def one(d):
    p0,p1=1,2
    for _ in range(2,d+1):p0,p1=p1,(p1<<1)^p0
    f=p0^p1;checks=irr(f,d)
    T=[[int(abs(i-j)==1 or i==j==d-1) for j in range(d)] for i in range(d)]
    A,B=ident(d),T
    for k in range(d):
        C=A if k==0 else B
        if k>=2:
            A,B=B,sub(mm(T,B),A);C=B
        G=raw(d,k)
        F=[[G[i][j]+G[i][2*d-1-j] for j in range(d)] for i in range(d)]
        assert F==C and all(x in (0,1) for a in C for x in a)
    return dict(d=d,characteristic_mod2_hex=hex(f),irreducibility_gcds=checks,binary_coefficients=d**3)
ds=(5,6,11,23)
assert all(gcd(d,e)==1 for i,d in enumerate(ds) for e in ds[i+1:])
print(json.dumps(dict(status='PASS',fixtures=[one(d) for d in ds],joint_degrees=[prod(ds[:j]) for j in (2,3,4)]),indent=2))
