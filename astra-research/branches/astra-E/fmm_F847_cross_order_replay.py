#!/usr/bin/env python3
from itertools import product
from random import Random

def cross(T,t,p):
    return {(r,c):v%p for (i,j,b,w,h,z),v in T.items()
            for r,c in [((2*i+h)*t+z,(2*b+j)*t+w)] if v%p}
def term(a,b,c,t):
    return {(i,j,u,w,v,z):a[2*i+j]*b[u*t+w]*c[v*t+z]
            for i,j,u,v,w,z in product(range(2),range(2),range(2),range(2),range(t),range(t))}
def mm(A,B,p):
    n={}
    for (i,j),v in A.items():
        for (k,l),w in B.items():
            if j==k:n[i,l]=(n.get((i,l),0)+v*w)%p
    return {k:v for k,v in n.items() if v}
def dyad(b,c,p):
    return {(i,j):v*w%p for i,v in enumerate(b) for j,w in enumerate(c) if v*w%p}
r=Random(847)
count=0
for p,t in product((2,3,5,101),range(1,6)):
    T={(i,j,i,w,j,w):1 for i,j,w in product(range(2),range(2),range(t))}
    assert cross(T,t,p)=={(k,k):1 for k in range(4*t)}
    for _ in range(16):
        a,b,c,b1,c1=[r.choices(range(p),k=l) for l in (4,2*t,2*t,2*t,2*t)]
        delta=[0,0,0,1]
        def vec(b,c):
            return [0]*(2*t)+c,[y for w in range(2) for y in [0]*t+b[w*t:(w+1)*t]]
        W,B=vec(b,c); W1,B1=vec(b1,c1)
        assert cross(term(delta,b,c,t),t,p)==dyad(W,B,p)
        assert sum(u*v for u,v in zip(B,W1))%p==sum(u*v for u,v in zip(b[t:],c1[t:]))%p
        assert mm(dyad(W,B,p),dyad(W1,B1,p),p)==dyad(W,[z*sum(u*v for u,v in zip(B,W1)) for z in B1],p)
        count+=1
# Exact integer valuation inequality on every binary word up to length ten.
words=0
for n in range(1,11):
    for w in product((0,1), repeat=n):
        d=sum(w); e=n-d; k=sum(z and (i==0 or not w[i-1]) for i,z in enumerate(w))
        for m in range(1,8):
            for h in range(0,m):
                bound=(d+e-k)*m-d*h
                assert 2*bound>=n*(m-h)-2*m
                words+=1
print('PASS cross terms and weighted consecutive pairing',count)
print('PASS valuation word inequalities',words)
