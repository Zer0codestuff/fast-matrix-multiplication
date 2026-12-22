#!/usr/bin/env python3
"""Independent exact Laurent replay of Alekseev–Smirnov Theorem 1 (2013).
Also all 27 nonzero/projective center ranks over F3 (and F2/F5).
"""
from collections import defaultdict, Counter
from itertools import product
def triples(s):
    return [tuple(map(int,t.split(","))) for t in s.split()]
# (input coordinate, exponent, sign). A's entries use ij; B too.
As=[
 "12,1,-1 22,0,1 42,0,1","12,1,1 22,0,-1",
 "11,2,1 12,1,1 21,1,-1 22,0,-1 42,0,-1",
 "41,1,-1 12,1,-1 22,0,1 42,0,1","42,0,1","21,0,1",
 "31,2,1 32,1,1 42,0,1","31,1,1 31,2,1 41,0,1",
 "32,1,1 42,0,1","11,2,1 22,0,1","21,0,1 22,0,1",
 "32,1,1 31,1,-1 42,0,1 41,0,-1","22,0,1"]
Bs=[
 "11,0,-1 22,0,1","21,1,-1 22,0,1","11,0,1",
 "11,0,-1 21,1,1","22,0,1","11,1,-1 21,1,1 12,0,1",
 "12,0,1 21,1,-1","11,1,1 12,0,1 21,2,-1",
 "12,0,-1 21,1,1 22,1,1","12,0,1 21,2,-1 22,1,1",
 "12,0,1 21,1,1","12,0,1","12,0,1"]
Cs={
 11:"1,-2,-1 2,-2,-1 3,-2,1 5,-2,1 6,-2,-1 11,-2,1 13,-2,-1",
 21:"6,-1,-1 11,-1,1 13,-1,-1",
 31:"1,-2,1 2,-2,1 4,-2,-1 5,-2,-1 7,-2,-1 8,-2,1 12,-2,1",
 41:"1,-1,-1 2,-1,-1 4,-1,1 5,-1,1",
 12:"2,-1,1 10,-2,1 13,-2,-1",
 22:"1,0,1 3,0,-1 5,0,-1 6,0,1",
 32:"5,-1,-1 7,-2,1 9,-2,1",
 42:"5,0,1 8,0,1"}
cnt=0; rawneg=0; poscount=0
for c,ss in Cs.items():
    out=defaultdict(int)
    i,j=divmod(c,10)
    for k,e,g in triples(ss):
        for a,f,u in triples(As[k-1]):
            for b,d,v in triples(Bs[k-1]):
                out[a,b,e+f+d]+=g*u*v
                rawneg+=e+f+d<0;cnt+=1
    assert {q:z for q,z in out.items() if z and q[-1]<=0}=={
        (i*10+l,l*10+j,0):1 for l in (1,2)}
    poscount+=sum(bool(z) for q,z in out.items() if q[-1]>0)
print("Published 13-term signed Laurent tape exact over Z:",cnt,
      "raw ordered monomials,",rawneg,"raw negative occurrences cancel,",
      poscount,"positive-degree residual coefficients")
def rank(A,p):
    A=[list(v) for v in A]; n=len(A[0]);m=len(A); r=0
    for j in range(n):
        k=next((k for k in range(r,m) if A[k][j]%p),None)
        if k is None:continue
        A[k],A[r]=A[r],A[k]; inv=pow(A[r][j]%p,-1,p)
        for k in range(r+1,m):
            a=A[k][j]*inv%p
            if a:A[k]=[(x-a*y)%p for x,y in zip(A[k],A[r])]
        r+=1
        if r==m:break
    return r
for p in (2,3,5,7):
    count=Counter()
    for a in product(range(p),repeat=4):
        k=next((k for k in range(4) if a[k]),None)
        if k is None or a[k]!=1:continue
        rest=[l for l in range(4) if l!=k]
        q=[[int(x==l) if x!=k else -a[l] for l in rest] for x in range(4)]
        M=[[0]*6 for _ in range(6)]
        for i,j,z in product(range(2),range(2),range(3)):
            for ix,(b,c) in enumerate(((0,1),(0,2),(1,2))):
                M[3*i+ix][3*j+z]=q[2*i+j][b]*(c==z)-q[2*i+j][c]*(b==z)
        r=rank(M,p)
        assert r==(5 if (a[0]*a[3]-a[1]*a[2])%p==0 else 6)
        count[r]+=1
    print("projective center ranks",p,dict(count))
