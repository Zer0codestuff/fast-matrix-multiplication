#!/usr/bin/env python3
"""Exact rational LDL+Householder replay and one stacked Strassen assembly."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm
from pathlib import Path
import json

def T(a):return list(map(list,zip(*a)))
def mm(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def I(n):return [[F(int(i==j)) for j in range(n)] for i in range(n)]
def sub(a,b):return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
def sc(a,z):return [[x*z for x in r] for r in a]
def vprod(a,b):return [[x*y for y in b] for x in a]
def zeros(n,m):return [[F(0) for _ in range(m)] for _ in range(n)]
def sqrat(v):
    assert isinstance(v,F) and v>0
    z=v.numerator*v.denominator
    assert z<=500000
    choice={}
    for i in range(isqrt(z)+1):
        for j in range(isqrt(z-i*i)+1):
            choice.setdefault(i*i+j*j,(i,j))
    for k,t in choice.items():
        w=choice.get(z-k)
        if w is not None:
            out=tuple(F(a,v.denominator) for a in t+w)
            assert sum(a*a for a in out)==v
            return out
    raise AssertionError(v)
def dilation(M):
    n=len(M);m=5*n;R=F(1)
    gs=mm(T(M),M)
    while R*R*sum(abs(v) for row in gs for v in row)>=1:R/=2
    X=sc(M,R);G=sub(I(n),mm(T(X),X))
    L=I(n); D=[]
    for j in range(n):
        D.append(G[j][j]-sum(L[j][k]**2*D[k] for k in range(j)))
        assert D[j]>0
        for i in range(j+1,n):
            L[i][j]=(G[i][j]-sum(L[i][k]*D[k]*L[j][k] for k in range(j)))/D[j]
    H=zeros(4*n,n)
    for j,v in enumerate(D):
        for k,r in enumerate(sqrat(v)):H[4*j+k][j]=r
    Y=mm(H,T(L))
    assert mm(T(Y),Y)==G
    F0=X+Y
    assert mm(T(F0),F0)==I(n)
    O=I(m);P=F0
    for j in range(n):
        u=[P[i][j]-int(i==j) for i in range(m)]
        v=sum(x*x for x in u)
        if v:
            Rj=sub(I(m),sc(vprod(u,u),F(2,v)))
            O=mm(Rj,O);P=mm(Rj,P)
        assert [P[i][j] for i in range(m)]==[int(i==j) for i in range(m)]
    Q=T(O);assert mm(T(Q),Q)==I(m)
    signs=[1]*n+[-1]*(m-n)
    four=[]
    for r,c in product(range(2),repeat=2):
        Qrc=[[Q[i][j]*(signs[i] if r else 1)*(signs[j] if c else 1) for j in range(m)] for i in range(m)]
        assert mm(T(Qrc),Qrc)==I(m)
        four.append(sc(Qrc,1/(4*R)))
    U=[[sum(A[i][j] for A in four) for j in range(m)] for i in range(m)]
    assert U==[[M[i][j] if i<n and j<n else F(0) for j in range(m)] for i in range(m)]
    return four,U

def make(v):return [[F(v[2*i+j]) for j in range(2)] for i in range(2)]
U=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
V=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
W=[[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]
bank=[]; keys={}
for tv in zip(U,V,W):
    mats=list(map(make,tv));mats[2]=T(mats[2])
    ids=[]
    for m in mats:
        p=tuple(map(tuple,m))
        if p not in keys:
            keys[p]=len(bank);bank.append(dilation(m))
        ids.append(keys[p])
    assert len(ids)==3
    keys.setdefault('ids',[]).append(ids)
# Check local rank decomposition after actual four-term matrix aggregation.
def embed(P,bx,by):
    # A row and independent column permutation is orthogonal and routes the 2x2 corner.
    rr=list(range(2*bx,2*bx+2))+[i for i in range(10) if i//2!=bx]
    cc=list(range(2*by,2*by+2))+[i for i in range(10) if i//2!=by]
    out=zeros(10,10)
    for i in range(10):
        for j in range(10):out[rr[i]][cc[j]]=P[i][j]
    return out

G=defaultdict(F)
for bx,by,bz in product(range(5),repeat=3):
    for ids in keys['ids']:
        A,B,C=[embed(bank[k][1],r,s) for k,(r,s) in zip(ids,((bx,by),(by,bz),(bz,bx)))]
        for p,q,r in product(((i,j) for i in range(2*bx,2*bx+2) for j in range(2*by,2*by+2)),
                             ((i,j) for i in range(2*by,2*by+2) for j in range(2*bz,2*bz+2)),
                             ((i,j) for i in range(2*bz,2*bz+2) for j in range(2*bx,2*bx+2))):
            G[p,q,r]+=A[p[0]][p[1]]*B[q[0]][q[1]]*C[r[0]][r[1]]
want={((a,b),(b,c),(c,a)):F(1) for a,b,c in product(range(10),repeat=3)}
assert {k:v for k,v in G.items() if v}==want
# Test odd numerator/denominator on a rational matrix too.
dilation([[F(1,2),F(1,3)],[F(-1,3),F(1,2)]])
out={'rational_lifts_checked':len(bank)+1,'orthogonal_summands_each':4,
     'assembled_side':10,'assembled_count_upper':5**3*7*4**3,
     'nonzero_tensor_coefficients':len(want),'visited_composite_coefficients':len(G),
     'scope':'Exact proof-by-composition (linear rational orthogonal lifts and complete block aggregation), not claimed practical performance.'}
Path('audit-D778-rational-conformal-dilation.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
