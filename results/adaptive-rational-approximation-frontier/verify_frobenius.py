#!/usr/bin/env python3
"""Exact finite Laurent/jet and branch-saturation controls."""
from fractions import Fraction as F
import itertools as I
from random import Random
import json
rng=Random(401925)
def mon(k,c):return tuple(F(c) if i==k else F(0) for i in range(8))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(a,c):return tuple(x*c for x in a)
def mul(a,b):
    v=[F(0)]*8
    for i,j in I.product(range(8),repeat=2):
        if not i&j:v[i|j]+=a[i]*b[j]
    return tuple(v)
def inv(a):
    assert a[0]
    v=[1/a[0]]+[F(0)]*7
    for k in range(1,8):
        v[k]=-sum(a[i]*v[k^i] for i in range(1,8) if i&k==i)/a[0]
    return tuple(v)
def div(a,b):return mul(a,inv(b))
def poly(*items):return {i:v for i,v in items if any(v)}
def pa(a,b):
    return poly(*[(i,add(a.get(i,mon(0,0)),b.get(i,mon(0,0)))) for i in a.keys()|b.keys()])
def ps(a,c):return poly(*[(i,sc(v,c)) for i,v in a.items()])
def pm(a,b):
    out={}
    for i,u in a.items():
        for j,v in b.items():out[i+j]=add(out.get(i+j,mon(0,0)),mul(u,v))
    return poly(*out.items())
def pe(a,t):
    v=mon(0,0)
    for i,u in a.items():v=add(v,sc(u,t**i))
    return v
def rat(a,b):assert a and b; return a,b
def lead(r):
    a,b=r; i=min(a); j=min(b);return i-j,div(a[i],b[j])
def sign(x):return (x>0)-(x<0)
def small(r):
    out=F(1,2)
    for p in r:
        j=min(p);a=p[j][0]
        if not a:raise ZeroDivisionError('nongeneric fixture')
        s=sum(abs(v[0]) for i,v in p.items() if i>j)
        if s:out=min(out,abs(a)/(2*s))
    return out
def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def raw_matmul(a,b):
    out=[]
    for row in a:
        rr=[]
        for col in zip(*b):
            r={}
            for x,y in zip(row,col):r=pa(r,pm(x,y))
            rr.append(r)
        out.append(rr)
    return out
def R(m,n):
    return [[F(rng.randrange(-4,5)) for j in range(n)] for i in range(m)]
def rr(Rp,Rd):
    return rat(Rp,Rd)
one=poly((0,mon(0,1)))
L={'raw_product_coefficients':0,'path_signs':0,'leading_vector_jets':0,'scalarization_third_jets':0,'zero_tests':0,'gram_ranks':0,'saturated_affine_planes':0,'discarded_nonregular_fixtures':0}
for m,l in ((2,2),(3,3),(4,2),(3,4)):
    k=2*l+1
    for it in range(140):
        bt=R(k-l,l);b0=[[F(i==j) for j in range(l)] for i in range(l)]+bt
        u,v,Yt=R(m,k-l),R(m,k-l),R(k-l,l)
        X0=[[-x for x in row]+u[i] for i,row in enumerate(matmul(u,bt))]
        X=[[-x for x in row]+v[i] for i,row in enumerate(matmul(v,bt))]
        Y=[[F(0) for j in range(l)] for i in range(l)]+Yt
        Z,W=R(m,l),R(m,l);T=matmul(v,Yt);X0Y=matmul(X0,Y)
        if not all((u[0][0],Z[0][0],Z[0][1],Z[1][0],Z[1][1],bt[-1][0],X0[1][0],Z[0][0]*Z[1][1]-Z[0][1]*Z[1][0])):
            L['discarded_nonregular_fixtures']+=1;continue
        A=[];B=[]
        for i in range(m):
            row=[]
            for j in range(k):
                p=poly((1,add(mon(0,X0[i][j]),mon(1,X[i][j]))))
                if j<l:p=pa(p,poly((2,add(add(mon(0,Z[i][j]),mon(2,-X0Y[i][j])),mon(4,W[i][j])))))
                row.append(p)
            A.append(row)
        for i in range(k):
            B.append([poly((0,mon(0,b0[i][j])),(1,mon(2,Y[i][j]))) for j in range(l)])
        C=raw_matmul(A,B)
        D=[[add(add(mon(0,Z[i][j]),mon(3,T[i][j])),mon(4,W[i][j])) for j in range(l)] for i in range(m)]
        U=add(mon(0,u[0][0]),mon(1,v[0][0]))
        for i,j in I.product(range(m),range(l)):
            assert C[i][j]==poly((2,D[i][j]));L['raw_product_coefficients']+=8
        J=[rr(C[0][0],one),rr(pm(A[0][l],C[0][1]),C[0][0]),rr(C[1][0],pm(A[0][l],A[0][l])),rr(A[0][l],C[1][1]),rr(pa(pm(C[0][0],C[1][1]),ps(pm(C[0][1],C[1][0]),-1)),one),rr(B[-1][0],one),rr(A[1][0],one),rr(pa(C[0][0],pm(A[0][l],C[0][1])),one)]
        expect=[D[0][0],div(mul(U,D[0][1]),D[0][0]),div(D[1][0],mul(U,U)),div(U,D[1][1]),add(mul(D[0][0],D[1][1]),sc(mul(D[0][1],D[1][0]),-1)),mon(0,b0[-1][0]),add(mon(0,X0[1][0]),mon(1,X[1][0])),D[0][0]]
        nu=(2,1,0,-1,4,0,1,2)
        for j,r in enumerate(J):
            order,g=lead(r);assert order==nu[j] and g==expect[j]
            L['leading_vector_jets']+=8
            assert not g[2] and not g[5+1] # y and yw absent
            t=small(r)
            for s in (t,t/2,t/7):
                actual=pe(r[0],s)[0]/pe(r[1],s)[0]
                assert sign(actual)==sign(g[0]);L['path_signs']+=1
        assert not pa(C[0][0],ps(C[0][0],-1));L['zero_tests']+=1
        half=mon(0,0)
        for h in expect:
            z=add(h,mon(0,-h[0]));half=add(half,sc(mul(z,z),F(1,2)))
        assert half[7]==sum(h[3]*h[4] for h in expect)
        L['scalarization_third_jets']+=1
# Exact affine-fiber branch saturation for a rational H depending on
# two independent linear forms a=z0+z2,b=z1+z3, with arbitrary dual weights.
for a,b in I.product(range(-7,8),range(-7,8)):
    if b in (0,-2):continue
    for dual in ((1,2,3),(-1,1,7)):
        def psi(z):
            x=z[0]+z[2];y=z[1]+z[3]
            H=(x*x/y,(x+1)/(y+2),y-3)
            g1=2*x/y*dual[0]+dual[1]/(y+2)
            g2=-x*x/y**2*dual[0]-(x+1)/(y+2)**2*dual[1]+dual[2]
            return H,(g1,g2,g1,g2)
        base=[F(a),F(b),F(0),F(0)]
        p=psi(base)
        for i,j in I.product(range(-2,3),repeat=2):
            z=[F(a+i),F(b+j),F(-i),F(-j)]
            q=psi(z)
            assert q==p and tuple(map(sign,q[0]))==tuple(map(sign,p[0]))
            L['saturated_affine_planes']+=1
def rank(A):
    A=[list(map(F,row)) for row in A];q=0
    for j in range(len(A[0])):
        i=next((i for i in range(q,len(A)) if A[i][j]),None)
        if i is None:continue
        A[q],A[i]=A[i],A[q];p=A[q][j];A[q]=[x/p for x in A[q]]
        for k in range(q+1,len(A)):
            p=A[k][j];A[k]=[x-p*y for x,y in zip(A[k],A[q])]
        q+=1
        if q==len(A):break
    return q
for d in range(1,12):
    for h in range(1,14):
        for it in range(8):
            A=R(h,d)
            assert rank(A)==rank(matmul(list(zip(*A)),A));L['gram_ranks']+=1
print(json.dumps(L,sort_keys=True,indent=2))
