#!/usr/bin/env python3
"""Signed weight integer implicit canceling, with no division in its terms."""
from __future__ import annotations
from pathlib import Path
import collections
import gzip
import itertools
import random
import sys
import math

def normalize(terms):
    weight = 1
    vectors = []
    for form in terms:
        entries = sorted(form.items())
        scale = math.gcd(*(v for i, v in entries))
        if entries[0][1] < 0:
            scale = -scale
        weight *= scale
        vectors.append(tuple((i, v//scale) for i, v in entries))
    return weight, vectors


def write(n, terms, path):
    with gzip.open(path, "xt") as out:
        print("FMMQ1", n, n, n, len(terms), file=out)
        for row in terms:
            weight, values = 1, []
            for form in row:
                scale = math.gcd(*form.values())
                weight *= scale
                values.append(len(form))
                for i, value in sorted(form.items()):
                    values.extend((i, value//scale))
            print(weight, 1, *values, file=out)

def leaf():
    # 7-product trace algorithm; output positions are transposed coefficients.
    U=[(1,0,0,1),(0,0,1,1),(1,0,0,0),(0,0,0,1),(1,1,0,0),(-1,0,1,0),(0,1,0,-1)]
    V=[(1,0,0,1),(1,0,0,0),(0,1,0,-1),(-1,0,1,0),(0,0,0,1),(1,1,0,0),(0,0,1,1)]
    W=[(1,0,0,1),(0,1,0,-1),(0,0,1,1),(1,1,0,0),(-1,0,1,0),(0,0,0,1),(1,0,0,0)]
    R=list(zip(U,V,W))
    for a,b,c in itertools.product(range(4),repeat=3):
        q=int(a%2==b//2 and b%2==c//2 and c%2==a//2)
        assert sum(x[a]*y[b]*z[c]for x,y,z in R)==q
    return R
L=leaf()

def add(U,V):
    Z=collections.defaultdict(int,U)
    for i,c in V.items():Z[i]+=c
    return {i:c for i,c in Z.items()if c}
def lin(q,F):
    Z=collections.defaultdict(int)
    for c,f in zip(q,F):
        if c:
            for i,a in f.items():Z[i]+=c*a
    return {i:c for i,c in Z.items()if c}

def signed_modes(m):
    assert m%2==0 and m>=2
    d=m+1;n=2*m;N=2*d
    w=(1,)*(m//2)+(-1,)*(m//2)+(1,)
    assert sum(w)==1
    E=[{}for _ in range(N)]
    P=[{}for _ in range(N)]
    for h in range(2):
        for i in range(m):E[h*d+i][h*m+i]=1;E[h*d+m][h*m+i]=-w[i]
        for j in range(d):
            P[h*d+j]={h*m+i:((w[i]if i==j else 0)-1)for i in range(m)if w[i]!=1 or i!=j}
    assert all(sum(w[i%d]*E[i].get(k,0)for i in range(N))==0 for k in range(n))
    assert all(sum(w[i%d]*P[i].get(k,0)for i in range(N))==0 for k in range(n))
    assert all(sum(w[i%d]*P[i].get(j,0)*E[i].get(k,0)for i in range(N))==(j==k)for j in range(n)for k in range(n))
    M=[{a*n+b:u*v for a,u in E[i].items()for b,v in P[j].items()}for i,j in itertools.product(range(N),repeat=2)]
    def val(h,g,i,j):return M[(h*d+i)*N+g*d+j]
    return val,w

def stock(m):
    d=m+1
    X,w=signed_modes(m)
    W=sum(w);assert W==1
    # Symmetric aggregate: one orientation of each distinct cyclic triple, 
    # and one term for each two-equal multiset.
    P0=[]
    for h in range(2):
        for i,j,k in itertools.product(range(d),repeat=3):
            if i<=j<k or k<j<=i:
                f=lin((1,1,1),(X(h,h,i,j),X(h,h,j,k),X(h,h,k,i)))
                P0.append((w[i]*w[j]*w[k],(f,f,f)))
    assert len(P0)==2*(d**3-d)//3
    P1=[]
    for h,i,j,k in itertools.product(range(2),range(d),range(d),range(d)):
        v=1-h
        a=lin((-1,1,1),(X(h,h,i,j),X(v,h,j,k),X(h,v,k,i)))
        b=lin((1,1,1),(X(h,v,j,k),X(h,h,k,i),X(v,h,i,j)))
        c=lin((-1,1,1),(X(v,h,k,i),X(h,v,i,j),X(h,h,j,k)))
        P1.append((w[i]*w[j]*w[k],(a,b,c)))
    P2=[]
    pairs=[(0,0),(1,0),(0,1),(1,1)]
    for i,j in itertools.product(range(d),repeat=2):
        U=[X(h,v,i,j)for h,v in pairs]
        V=[u if k in (0,3)else {a:-r for a,r in u.items()}for k,u in enumerate(U)]
        if i!=j:
            P2.extend((-W*w[i]*w[j],(lin(a,U),lin(b,U),lin(c,V)))for a,b,c in L)
        else:
            gamma=1-9*w[i]
            A=[{q:gamma*c for q,c in U[0].items()},*U[1:]]
            C=[*V[:3],{q:gamma*c for q,c in V[3].items()}]
            for a,b,c in L:
                # The only nonconstant reciprocal is B's (0,1).
                # In each of the two affected products A=(1,0,0,0)
                # or C=(0,0,0,1). Move that cancelling gamma there.
                if b[1]:
                    assert a==(1,0,0,0) or c==(0,0,0,1)
                    Z=lin((gamma*b[0],b[1],gamma*b[2],gamma*b[3]),U)
                    F0=U[0]if a==(1,0,0,0) else lin(a,A)
                    F1=V[3]if c==(0,0,0,1) else lin(c,C)
                    assert not (a==(1,0,0,0) and c==(0,0,0,1))
                    P2.append((-W*w[i]**2,(F0,Z,F1)))
                else:
                    P2.append((-W*w[i]**2,(lin(a,A),lin(b,U),lin(c,C))))
    print("raw sections",list(map(len,(P0,P1,P2))),"weight sum",W,flush=True)
    return P0+P1+P2

def exact_trial(m,T):
    n=2*m;rng=random.Random(99623)
    for j in range(2):
        A,B,C=[[rng.randrange(-2,3)for _ in range(n*n)]for h in range(3)]
        X=sum(A[i*n+j]*B[j*n+k]*C[k*n+i]for i,j,k in itertools.product(range(n),repeat=3))
        Y=sum(s*math.prod(sum(v[i]*b for i,b in z.items())for v,z in zip((A,B,C),q))for s,q in T)
        print("integer sample",X,Y,flush=True);assert X==Y

def fuse(T):
    T=[(s,t)for s,t in T if s and all(t)]
    for k in range(3):
        A=collections.defaultdict(lambda:collections.defaultdict(int));h,j=(k+1)%3,(k+2)%3
        for s,t in T:
            c,z=normalize(t);assert c.denominator==1
            g=A[z[h],z[j]]
            for i,u in z[k]:g[i]+=int(c)*s*u
        R=[]
        for (u,v),z in A.items():
            z={i:w for i,w in z.items()if w}
            if z:
                P=[None]*3;P[k],P[h],P[j]=z,dict(u),dict(v)
                R.append((1,tuple(P)))
        print("fused mode",k,len(T),"->",len(R),flush=True);T=R
    return [t for _,t in T]

if __name__=="__main__":
    n=int(sys.argv[1])
    if n < 4 or n % 4 or not __debug__:
        raise ValueError("Use a multiple of four and keep assertions enabled")
    T=stock(n//2)
    exact_trial(n//2,T)
    Z=fuse(T)
    p=Path(f"ordinary-{n}-r{len(Z)}-signed-pan7-Z.fmm.gz")
    assert not p.exists()
    write(n,Z,p)
    print(p.name,flush=True)

