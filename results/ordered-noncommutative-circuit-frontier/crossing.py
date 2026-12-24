#!/usr/bin/env python3
"""Finite integral elementary crossing fixture (Zhu A.2/A.3); stdlib only."""
from functools import lru_cache
from itertools import product
from math import comb
from fractions import Fraction
import json

def en(S):
    return sum(2*j+1 for j in S)

@lru_cache(None)
def states(B):
    def rec(j,b):
        yield ()
        for i in range(j,(b+1)//2):
            for rest in rec(i+1,b-2*i-1):
                yield (i,)+rest
    return tuple(sorted(rec(0,B),key=lambda S:(en(S),S)))

def gb(n,k):
    return (comb(n,k) if k<=n else 0) if n>=0 else (-1)**k*comb(k-n-1,k)

@lru_cache(None)
def ym(I,A,B):
    # Direct normal ordered field matrix element Y_I(1) from Appendix A.2.
    # All deletions must originate in B, all creations finish in A.
    r=0
    for marks in product((0,1),repeat=len(I)): # 0 creation, 1 deletion
        odd=sum(marks[i]>marks[j] for i in range(len(I)) for j in range(i+1,len(I)))
        p=sorted(range(len(I)),key=lambda i:marks[i])
        for js in product(*(B if x else A for x in marks)):
            S=set(B);w=(-1)**odd
            for i in reversed(p):
                j=js[i]; dl=marks[i]
                if (j in S)!=bool(dl):
                    w=0
                    break
                w*=(-1)**sum(s<j for s in S)*gb(-j-1 if dl else j,I[i])
                if dl: S.remove(j)
                else: S.add(j)
            if S==set(A): r+=w
    return r

def inv(C):
    n=len(C)
    M=[[Fraction(x) for x in row]+[Fraction(i==j) for j in range(n)] for i,row in enumerate(C)]
    for i in range(n):
        k=next(k for k in range(i,n) if M[k][i])
        M[i],M[k]=M[k],M[i]
        x=M[i][i]
        M[i]=[y/x for y in M[i]]
        for k in range(n):
            if k!=i:
                x=M[k][i]
                M[k]=[y-x*z for y,z in zip(M[k],M[i])]
    assert all(x.denominator==1 for row in M for x in row[n:])
    Z=[[int(x) for x in row[n:]] for row in M]
    assert all(sum(Z[i][k]*C[k][j] for k in range(n))==(i==j)
               for i,j in product(range(n),repeat=2))
    return Z

@lru_cache(None)
def crossing(a,b):
    H=next(h for h in range(100) if len(states(h))>=a)
    E=next(e for e in range(100) if len(states(e))>=b)
    A=states(H); B=states(E); N=(H+E+1)//2; L=2*N
    F=[{} for _ in range(L+1)]
    for i,I in enumerate(A):
      for j,J in enumerate(A):
        if len(I)!=len(J): continue
        P=(en(I)+en(J))//2
        for k,alpha in enumerate(B):
          for l,beta in enumerate(B):
            for S in states(2*L):
              x=ym(I,alpha,S)*ym(J,S,beta)
              if not x: continue
              v=2*N+en(S)-en(beta)-en(J)
              assert not v%2
              for h in range(P+1):
                w=v//2+h
                if 0<=w<=L:
                  key=i,j,k,l
                  F[w][key]=F[w].get(key,0)+x*(-1)**h*comb(P,h)
    C=[[sum(f.get((i,j,0,0),0) for f in F) for j in range(len(A))] for i in range(len(A))]
    Z=inv(C); G=[]
    for i,j,k,l in product(range(len(A)),range(len(A)),range(len(B)),range(len(B))):
        assert sum(f.get((i,j,k,l),0) for f in F)==C[i][j]*(k==l)
    for f in F:
        ff={}
        for i,j,k,l in product(range(a),range(a),range(b),range(b)):
            w=sum(Z[i][h]*f.get((h,j,k,l),0) for h in range(len(A)))
            if w: ff[i,j,k,l]=w
        if ff: G.append(ff)
    for i,j,k,l in product(range(a),range(a),range(b),range(b)):
        assert sum(g.get((i,j,k,l),0) for g in G)==(i==j and k==l)
    return tuple(G)

def factors(F,a,b,o):
    # Integer finite factorization by grouping signed duplicate rows.
    # No finite optimal matrix-rank claim. L,R store row vectors over
    # a shared new label. o=1 exchanges the two endpoints of wire 2.
    ab=list(product(range(a),range(b)))
    rows=[]
    for x,z in ab:
        row=tuple(F.get((x,y,w,z) if o else (x,y,z,w),0) for y,w in ab)
        rows.append(row)
    keys=[]; marks=[]
    for row in rows:
        if not any(row): marks.append((None,0));continue
        sign=1 if next(e for e in row if e)>0 else -1
        key=tuple(sign*e for e in row)
        if key not in keys: keys.append(key)
        marks.append((keys.index(key),sign))
    L={x:tuple(sign*int(j==h) for j in range(len(keys)))
       for x,(h,sign) in zip(ab,marks)}
    R={x:tuple(key[j] for key in keys) for j,x in enumerate(ab)}
    assert keys
    for x,y,z,w in product(range(a),range(a),range(b),range(b)):
        l,r=((x,w),(y,z)) if o else ((x,z),(y,w))
        assert sum(i*j for i,j in zip(L[l],R[r]))==F.get((x,y,z,w),0)
    return L,R,len(keys)

def combine(x,y,F):
    # Each input map has endpoint tuple keys and values on its interface.
    res={}
    for k,A in x.items():
      for l,B in y.items():
        res[k+l]=tuple(sum(a*b*F[i,j][h] for i,a in enumerate(A)
                           for j,b in enumerate(B) if a and b)
                         for h in range(len(next(iter(F.values())))))
    return res

def merge(X,Y,F,o):
    # X=(left endpoint list,left map,right endpoint list,right map,r)
    le,L,re,R,a=X; le2,L2,re2,R2,b=Y
    fl,fr,r=factors(F,a,b,o)
    if o:
        le2,L2,re2,R2=re2,R2,le2,L2
    return le+le2,combine(L,L2,fl),re+re2,combine(R,R2,fr),r

def basis(v):
    D={(i,):tuple(int(i==j) for j in range(2)) for i in range(2)}
    return (2*v,),D,(2*v+1,),D,2

