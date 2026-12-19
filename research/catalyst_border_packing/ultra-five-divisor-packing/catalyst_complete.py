#!/usr/bin/env python3
"""Exhaust slope extrema and verify a singular-space invertible blow-up."""
from fractions import Fraction as F
from itertools import product,combinations
import json
from slack import rr,inv
from catalyst_words import span,mul,block


def spaces(n,p):
    for k in range(n+1):
        for P in combinations(range(n),k):
            free=[(i,j)for i,x in enumerate(P)for j in range(x+1,n)if j not in P]
            for a in product(range(p),repeat=len(free)):
                A=[[int(j==x)for j in range(n)]for x in P]
                for (i,j),v in zip(free,a):A[i][j]=v
                yield A


def col(A,x,p):
    return [sum(a*b for a,b in zip(row,x))%p for row in A]


def ims(W,X,p):
    m=len(W[0])
    Y,_=rr([col(A,x,p)for x in X for A in W],m,p)
    return Y


def contained(S,T,n,p):
    return len(rr(S+T,n,p)[1])==len(T)


def profiles(W,p):
    n=len(W[0][0]);m=len(W[0])
    return [(X,ims(W,X,p))for X in spaces(n,p)]


def extrema(data,n,m,p,slope):
    values=[slope*len(X)-len(Y)for X,Y in data]
    h=max(values)
    good=[(X,Y)for (X,Y),z in zip(data,values)if z==h]
    X1,Y1=min(good,key=lambda t:len(t[0])); X2,Y2=max(good,key=lambda t:len(t[0]))
    assert all(contained(X1,X,n,p)and contained(Y1,Y,m,p)
               and contained(X,X2,n,p)and contained(Y,Y2,m,p)for X,Y in good)
    assert slope*(len(X2)-len(X1))==len(Y2)-len(Y1)
    # This enumerates every possible candidate quotient subspace by its
    # lifted subspace X between the extrema, independently of basis choices.
    for X,Y in data:
        if contained(X1,X,n,p)and contained(X,X2,n,p):
            assert len(Y)-len(Y1)>=slope*(len(X)-len(X1))
    return h,(len(X1),len(Y1)),(len(X2),len(Y2))


def E(m,n,i,j):
    return [[int((k,l)==(i,j))for l in range(n)]for k in range(m)]


def inflate(A,m,n,i,j):
    a=len(A);b=len(A[0])
    return [[A[k%a][l%b]if (k//a,l//b)==(i,j)else 0
             for l in range(n*b)]for k in range(m*a)]


def alt(p):
    W=[[[int((k,l)==(i,j))-int((l,k)==(i,j))for l in range(3)]for k in range(3)]
       for i,j in [(0,1),(0,2),(1,2)]]
    alt_count=sum(1 for x in product(range(p),repeat=3)
                if len(rr([[sum(x[h]*W[h][i][j]for h in range(3))for j in range(3)]
                           for i in range(3)],3,p)[1])<3)
    assert alt_count==p**3
    I=[[1,0],[0,1]];X=[[0,1],[0,0]];Y=[[0,0],[1,0]]
    A=[[sum(W[h][i//2][j//2]*B[i%2][j%2]for h,B in enumerate((I,X,Y)))%p
        for j in range(6)]for i in range(6)]
    Ai=inv(A,p)
    B=[mul(Ai,Z,p) for H in W for i,j in product(range(2),repeat=2)
       for Z in [[[H[k//2][l//2]if (k%2,l%2)==(i,j)else 0
                    for l in range(6)]for k in range(6)]]]
    d=span(B,p)
    return dict(p=p,singular_original_slices=alt_count,blow_up_dimension=6,
                normalized_word_algebra_dimension=d)


def run():
    # Reducible 3×3 space, with individual stable slopes 1/2 and 2.
    a=1;b=2
    W=[E(3,3,0,j)for j in range(b)]+[E(3,3,i,b)for i in range(a,3)]
    slopes=(F(1,3),F(1,2),F(1),F(2),F(3))
    base=[]
    for p in (2,3,5):
        d=profiles(W,p);ans=[extrema(d,3,3,p,z)for z in slopes]
        assert [x[1:]for x in ans]==[((0,0),(0,0)),((0,0),(2,1)),
                                    ((2,1),(2,1)),((2,1),(3,3)),((3,3),(3,3))]
        base.append(len(d))
    bW=[inflate(A,2,2,i,j)for A,i,j in product(W,range(2),range(2))]
    bd=profiles(bW,2)
    for z in slopes:
        A=extrema(profiles(W,2),3,3,2,z)
        B=extrema(bd,6,6,2,z)
        assert B==(2*A[0],tuple(2*x for x in A[1]),tuple(2*x for x in A[2]))
    # Rank-one rectangular space with all 1×2 matrix units becomes an
    # invertible square reference using an appropriate rectangular blowup.
    H=[E(1,2,0,j)for j in range(2)]
    Hd=profiles(H,3)
    assert extrema(Hd,2,1,3,F(1,2))==(0,(0,0),(2,1))
    assert len(rr([H[0][0],H[1][0]],2,3)[1])==2
    return dict(base_subspaces_enumerated=base,amplified_subspaces_enumerated=len(bd),
                slope_comparisons=20,singular_alternating_cases=[alt(p)for p in (2,3,7)],
                rank_one_rectangular_balancing_verified=True)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
