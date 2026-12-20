#!/usr/bin/env python3
"""Integral simultaneous filler prescriptions via unimodular elimination."""
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import json

def solve_integer(E,B,q=None,d=None):
    """Solve E X = B for integer X, given integer row lists (rectangular OK)."""
    m=len(E);assert m==len(B)
    q=len(E[0])if m else q
    d=len(B[0])if m else d
    assert q is not None and d is not None
    if any(Q(x).denominator!=1 for A in (*E,*B)for x in A):
        raise ValueError('not an integer prescription')
    T=[list(map(int,A))for A in E];C=[list(map(int,A))for A in B]
    V=[[int(i==j)for j in range(q)]for i in range(q)]
    def radd(i,j,u):
        T[i]=[x+u*y for x,y in zip(T[i],T[j])]
        C[i]=[x+u*y for x,y in zip(C[i],C[j])]
    def rswap(i,j):T[i],T[j]=T[j],T[i];C[i],C[j]=C[j],C[i]
    def cadd(i,j,u):
        for A in T:A[i]+=u*A[j]
        for A in V:A[i]+=u*A[j]
    def cswap(i,j):
        for A in T:A[i],A[j]=A[j],A[i]
        for A in V:A[i],A[j]=A[j],A[i]
    Z=[];k=0
    while k<min(m,q):
        hit=min(((abs(T[i][j]),i,j)for i in range(k,m)for j in range(k,q)if T[i][j]),default=None)
        if hit is None:break
        _,i,j=hit;rswap(i,k);cswap(j,k)
        while True:
            if T[k][k]<0:radd(k,k,-2)
            move=False;t=T[k][k]
            assert t>0
            for i in range(k+1,m):
                if not T[i][k]:continue
                q0=T[i][k]//t;radd(i,k,-q0)
                if T[i][k]:
                    rswap(i,k);move=True;break
            if move:continue
            for j in range(k+1,q):
                if not T[k][j]:continue
                q0=T[k][j]//t;cadd(j,k,-q0)
                if T[k][j]:
                    cswap(j,k);move=True;break
            if move:continue
            bad=next((i for i in range(k+1,m)if any(T[i][j]%t for j in range(k+1,q))),None)
            if bad is None:break
            # This introduces a row entry not divisible by the current pivot;
            # the next Euclidean pass strictly decreases that pivot.
            radd(k,bad,1)
        Z.append(T[k][k]);k+=1
    assert all(T[i][j]==(Z[i]if i==j and i<k else 0)for i in range(m)for j in range(q))
    assert all(b%a==0 for a,b in zip(Z,Z[1:]))
    if any(x for A in C[k:]for x in A)or any(x%Z[i]for i in range(k)for x in C[i]):return None,Z
    W=[[x//Z[i]for x in C[i]]if i<k else [0]*d for i in range(q)]
    X=[[sum(v*w for v,w in zip(U,col))for col in zip(*W)]for U in V]if d else [[]for _ in range(q)]
    assert all(sum(x*y for x,y in zip(U,c))==B[i][j]for i,U in enumerate(E)for j,c in enumerate(zip(*X)))
    return X,Z

def test():
    R=Random(5827)
    for i in range(500):
        m,q,d=[R.randrange(1,8)for j in range(3)]
        E=[[R.randrange(-6,7)for j in range(q)]for j in range(m)]
        X=tuple(zip(*[[R.randrange(-6,7)for j in range(d)]for j in range(q)]))
        B=[[sum(a*b for a,b in zip(e,x))for x in X]for e in E]
        Z,F=solve_integer(E,B)
        assert Z is not None
    controls=[]
    for E,B in (([[2,1]],[[1]]),([[2,4]],[[1]]),([[2,0],[0,2]],[[2],[3]]),([[1,1],[1,1]],[[1],[2]])):
        result,inv=solve_integer(E,B);controls.append(dict(E=E,B=B,solution=result,invariants=inv))
    assert [z['solution'] is None for z in controls]==[False,True,True,True]
    print(json.dumps(dict(generated_exact_replays=500,controls=controls),sort_keys=True))

if __name__=='__main__':test()
