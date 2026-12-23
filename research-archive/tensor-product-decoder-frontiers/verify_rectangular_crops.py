#!/usr/bin/env python3
"""Exhaustive exact crop inequalities for bounded mixed-aspect tensor words."""
from itertools import combinations, product
from math import prod
import json

def rank(A,p):
    A=[list(row) for row in A]
    if not A or not A[0]:return 0
    k=0
    for j in range(len(A[0])):
        q=next((x for x in range(k,len(A)) if A[x][j]%p),None)
        if q is None:continue
        A[q],A[k]=A[k],A[q]
        scale=pow(A[k][j],-1,p)
        for i in range(k+1,len(A)):
            u=A[i][j]*scale%p
            if u:A[i]=[(a-u*b)%p for a,b in zip(A[i],A[k])]
        k+=1
        if k==len(A):return k
    return k

def tr(A):
    return [list(row) for row in zip(*A)]

def kron(A,B,p):
    return [[a*b%p for a in A[i] for b in B[j]]
            for i,j in product(range(len(A)),range(len(B)))]

def subsets(n):
    return sum((list(combinations(range(n),d)) for d in range(1,n+1)),[])

def full_spark(A,p):
    mm,rr=len(A),len(A[0])
    c=0
    for n in range(1,min(mm,rr)+1):
        for I,J in product(combinations(range(mm),n),combinations(range(rr),n)):
            assert rank([[A[i][j] for j in J] for i in I],p)==n
            c+=1
    return c

def check(factors,p):
    local=sum(full_spark(A,p) for A in factors)
    K=[[1]]
    for A in factors:K=kron(K,A,p)
    dims=[(len(A),len(A[0])) for A in factors]
    M,R=len(K),len(K[0])
    params=[]
    for a,b in [(1,1),(3,4),(2,3),(1,2),(1,3),(1,5)]:
        active=[(m,r) for m,r in dims if min(m,r)**b<m**a]
        params.append((a,b,prod(m**a for m,r in active),prod(min(m,r)**b for m,r in active)))
    cases=0
    for I,J in product(subsets(M),subsets(R)):
        q=rank([[K[i][j] for j in J] for i in I],p)
        for a,b,md,sd in params:
            assert (q*R)**b*md >= len(J)**b*len(I)**a*sd
            cases+=1
    return {'shapes':dims,'prime':p,'full_spark_square_minors':local,
            'nonempty_crops':((1<<M)-1)*((1<<R)-1),'rank_power_inequalities':cases}

X=[[1,1,1],[1,2,3]]
W=[[1,1],[1,2]]
A=[[1,1,1,1],[1,2,3,7],[1,4,9,49]]
F=[[1,1]]; G=[[1],[2],[3]]
fixtures=[(5,[tr(X),X]),(5,[X,tr(X)]),(5,[X,W]),(5,[tr(X),W]),
          (101,[A,tr(X)]),(101,[tr(A),X]),(5,[F,G,X]),(5,[G,F,tr(X)]),
          (5,[tr(X),G,F]),(5,[W,W,W])]
a=[check(f,p) for p,f in fixtures]
print(json.dumps({'fixtures':a,'total_crops':sum(t['nonempty_crops'] for t in a),
                  'total_power_inequalities':sum(t['rank_power_inequalities'] for t in a)},indent=2))
