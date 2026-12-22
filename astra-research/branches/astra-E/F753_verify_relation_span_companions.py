#!/usr/bin/env python3
"""All projective centers over four small fields; exact ranks, no numerical scout."""
from itertools import product, combinations

def rank(A,p):
    A=[list(map(lambda x:x%p,r)) for r in A]
    if not A:return 0
    m,n=len(A),len(A[0]); k=0
    for j in range(n):
        i=next((i for i in range(k,m) if A[i][j]),None)
        if i is None:continue
        A[k],A[i]=A[i],A[k]; v=pow(A[k][j],-1,p)
        A[k]=[(x*v)%p for x in A[k]]
        for i in range(k+1,m):
            t=A[i][j]
            if t:A[i]=[(a-t*b)%p for a,b in zip(A[i],A[k])]
        k+=1
        if k==m:break
    return k

def plan(blocks):
    k=len(blocks[-1]); n=3*k; r=4*k; assert all(blocks[-1][i][j]==(i==j) for i in range(k) for j in range(k))
    rel=[row for block in blocks for row in block]
    F=[[int(i==j) if j<n else -rel[i][j-n] for j in range(r)] for i in range(n)]
    return k,n,r,rel,F

def qproj(point,p):
    h=next(i for i,x in enumerate(point) if x)
    assert point[h]==1
    ar=[j for j in range(4) if j!=h]
    return [[(int(i==j)-int(i==h)*point[j])%p for j in ar] for i in range(4)]

pairs=list(combinations(range(3),2))
def wedge(a,j):
    return [int(j==w)*a[v]-int(j==v)*a[w] for v,w in pairs]

def target_factor(F,u,k,enlarge=False):
    n,r=len(F),len(F[0]);cols=[]
    for i in range(r):
        a=u[i//k]
        W=([int(i==j) for i in range(3)] for j in range(3)) if enlarge and not any(a) else (wedge(a,j) for j in range(3))
        for w in W:cols.append([F[h][i]*x for h in range(n) for x in w])
    return list(map(list,zip(*cols)))

def whole(B,C,u,k):
    n=len(B);r=len(B[0]); out=[[0]*(3*n) for _ in range(3*n)]
    for i in range(r):
        for j in range(3):
            w=wedge(u[i//k],j)
            for x in range(n):
                if not C[x][i]:continue
                for y in range(n):
                    if not B[y][i]:continue
                    for z in range(3):out[3*x+z][3*y+j]+= C[x][i]*B[y][i]*w[z]
    return out

I=[[1,0],[0,1]]
plans=[
  ([[[1]]]*4, [[[1]]]*4),
  ([I,[[1,1],[0,1]],[[1,0],[-1,1]],I],
   [[[1,0],[1,1]],[[1,-1],[0,1]],[[0,-1],[1,0]],I]),
]
for arr in plans:
    k,n,r,br,B=plan(arr[0]); _,_,_,cr,C=plan(arr[1])
    for p in (2,3,5,7):
        def relmat(R):return [ [z*int(i//k==a) for a in range(4) for z in R[i]] for i in range(r)]
        for R,F in ((br,B),(cr,C)):
            assert rank(relmat(R),p)==r
            assert all(sum(a*b for a,b in zip(row,col))%p==0 for row in F for col in zip(*R))
        non=ctr=0
        for h in range(4):
            for rest in product(range(p),repeat=3-h):
                point=(0,)*h+(1,)+rest; u=qproj(point,p)
                center=point.count(0)==3
                ne=2*r-2*k*center; en=2*r+k*center
                assert rank(whole(B,C,u,k),p)==ne,(point,p)
                for F in B,C:
                    assert rank(target_factor(F,u,k),p)==ne,(point,p)
                    assert rank(target_factor(F,u,k,True),p)==en,(point,p)
                if center:ctr+=1
                else:non+=1
        print(f'r={r} F_{p}: regular center checks {non}, actual term center checks {ctr}, rank tests {5*(non+ctr)}, zero mismatches')
