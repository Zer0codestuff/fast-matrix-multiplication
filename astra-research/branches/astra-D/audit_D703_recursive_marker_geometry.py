"""Finite exact marker-rank and Strassen witness sanity check (D703)."""
from itertools import product
from random import Random
from collections import Counter
import json

U=[(1,0,0,1),(0,0,1,1),(1,0,0,0),(0,0,0,1),(1,1,0,0),(-1,0,1,0),(0,1,0,-1)]
V=[(1,0,0,1),(1,0,0,0),(0,1,0,-1),(-1,0,1,0),(0,0,0,1),(1,1,0,0),(0,0,1,1)]
W=[(1,0,0,1),(0,0,1,-1),(0,1,0,1),(1,0,1,0),(-1,1,0,0),(0,0,0,1),(1,0,0,0)]
D=Counter()
for u,v,w in zip(U,V,W):
    for i,j,z in product(range(4),repeat=3):
        D[i,j,z]+=u[i]*v[j]*w[z]
for i,j,z in product(range(4),repeat=3):
    want=int(i%2==j//2 and z==2*(i//2)+j%2)
    assert D[i,j,z]==want
for F in (U,V,W):
    assert len({tuple(abs(x) for x in z) for z in F})==7

def rank(A,p):
    A=[row[:] for row in A];n=len(A);m=len(A[0])
    r=0
    for j in range(m):
        z=next((i for i in range(r,n) if A[i][j]%p),None)
        if z is None:continue
        A[z],A[r]=A[r],A[z]
        inv=pow(A[r][j]%p,-1,p)
        for i in range(r+1,n):
            c=A[i][j]*inv%p
            for t in range(j,m):
                A[i][t]=(A[i][t]-c*A[r][t])%p
        r+=1
        if r==n:break
    return r
def add(A,B):return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
rng=Random(702703)
out=[]
for k in (2,3,7):
    n=(k+1)*4
    for p in (2,3,11):
        for trial in range(50):
            # A row-flattening column of a sum of <=k arbitrary simple bulk factors.
            bulk=[[0]*n for _ in range(n)]
            for j in range(k):
                a=[rng.randrange(p) for _ in range(n)]
                b=[rng.randrange(p) for _ in range(n)]
                bulk=add(bulk,[[x*y for y in b] for x in a])
            assert rank(bulk,p)<=k
            off=2*(k+1)
            u=[[int(i==j and i<k+1) for j in range(n)] for i in range(n)]
            w=[[int(i==j and k+1<=i<off) for j in range(n)] for i in range(n)]
            X=[[rng.randrange(p) for _ in range(2)] for _ in range(2)]
            X[0][0]=1
            Xbig=[[0]*n for _ in range(n)]
            for j in range(k+1):
                for a,b in product(range(2),repeat=2):
                    Xbig[off+2*j+a][off+2*j+b]=X[a][b]
            assert rank(Xbig,p)==(k+1)*rank(X,p)
            for J in (u,w):
                Z=add(add(bulk,J),Xbig)
                assert any(x%p for row in Z for x in row)
                # Independent rank obstruction on the actual marker block.
                t=0 if J is u else k+1
                K=list(range(t,t+k+1))
                assert rank([[bulk[a][b] for b in K] for a in K],p)<=k
                assert rank([[J[a][b] for b in K] for a in K],p)==k+1
        out.append(dict(K=p,k=k,exact_block_tests=50,marker_rank=k+1))
print(json.dumps(dict(Strassen_exact_Brent_rows=64,fixture=out),indent=2))
