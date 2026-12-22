#!/usr/bin/env python3
"""Tiny reproducible all-characteristic pair-overlap certificate in the 3×3 short case."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

def native(Z):
    s=len(Z);q=len(Z[0][0]);k=s-1
    small=list(combinations(range(q),k));big=list(combinations(range(q),k+1))
    L=len(small);assert L==len(big)
    out=[[0]*(s*L) for _ in range(s*L)]
    bs={v:i for i,v in enumerate(big)}
    for a,b,z in product(range(s),range(s),range(q)):
        for t,I in enumerate(small):
            if z not in I:
                out[a*L+bs[tuple(sorted(I+(z,)))]][b*L+t]=Z[a][b][z] * (-1 if sum(u<z for u in I)%2 else 1)
    return out,L

def gauss(M,p=0,need_inv=False):
    a=[[Q(x) if not p else x%p for x in row] for row in M]
    n=len(a);c=len(a[0])
    if need_inv:
        assert n==c
        for i,row in enumerate(a):row.extend(int(i==j) for j in range(n))
    ids=list(range(n));rows=[];cols=[];det=1;r=0
    for j in range(c):
        k=next((k for k in range(r,n) if a[k][j]),None)
        if k is None:continue
        if k!=r:
            a[r],a[k]=a[k],a[r]; ids[r],ids[k]=ids[k],ids[r];det=-det
        d=a[r][j];det*=d
        u=pow(d,-1,p) if p else 1/d
        a[r]=[(x*u)%p if p else x*u for x in a[r]]
        for k in range(n):
            if k!=r and a[k][j]:
                v=a[k][j];a[k]=[(x-v*y)%p if p else x-v*y for x,y in zip(a[k],a[r])]
        rows.append(ids[r]);cols.append(j)
        r+=1
        if r==n:break
    if n!=c or r<n:det=0
    if p:det%=p
    return det,rows,cols,[row[c:] for row in a] if need_inv and r==n else None

def link(A,L,r,p=0):
    return [[sum(A[i*L+u][i*L+v] for i in range(r)) for v in range(L)] for u in range(L)]
def screen(Z,p,rs):
    K,L=native(Z);det,_,_,inv=gauss(K,p,True)
    assert det
    print('native det',det,'characteristic',p)
    for r in rs:
        X=link(inv,L,r,p)
        det0,I,J,_=gauss(X,p)
        sub=[[X[i][j] for j in J[:9]] for i in I[:9]]
        dt,_,_,_=gauss(sub,p)
        assert len(I)>=9 and dt
        print('r=',r,'linked rank',len(I),'minor',I[:9],J[:9],dt)
        if not p:assert abs(det)==1 and abs(dt) in (1,2,4,8)

if __name__=='__main__':
    s=3;q=2*s-1
    con=[[[int(k==i+j) for k in range(q)] for j in range(s)] for i in range(s)]
    screen(con,0,(2,3))
    screen(con,2,(3,))
    rng=Random(850)
    zz=[[[rng.choices(range(2),k=q) for j in range(s)] for i in range(s)] for _ in range(4)][-1]
    print('F2 projection',zz)
    screen(zz,2,(2,))
