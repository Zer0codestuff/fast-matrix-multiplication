#!/usr/bin/env python3
"""Sparse integral witnesses for each sharp positional radius."""
from itertools import product
from collections import Counter
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

def trace(n,l,changed=None):
    # Expand actual coefficient maps; a physical E01 at changed
    # now has raw coefficient x01+x00 instead of x01.
    D=Counter()
    for p in product(range(n),repeat=l):
        m=tuple(p[j]*n+p[(j+1)%l]for j in range(l))
        D[m]+=1
        if changed is not None and m[changed]==1:
            a=list(m);a[changed]=0;D[tuple(a)]+=1
    return D

def marg(D,n,m):
    # Build columns only for nonzero positions, then do exact Q rank.
    C={}
    for a,c in D.items():
        k=a[:m]+a[m+1:]
        if k not in C:C[k]=[0]*(n*n)
        C[k][a[m]]+=c
    V=set(map(tuple,C.values()))
    if not V:return 0
    return DomainMatrix.from_list_sympy(len(V),n*n,list(map(list,V))).rank()

def witness(n,l,k):
    b=0;c=k;j=1 if k==2 else b
    F=trace(n,l);G=trace(n,l,j)
    D=G-F
    assert len(D)==n**(l-2) and set(D.values())=={1}
    assert G==F+D
    expect=(n,n) if k==2 else (1,n if k==1 else n*n)
    assert (marg(D,n,b),marg(D,n,c))==expect
    if k==2:
        r=n;E=Counter();H=D
    else:
        P=sorted({m[c]for m in D})
        r=(len(P)+1)//2
        E=Counter({m:v for m,v in D.items()if m[c] in P[:r]})
        H=D-E
    assert all(marg(W,n,i)<=r for W in (E,H)for i in (b,c))
    assert (F+E)+H==G
    print(n,l,k,'threshold',r,'delta',len(D),
          'residual margins',[(marg(W,n,b),marg(W,n,c))for W in (E,H)],flush=True)

def singular_anchor_check(n):
    d=n*n;M=Matrix(n,n,lambda i,j:int(i==j==0))
    unit=[Matrix(n,n,lambda i,j:int(i*n+j==k))for k in range(d)]
    def block(X):
        return Matrix(d,d,lambda i,j:(unit[i]*X*unit[j]*M).trace())
    for X in unit+[Matrix.eye(n),M]:
        assert block(X).rank()==X.rank()
    U=[block(unit[v])for v in range(n)]
    V=[block(unit[v*n])for v in range(n)]
    assert Matrix.hstack(*U).rank()==1
    assert Matrix.hstack(*V).rank()==n
    print('rank-one singular anchor, opposite ruling dimensions',1,n,flush=True)

if __name__=='__main__':
    for n in (2,3,4):
        for l,k in ((3,1),(4,2),(6,3),(7,1),(7,2),(7,3)):
            witness(n,l,k)
        singular_anchor_check(n)
