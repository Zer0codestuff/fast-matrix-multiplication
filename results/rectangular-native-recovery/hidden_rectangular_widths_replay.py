#!/usr/bin/env python3
"""Exact rectangular cut products and unequal-width ambiguity controls."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt

ell=6
B,C=0,3

def native_dims(w):
    return [w[i-1]*w[i]for i in range(ell)]

def sparse(w,fix=None,changed=None):
    keep=[i for i in range(ell)if i!=fix]
    D=Counter()
    for word in product(*(range(x)for x in w)):
        # Edge i is the contracted index from site i to site i+1.
        indices=tuple(word[i-1]*w[i]+word[i]for i in range(ell))
        if fix is not None and indices[fix]!=0:continue
        D[tuple(indices[i]for i in keep)]+=1
        if changed is not None and indices[changed]==1:
            other=list(indices);other[changed]=0
            D[tuple(other[i]for i in keep)]+=1
    return keep,D

def rank_from_disjoint(T,side):
    b=[i for i in range(len(next(iter(T))))if i not in side]
    columns=defaultdict(set)
    for k,v in T.items():
        assert v==1
        a0=tuple(k[i]for i in side); b0=tuple(k[i]for i in b)
        columns[b0].add(a0)
    sets={frozenset(s)for s in columns.values()}
    allrows=set()
    for S in sets:
        assert not (allrows&S);allrows |=S
    return len(sets)

def reduced_widths(w,fix):
    keep,T=sparse(w,fix)
    m=len(keep);R={}
    for a,b in combinations(range(m),2):
        R[a,b]=R[b,a]=rank_from_disjoint(T,range(a+1,b+1))
    result=[]
    for i in range(m):
        j,k=[t for t in range(m)if t!=i][:2]
        m2,rem=divmod(R[i,j]*R[i,k],R[j,k])
        assert not rem
        root=isqrt(m2)
        assert root*root==m2
        result.append(root)
    return {(a,b):z for a,b,z in zip(keep,keep[1:]+keep[:1],result)}

def recover(w):
    W={}
    for fix in (B,C):
        P=reduced_widths(w,fix)
        for (a,b),z in P.items():
            if b==(a+1)%ell:
                if a in W:assert W[a]==z
                W[a]=z
            else:assert z==1
    ans=tuple(W[i]for i in range(ell))
    assert ans==w
    print('raw site dimensions',native_dims(w),'inferred original widths',ans)
    return ans

def sharp(w,change):
    _,T=sparse(w)
    _,G=sparse(w,changed=change)
    D=G-T; other=C if change==B else B
    coords=sorted({v[other]for v in D})
    cut=len(coords)//2
    one={v:1 for v in D if v[other]in coords[:cut]}
    two={v:1 for v in D if v[other]in coords[cut:]}
    r1=[rank_from_disjoint(H,[change])for H in (one,two)]
    r2=[rank_from_disjoint(H,[other])for H in (one,two)]
    d=native_dims(w)[other]
    assert r1==[1,1] and r2==[d//2,(d+1)//2]
    print('native rectangular sharp witness, altered mark',change,
          'residual caps',list(zip(r1,r2)), 'difference nonzeros',len(D))

if __name__=='__main__':
    A=(2,4,2,4,2,4);B0=(4,2,4,2,4,2)
    assert native_dims(A)==native_dims(B0) and A!=B0
    for w in (A,B0,(2,4,3,2,5,3)):
        recover(w)
        sharp(w,B)
        sharp(w,C)

