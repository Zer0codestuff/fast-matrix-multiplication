#!/usr/bin/env python3
"""Integral coefficient replay for the three 2-by-2-by-2-by-2 determinant identity."""
from itertools import product, permutations

def flatten(rows,cols):
    mat=[]
    for a,b in product(range(2),repeat=2):
        r=[]
        for c,d in product(range(2),repeat=2):
            z=[None]*4
            for i,j in zip(rows+cols,(a,b,c,d)):z[i]=j
            r.append(sum(x<<(3-q) for q,x in enumerate(z)))
        mat.append(r)
    return mat

def det(M):
    D={}
    for s in permutations(range(4)):
        z=tuple(sorted(M[i][j] for i,j in enumerate(s)))
        d=(-1)**sum(s[i]>s[j] for i in range(4) for j in range(i+1,4))
        D[z]=D.get(z,0)+d
    return D

L=det(flatten((0,1),(2,3)))
M=det(flatten((0,2),(1,3)))
N=det(flatten((0,3),(1,2)))
S=set(L)|set(M)|set(N)
assert all(L.get(z,0)-M.get(z,0)+N.get(z,0)==0 for z in S)
assert len(S)==36
print("PASS: L−M+N coefficientwise 0;",len(S),"distinct monomials checked")
