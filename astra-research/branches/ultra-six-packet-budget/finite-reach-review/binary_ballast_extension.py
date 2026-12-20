#!/usr/bin/env python3
"""Exact GF(2) coefficient/independence replay for the Vandermonde ballast."""
from itertools import product,combinations
import json
from small_alphabet_stencils import binary_rows,repeat


def mul(a,b,f,D):
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
        if a>>D:a^=f
    return z

def rem(a,b):
    j=b.bit_length()
    while a.bit_length()>=j:a^=b<<(a.bit_length()-j)
    return a

def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return a

def irred(f,D):
    z=2
    for i in range(1,D+1):
        z=mul(z,z,f,D)
        if i<=D//2 and gcd(z^2,f)!=1:return False
    return z==2


def run():
    L=3;d=3*((L-1).bit_length()+1)+1;D=d+1;dim=1+D*L*(L+1);f=next(q for q in range((1<<D)+1,1<<(D+1),2)if irred(q,D));A=[(1,1,1),(2,4,8)];T=[]
    for g,anchor in enumerate(A):
        for x in range(1,1<<d):
            u=(g<<d)|x;z=1;r=0
            for j in range(L):r|=mul(x,z,f,D)<<(D*j);z=mul(z,u,f,D)
            F=repeat(r,L+1);T.append((1,*(v|F for v in anchor)))
    checks=0
    for i in range(1,4):
        X=[v[i]>>1 for v in T];Y=set(X);assert all(X) and len(X)==len(Y)
        assert all((u^v)not in Y for u,v in combinations(X,2));checks+=len(X)*(len(X)-1)//2
    rows=binary_rows(dim,T);E=binary_rows(dim,[(1,*a)for a in A]);assert E==rows
    return dict(binary_dimension=dim,product_terms=len(T),exact_tensor_coefficients=dim**3,all_quotient_triple_tests_via_xor_pairs=checks,field_degree=D,stencil_degree_bound=3*((L-1).bit_length()+1),parameters_bits=d,groups=len(A),mask_polynomial=f)

if __name__=='__main__':print(json.dumps(run(),sort_keys=True))
