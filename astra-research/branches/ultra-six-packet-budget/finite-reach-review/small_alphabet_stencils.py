#!/usr/bin/env python3
"""Direct full-coefficient checks for small-alphabet protecting stencils."""
from itertools import product, combinations
from fractions import Fraction
import json, random


def onebits(x):
    while x:
        v=x&-x;yield v.bit_length()-1;x^=v


def repeat(v,r):
    return sum(((1<<r)-1)<<(r*i+1)for i in onebits(v))


def signed_rows(dim,terms):
    # Balanced packed evaluation; equality to expected means coefficientwise equality.
    # Source bound at each slot ≤len(terms), even with negative weights.
    shift=(2*(len(terms)+2)).bit_length();out=[0]*(dim*dim);C={}
    for w,a,b,c in terms:
        if c not in C:C[c]=sum(1<<(shift*j)for j in onebits(c))
        c=w*C[c];rows=[i*dim for i in onebits(a)];cols=list(onebits(b))
        for p in rows:
            for j in cols:out[p+j]+=c
    return out,shift


def binary_rows(dim,terms):
    out=[0]*(dim*dim)
    for w,a,b,c in terms:
        rows=[i*dim for i in onebits(a)];cols=list(onebits(b))
        for p in rows:
            for j in cols:out[p+j]^=c
    return out


def verify_features(T,cap,dim,seed=10):
    for i in range(1,4):
        V=[v[i]>>1 for v in T];assert all(V) and len(set(V))==len(V)
        if cap>2:
            R=random.Random(seed+i)
            n=min(len(V),cap)
            for _ in range(250):
                X=R.sample(V,n);U=set()
                for x in X:
                    while x and x.bit_length() in U:x^=U[x.bit_length()]
                    assert x
                    if isinstance(U,set):U={}
                    U[x.bit_length()]=x
    return len(T)*3 if cap==2 else 750


def monomial_fixture():
    # L=4, h=2: 2L must be strictly <2^(h+1), so use h=3.
    L=4;h=3;d=3*h+1;groups=2;gbit=1
    S=[sum(1<<j for j in J)for r in range(1,h+1)for J in combinations(range(d+gbit),r) if any(j<d for j in J)]
    dim=1+(L+1)*len(S);A=[(1,1,1,1),(-1,2,4,8)];T=[]
    # For L>=3 an emitted tape could be large and dense; verify each actual monomial triple
    # by its union signature instead of expanding a vast ambient cube.
    for g,(w,*a) in enumerate(A):
        for x in range(1,1<<d):
            b=(g<<d)|x;z=sum(1<<i for i,M in enumerate(S)if b&M==M);F=repeat(z,L+1);T.append((w*(-1)**(x.bit_count()+1),*(u|F for u in a)))
    for i in range(1,4):
        V=[t[i]>>1 for t in T];assert all(V)and len(set(V))==len(V);R=random.Random(i)
        for _ in range(250):
            basis={}
            for x in R.sample(V,L):
                while x.bit_length() in basis:x^=basis[x.bit_length()]
                assert x;basis[x.bit_length()]=x
    patterns={M&((1<<d)-1)for M in S}|{0};pairs={a|b for a in patterns for b in patterns};triples={a|b for a in pairs for b in patterns}
    assert all(m.bit_count()<=3*h<d for m in triples)
    for m in triples:
        s=sum((-1)**(x.bit_count()+1)for x in range(1,1<<d)if x&m==m)
        assert s==(m==0)
    return dict(mode='general integer moment stencil',groups=groups,dimension=dim,stencil_products=len(T),independence_sample=750,exact_boolean_union_moments=len(triples),protected_packet_cap=L)


def L2_ordinary(reduce_mod2=False):
    # For pairwise independence, linear real features suffice: recover x from its raw bits,
    # then recover every tag bit from one nonzero x coordinate times all tag coordinates.
    d=4;n=2
    while 3*d*(1+(n**3-2).bit_length())>=n*n:n+=1
    dim=n*n;tagbits=(n**3-2).bit_length();T=[(1,1,1,1)];g=0
    for i,j,k in product(range(n),repeat=3):
        if not (i or j or k):continue
        tags=g;g+=1;nodes=(1<<(i*n+j),1<<(j*n+k),1<<(k*n+i))
        for x in range(1,1<<d):
            y=x
            for b in onebits(tags):y|=x<<(d*(b+1))
            F=repeat(y,3);T.append(((-1)**(x.bit_count()+1),*(A|F for A in nodes)))
    assert g==n**3-1
    M=verify_features(T[1:],2,dim)
    if reduce_mod2:
        got=binary_rows(dim,T);E=[0]*(dim*dim)
        for i,j,k in product(range(n),repeat=3):E[(i*n+j)*dim+j*n+k]=1<<(k*n+i)
    else:
        got,b=signed_rows(dim,T);E=[0]*(dim*dim)
        for i,j,k in product(range(n),repeat=3):E[(i*n+j)*dim+j*n+k]=1<<(b*(k*n+i))
    assert got==E
    return dict(mode='F2' if reduce_mod2 else 'Z',order=n,products=len(T),brent=n**6,zero_brent=n**6-n**3,all_quotient_singletons_and_pairs_independent=M,initial_alphabet='binary'if reduce_mod2 else'ternary')

if __name__=='__main__':print(json.dumps([L2_ordinary(),L2_ordinary(True),monomial_fixture()],sort_keys=True))
