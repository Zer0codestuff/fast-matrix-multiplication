#!/usr/bin/env python3
"""Exact rank-lifting kernel for cyclic matrix multiplication tensor coordinates."""
from dataclasses import dataclass
from pathlib import Path
import hashlib


def bits(x):
    while x:
        l=x&-x;yield l.bit_length()-1;x^=l


def matmul_target(d):
    m,n,p=d;A=m*n;B=n*p;C=p*m
    return sum(1<<((i*n+j)*B*C+(j*p+k)*C+(k*m+i)) for i in range(m) for j in range(n) for k in range(p))


def rank1(a,b,c,shape):
    A,B,C=shape
    return sum(c<<(C*(i*B+j)) for i in bits(a) for j in bits(b))


def load_mod2_npz(path,key):
    import numpy as np
    with np.load(path,allow_pickle=False) as archive:
        mats=archive[key]
    assert len(mats)==3 and np.all((mats==0)|(mats==1))
    shape=tuple(len(a) for a in mats)
    terms=[tuple(sum(int(a[j,t])<<j for j in range(len(a))) for a in mats) for t in range(mats[0].shape[1])]
    return shape,terms


def residual(terms,shape,target):
    size=shape[0]*shape[1]*shape[2]
    counts=[0]*size
    for a,b,c in terms:
        for i in bits(rank1(a,b,c,shape)):counts[i]+=1
    check=sum(1<<i for i,v in enumerate(counts) if v%2)
    if check!=target:raise ValueError(('invalid mod2 factorization', (check^target).bit_count()))
    return sum(1<<i for i,v in enumerate(counts) if ((v-((target>>i)&1))//2)%2)


def jacobian(terms,shape):
    for t,(a,b,c) in enumerate(terms):
        for mode,lim in enumerate(shape):
            for i in range(lim):
                change=[a,b,c];change[mode]=1<<i
                yield rank1(*change,shape)


@dataclass
class BinaryQuotient:
    basis: dict
    q: list
    free: list
    target: int
    columns: list

    @classmethod
    def build(cls,columns,size,target):
        basis={};columns=list(columns)
        for col in columns:
            x=col
            while x:
                i=x.bit_length()-1
                if i not in basis:basis[i]=x;break
                x^=basis[i]
        q=[];free=[]
        for i in range(size):
            if i in basis:
                q.append(xor_words(q[j] for j in bits(basis[i]^(1<<i))))
            else:
                q.append(1<<len(free));free.append(i)
        ans=cls(basis,q,free,xor_words(q[j] for j in bits(target)),columns)
        assert all(not ans.project(x) for x in columns)
        return ans

    def project(self,v):
        return xor_words(self.q[i] for i in bits(v))

    def lift_dual(self,qv):
        return sum(1<<i for i,w in enumerate(self.q) if (w&qv).bit_count()%2)


def xor_words(ws):
    t=0
    for x in ws:t^=x
    return t


def canonical_library(path,key='4,4,4'):
    shape,terms=load_mod2_npz(path,key)
    return shape,terms,matmul_target(tuple(map(int,key.split(','))))
