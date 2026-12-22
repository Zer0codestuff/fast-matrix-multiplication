#!/usr/bin/env python3
"""Dependency-free coefficient and noncommutative replay of the exact ternary tape."""
import argparse,gzip,hashlib,itertools,json,random
from pathlib import Path
H=Path(__file__).resolve().parent
P='d4c84e378be91941b439c4a2f03fb1c2e396326188dd8b309da57afb268c9e1a'
P_POLISH='f96f09834184e9c965c7a62d7eb4d04c014e00090bfe07aa440c3e75e99ae28c'
D='9d885e9297938ebd085839a833f78a6b38bd0c1ec0976edb9d8e0a213ce6be70'

def matrix(a):return [a[8*i:8*(i+1)]for i in range(8)]
def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col,strict=True))for col in zip(*b,strict=True)]for row in a]
def transpose(a):return list(map(list,zip(*a,strict=True)))
def flatten(a):return list(itertools.chain.from_iterable(a))
def sh(b):return hashlib.sha256(b).hexdigest()

def verify(path, original=None):
    raw=path.read_bytes()
    if sh(raw) not in (P,P_POLISH):raise ValueError("Wrong pinned witness bytes")
    v=json.loads(gzip.decompress(raw))
    R=v['term_factors'];G=v.get('matrices');I=v.get('inverses')
    J=[[int(i==j)for j in range(8)]for i in range(8)]
    if G is not None and not all(matmul(u,u0)==matmul(u0,u)==J for u,u0 in zip(G,I,strict=True)):
        raise ValueError("Invalid unimodular rebase")
    n=8;r=336
    if tuple(v['shape'])!=(n,n,n) or v['rank']!=r or len(R)!=r:raise ValueError('bad dimensions')
    S=[]
    for T in R:
        if len(T)!=3 or any(len(u)!=64 or not any(u) or any(t not in (-1,0,1) for t in u) for u in T):
            raise ValueError("Empty or nonternary factor")
        S.append([[(j,k)for j,k in enumerate(u)if k]for u in T])
    Z=[0]*(64**3)
    for X,Y,W in S:
        for i,x in X:
            for j,y in Y:
                k00=(i*64+j)*64;m=x*y
                for k,c in W:Z[k00+k]+=m*c
    for i,j,k in itertools.product(range(8),repeat=3):
        Z[(64*(8*i+j)+(8*j+k))*64+(8*i+k)]-=1
    if any(Z):raise ValueError("Nonzero ordered Brent coefficient")
    gauge_verified=False
    if original and G is None:raise ValueError("The polished variant also changes local Strassen gauges")
    if original:
        source=original.read_bytes()
        if sh(source)!=D:raise ValueError("Wrong D1047 pin")
        F=json.loads(source)['term_factors']
        for k,((x,y,z),t)in enumerate(zip(F,R,strict=True)):
            U,V,W=matrix(x),matrix(y),transpose(matrix(z))
            A=matmul(matmul(G[0],U),I[1]);B=matmul(matmul(G[1],V),I[2]);C=transpose(matmul(matmul(G[2],W),I[0]))
            if list(map(flatten,(A,B,C)))!=t:raise ValueError(f"Gauge mismatch at source slot {k}")
        gauge_verified=True
    def add(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
    def scale(a,s):return tuple(s*x for x in a)
    def mul(a,b):return tuple(a[2*i]*b[j]+a[2*i+1]*b[2+j]for i,j in itertools.product(range(2),repeat=2))
    zero=(0,)*4
    rng=random.Random(336870)
    for _ in range(8):
        A,B=[[tuple(rng.randrange(-7,8)for j in range(4))for i in range(64)]for a in range(2)]
        C=[zero]*64
        for X,Y,W in S:
            U=V=zero
            for i,c in X:U=add(U,scale(A[i],c))
            for i,c in Y:V=add(V,scale(B[i],c))
            uv=mul(U,V)
            for i,c in W:C[i]=add(C[i],scale(uv,c))
        for i,j in itertools.product(range(8),repeat=2):
            V=zero
            for k in range(8):V=add(V,mul(A[8*i+k],B[8*k+j]))
            if V!=C[8*i+j]:raise ValueError("M2(Z) fixture mismatch")
    return dict(file=path.name,sha=sh(raw),products=r,nonzero_nodes=r,coefficient_set=[-1,0,1],ordered_coefficients=len(Z),
                mismatches=0,source_gauge_matched=gauge_verified,noncommutative_fixtures=8,noncommutative_ordered_outputs=512)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--source',type=Path)
    p.add_argument('--path',type=Path,default=H/'8x8x8-r336-ZT-rebased.json.gz')
    a=p.parse_args()
    print(json.dumps(verify(a.path,a.source),indent=2))
