#!/usr/bin/env python3
"""Finite fixture + pencil-extension algebra for the C1015 criterion."""
from itertools import combinations
from random import Random
from fmm_C1011_companion_kernel_replay import rref,rank,proj
import json

def flats(rhos,p):
    d=len(rhos[0]); n=len(rhos)
    out={}
    for s in range(d):
        for B in combinations(range(n),s):
            if s and rank([rhos[i] for i in B],p)!=s: continue
            H=tuple(i for i in range(n) if rank([rhos[j] for j in (*B,i)],p)==s)
            out[H]=s
    return out

def threshold(d):
    return min(d,3)*(4+d-min(d,3))

def accepted(rhos,p):
    n=len(rhos);d=len(rhos[0])
    f=flats(rhos,p)
    bad=[(len(v),s,threshold(d-s)) for v,s in f.items() if n-len(v)<threshold(d-s)]
    return len(f),bad

def basis_kernel(E,p):
    R,P=rref(E,p)
    F=[j for j in range(len(E[0])) if j not in P]
    K=[]
    for f in F:
        w=[int(j==f) for j in range(len(E[0]))]
        for j,t in enumerate(P):w[t]=-R[j][f]%p
        K.append(w)
    return K

def dp(M,p):
    ar,P=rref(M,p)
    if len(P)<len(M):return 0
    M=[[v%p for v in x]for x in M]
    det=1
    for i in range(len(M)):
        j=next(j for j in range(i,len(M))if M[j][i])
        if i!=j:M[i],M[j]=M[j],M[i];det=-det
        q=M[i][i]; det=det*q%p
        for j in range(i+1,len(M)):
            x=M[j][i]*pow(q,-1,p)
            for k in range(i,len(M)):M[j][k]=(M[j][k]-x*M[i][k])%p
    return det%p

def trim(a,p):
    a=[x%p for x in a]
    while a and not a[-1]:a.pop()
    return a

def gcd(a,b,p):
    a,b=trim(a,p),trim(b,p)
    while b:
        while a and len(a)>=len(b):
            q=a[-1]*pow(b[-1],-1,p)
            s=len(a)-len(b)
            for i,v in enumerate(b):a[s+i]=(a[s+i]-q*v)%p
            a=trim(a,p)
        a,b=b,a
    return [v*pow(a[-1],-1,p)%p for v in a] if a else []

def extpass(K,d,p,pairs):
    M=[]
    for i,j in pairs:
        for v in K:M.append(v[i*d:(i+1)*d]+v[j*d:(j+1)*d])
    return rank(M,p)==2*len(K)

def full_pencil(S,T,d,p):
    # Polynomial-valued minors of S+XT, interpolation degree ≤4; check X=∞ directly.
    if rank([T[i*d:(i+1)*d] for i in range(4)],p)<4:return False
    V=[[pow(t,j,p)for j in range(5)]for t in range(5)]
    poly=[]
    for I in combinations(range(d),4):
        W=[row+[dp([[S[i*d+j]+t*T[i*d+j] for j in I]for i in range(4)],p)]
           for t,row in enumerate(V)]
        R,P=rref(W,p)
        det=[row[-1] for row in R]
        poly=gcd(poly,det,p)
        if poly==[1]:return True
    return False

def uniform(p,d,n):
    return [[pow(t,j,p) for j in range(d)] for t in range(n)]

def scout(p,d,n,rng):
    rs=uniform(p,d,n)
    nf,bad=accepted(rs,p)
    assert not bad
    for trial in range(1,300):
        aa=[[rng.randrange(p) for _ in range(4)]for _ in range(n)]
        if any(not any(v)for v in aa):continue
        K=basis_kernel([[a*r for a in v for r in u] for u,v in zip(rs,aa)],p)
        if len(K)!=4*d-n:continue
        if not len(K):passes=True
        elif len(K)==1:passes=rank([K[0][i*d:(i+1)*d]for i in range(4)],p)==4
        elif len(K)==2:passes=full_pencil(*K,d,p)
        else:raise ValueError
        if not passes:continue
        if not extpass(K,d,p,[(0,1),(2,3)]) or not extpass(K,d,p,[(0,2),(1,3)]):continue
        return dict(p=p,d=d,n=n,flats=nf,kernel_dim=len(K),trial=trial,ext_both=True,
                    absolute_constant_rank=True,head=aa)
    raise RuntimeError

if __name__=="__main__":
    rng=Random(1015)
    positive=[scout(p,d,n,rng) for p,d,n in ((5,1,4),(11,2,8),(13,3,12),(17,4,15),(19,5,18))]
    # Hall failure invisible to total count: add many parallel columns.
    rs=[[1,0,0]]*10+[[0,1,0],[0,0,1],[0,1,1],[0,2,1],[0,3,1],[0,4,1],[0,5,1]]
    nf,bad=accepted(rs,7)
    assert bad and len(rs)>=threshold(3)
    print(json.dumps(dict(positive=positive,negative=dict(p=7,n=17,flats=nf,bad=bad)),indent=2))
    print("ALL PASS")
