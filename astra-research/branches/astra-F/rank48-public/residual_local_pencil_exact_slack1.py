#!/usr/bin/env python3
'''Complete rank≤dim(pencil)+1 test by all rank-one dyads sharing a quotient syndrome.'''
from residual_structure import rank,xor_words
from find_rank3_completion import system,solve
from itertools import product

def hull(B):
    T=[0]
    for w in B:T += [x^w for x in T]
    return T

def pencil(A,B,C):
    # Inputs are the three vectors per term in the coordinate bases associated to the subset.
    a=max(A).bit_length();b=max(B).bit_length();c=max(C).bit_length()
    return [xor_words(ab(u,v,b) for u,v,w in zip(A,B,C) if w>>k&1) for k in range(c)],a,b

def ab(a,b,s):return xor_words(b<<(s*i) for i in range(a.bit_length()) if a>>i&1)

def to_ab(M,a,b):
    V=[(M>>(b*i))&((1<<b)-1) for i in range(a)]
    s=next(x for x in V if x)
    assert all(v in (0,s) for v in V)
    return sum(bool(x)<<i for i,x in enumerate(V)),s

def splits(M,c,d,r):
    if r==1:
        a,b=to_ab(M,c,d)
        for v in range(1,1<<c):
            if v!=a:yield ab(v,b,d)
        for w in range(1,1<<d):
            if w!=b:yield ab(a,w,d)
        return
    V=[sum(((M>>(d*i+j))&1)<<i for i in range(c)) for j in range(d)]
    a=next(v for v in V if v);b=next(v for v in V if v not in (0,a))
    C=[a,b,a^b]
    B=[sum((v==a)<<i for i,v in enumerate(V)) for a in C]
    for i,j in product(range(3),repeat=2):
        if i!=j:yield ab(C[i],B[i]^B[3-i-j],d)

def test(P,a,b,u):
    dd=rank(P);assert dd==len(P) and u in (dd,dd+1)
    C0=system(P);K=sorted(C0.items(),reverse=True)
    def rem(x):
        for i,(v,w) in K:
            if x>>i&1:x^=v
        return x
    R1=[];R2=[]
    for M in hull(P)[1:]:
        r=rank([(M>>(b*i))&((1<<b)-1) for i in range(a)])
        if r==1:R1.append(M)
        if r==2 and u>dd:R2.append(M)
    X=system(R1);d0=len(X)
    if d0==dd:return 'rankone basis of W',[v for v in R1]
    if u==dd:return 'no rankone basis of W',None
    buckets={}
    for r,R in ((1,R1),(2,R2)):
        for M in R:
            for v in splits(M,a,b,r):
                k=rem(v)
                if k:buckets.setdefault(k,set()).add(v)
    for k,W in buckets.items():
        if len(W)+d0<u:continue
        S=system(R1+list(W))
        if len(S)==u:return 'rankone basis after one extra direction',R1+list(W)
    assert d0<dd
    return 'no rankone completion of W plus one direction',None

def unfold(P,D,a,b):
    W=[]
    for x in D:
        if rank(W+[x])>len(W):W.append(x)
    K=system(W);X=[solve(K,p) for p in P]
    T=[(*to_ab(v,a,b),sum((w>>i&1)<<j for j,w in enumerate(X))) for i,v in enumerate(W)]
    assert all(u and v and w for u,v,w in T)
    assert pencil(*zip(*T))[0]==P
    return T

def test_slack2(P,a,b):
    """Complete unless three buckets of size one could suffice; no negative in that exceptional case."""
    dd=rank(P);assert dd==len(P)
    u=dd+2;T=hull(P)
    C0=system(P);K=sorted(C0.items(),reverse=True)
    def rem(x):
        for i,(v,w) in K:
            if x>>i&1:x^=v
        return x
    def MR(M):return rank([(M>>(b*i))&((1<<b)-1) for i in range(a)])
    R1=[];R2=[]
    for M in T[1:]:
        r=MR(M)
        if r==1:R1.append(M)
        if r==2:R2.append(M)
    d0=len(system(R1))
    if d0==dd:return 'rankone basis of W',R1
    H={}
    for r,R in ((1,R1),(2,R2)):
        for M in R:
            for v in splits(M,a,b,r):
                k=rem(v)
                if k:H.setdefault(k,set()).add(v)
    B={k:list(V) for k,V in H.items()}
    dB={k:rank(R1+V)-d0 for k,V in B.items()}
    H0=sorted(B)
    for k,W in B.items():
        if dB[k]+d0>=dd+1:return 'rankone basis after one extra direction',R1+W
    one={}
    def singleton(q):
        if q not in one:
            one[q]=next((m for v in T if MR(m:=v^q)==1),None)
        return [] if one[q] is None else [one[q]]
    # First every two-dimensional syndrome space with at least two heavy buckets.
    for i,k in enumerate(H0):
        for t in H0[:i]:
            v=k^t
            if v in B and v<t:continue
            if d0+dB[k]+dB[t]+dB.get(v,1)<u:continue
            W=R1+B[k]+B[t]+(B[v] if v in B else singleton(v))
            if rank(W)==u:return 'rankone basis after two extra directions',W
    # Exactly one heavy bucket. If two singleton vectors share its syndrome after XOR,
    # they split a rank≤2 matrix in the associated coset. Enumerate those matrices only.
    for k in H0:
        if d0+dB[k]+2<u:continue
        H1=R1+B[k]
        for v in T:
            M=v^k;r=MR(M)
            if r>2:continue
            assert r>0
            for a0 in splits(M,a,b,r):
                b0=a0^M;s=rem(a0);t=s^k
                if not s or not t or s in B or t in B:continue
                if rank(H1+[a0,b0])==u:return 'rankone basis after two extra directions',H1+[a0,b0]
    if d0+3>=u:return 'three singleton buckets not excluded',None
    return 'no rankone completion of W plus two directions',None
