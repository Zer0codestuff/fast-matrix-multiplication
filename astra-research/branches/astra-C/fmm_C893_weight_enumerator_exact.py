"""Exact conditional-expectation code and support-union bank regression."""
from fractions import Fraction as Q
from math import comb
from random import Random

def conditional(masks, ones, d):
    L=len(masks); W=Q(0); Z=Q(0)
    for x in range(1,1<<d):
        u=sum(bool(m&x) for m in masks)
        a=sum((v&x).bit_count()%2 for m,v in zip(masks,ones) if not m&x)
        W+=Q(3**u,2**(2*u+a))
        j=max(0,L-d-a+1)
        if j<=u: Z+=Q(sum(comb(u,k) for k in range(j,u+1)),2**u)
    return W,Z

def make(L,d):
    M=[(1<<d)-1]*L; V=[0]*L
    W0,Z0=conditional(M,V,d)
    assert W0==(2**d-1)*Q(3,4)**L and Q(1,2)+Z0<1
    old=Q(1,2)+Z0
    for j in range(L):
        for i in range(d):
            M[j]^=1<<i
            a,z=conditional(M,V,d); p=a/(2*W0)+z
            V[j]^=1<<i
            b,z=conditional(M,V,d); q=b/(2*W0)+z
            assert (p+q)/2==old
            if p<=q: V[j]^=1<<i
            old=min(p,q)
    C=[sum(((x&v).bit_count()%2)<<j for j,v in enumerate(V)) for x in range(1<<d)]
    assert len(set(C))==len(C) and C[0]==0
    assert max(x.bit_count() for x in C)<=L-d
    v=sum(Q(1,2**x.bit_count()) for x in C[1:])
    assert v<2*W0
    return C,v

def verify(L,C):
    d=len(C).bit_length()-1; universe=(1<<L)-1
    def in_S(t):return any(not t&c for c in C[1:])
    def subgrp(t):
        frozen=next((c for c in C[1:] if not c&t),0)
        if not frozen:return [c&t for c in C]
        free=[1<<i for i in range(L) if not frozen>>i&1][:d]
        assert len(free)==d
        return [sum(z for i,z in enumerate(free) if x>>i&1) for x in range(1<<d)]
    rng=Random(L)
    fixture=list(range(1<<L)) if L<=12 else [0,universe,*[rng.randrange(1<<L) for _ in range(500)]]
    for t in fixture:
        H=subgrp(t)
        assert len(H)==len(set(H))==len(C)
        assert all(in_S(t^x) for x in H if x)
    support=C[1:]
    density=Q(0)
    unions=[0]
    for a in range(1,1<<len(support)):
        low=a&-a; u=unions[a^low]|support[low.bit_length()-1]
        unions.append(u)
        density+=(-1)**(a.bit_count()+1)*Q(1,2**u.bit_count())
    assert density<=sum(Q(1,2**x.bit_count()) for x in support)
    if L<=12:assert density==Q(sum(map(in_S,fixture)),1<<L)
    return len(fixture),density

for L,d in ((12,2),(16,2),(24,4),(30,4)):
    C,w=make(L,d)
    n,a=verify(L,C)
    print(f"L={L},d={d}: weights {[c.bit_count() for c in C]}; actual density {a}; W={w}; {n} subgroup fixtures")
