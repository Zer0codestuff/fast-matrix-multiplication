#!/usr/bin/env python3
"""Replay matched aspect grades and independent packet-algebra amplification."""
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product
from math import lcm
import json
from catalyst_complete import profiles,extrema,E
from catalyst_words import span,block
from transport import transport


def measures(P):
    S=Counter()
    for a,b,c in P:S[F(b,c)]+=a*c
    return S


def grades(P,C):
    G=defaultdict(list)
    for (i,(a,b,c)),(h,(u,v)) in product(enumerate(P),enumerate(C)):
        G[F(c*v,b*u)].append((i,h,a*b*u,a*c*v))
    return dict(G)


def exact_sizes(W,p):
    d=profiles(W,p);n=len(W[0][0]);m=len(W[0])
    slopes={F(y-v,x-u)for (x,y),(u,v) in product({tuple(map(len,z))for z in d},repeat=2)
            if x!=u and F(y-v,x-u)>0}
    out={}
    for l in slopes:
        _,A,B=extrema(d,n,m,p,l)
        if A!=B:out[l]=tuple(b-a for a,b in zip(A,B))
    assert tuple(map(sum,zip(*out.values())))==(n,m)
    return dict(sorted(out.items()))


def mixed_grades():
    C=[E(3,3,0,j)for j in range(2)]+[E(3,3,i,2)for i in range(1,3)]
    S=[(2,2,4),(1,4,2)];T=[(1,4,8),(2,2,1)]
    assert measures(S)==measures(T)=={F(1,2):8,F(2):2}
    rows=[]
    for p in (2,3,5,7):
        Q=exact_sizes(C,p); sizes=list(Q.values())
        A=grades(S,sizes);B=grades(T,sizes)
        assert set(A)==set(B)
        for t in sorted(A):
            da=tuple(map(sum,zip(*(r[2:]for r in A[t]))))
            db=tuple(map(sum,zip(*(r[2:]for r in B[t]))))
            assert da==db and F(da[1],da[0])==t
            if len(A[t])>1:
                assert len({i for i,h,_,_ in A[t]})>1
                assert len({h for i,h,_,_ in A[t]})>1
            rows.append(dict(p=p,slope=str(t),source_labels=len(A[t]),
                             target_labels=len(B[t]),dimensions=da))
    return rows


def m_representation_dims():
    I=[[1,0],[0,1]];J=[[0,1],[0,0]];D=[[1,0],[0,0]]
    out=[]
    for p in (2,3,7):
        for P in ([I,J],[I,J,D]):
            small=span(P,p)
            for m in (1,2,3,4):
                G=[block(X,i,j,m)for X,i,j in product(P,range(m),range(m))]
                large=span(G,p)
                assert large==m*m*small
                out.append((p,m,small,large))
    return out


def arithmetic():
    # Product labels with differently balanced catalyst grades require
    # a single common amplification pair for the whole mixed grade.
    C=[(2,1,1,2),(1,2,2,1)] # (u,v,domain_block,range_block)
    P=[(2,4),(4,2)]
    out=[]
    for ratio in sorted({F(c*v,b*u)for (b,c),(u,v,e,f) in product(P,C)}):
        depend=[(b,c,e,f)for (b,c),(u,v,e,f) in product(P,C)if F(c*v,b*u)==ratio]
        E=ratio.numerator;F1=ratio.denominator
        m=lcm(*(lcm(e,f)for _,_,e,f in depend))
        E*=m;F1*=m
        for b,c,e,f in depend:
            assert not E*b%e and not F1*c%f
            assert E*b//e==F1*c//f
        out.append(dict(ratio=str(ratio),amplification=[E,F1],rows=depend))
    return out


def run():
    return dict(mixed_profiles=mixed_grades(),word_algebras=m_representation_dims(),
                common_balancing_checks=arithmetic())
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
