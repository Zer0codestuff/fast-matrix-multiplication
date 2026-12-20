#!/usr/bin/env python3
"""Verify the cubic-factor allocation reduction on small ordinary bank instances."""
from semisimple import *
from itertools import combinations
from math import isqrt


def primes(k):
    z=[];p=2
    while len(z)<k:
        if all(p%d for d in range(2,isqrt(p)+1)):z.append(p)
        p+=1
    return tuple(z)


def encode(n,sets):
    assert n%3==0 and set().union(*sets)==set(range(n));k=len(sets);D=3*k;P=primes(k);C=tuple(tuple(sorted(S))for S in sets)
    Qs=tuple((Q(-r),Q(0),Q(0))for r in P)
    L=[]
    for j,S in enumerate(C):
        H=(Q(1),);a=Q(1)
        for i,p in enumerate(P):
            if i==j:continue
            H=polyproduct(H,(Q(-p),Q(0),Q(0),Q(1)));a*=P[j]-p
        # CRT idempotent evaluates at component j to 1, all other components 0.
        I=scale(H,1/a);assert len(I)==D-2
        for l in range(n):
            if l==S[0]:continue
            M=[[Q(0)]*n for _ in range(D)]
            for i,v in enumerate(I):
                M[i][l]+=v
                if l in S:M[i+S.index(l)][S[0]]-=v
            L.append(tuple(tuple(z)for z in M))
    return Qs,L,P


def exact_cover(n,sets,I):
    U=set()
    for i in I:
        if U.intersection(sets[i]):return False
        U.update(sets[i])
    return len(U)==n


def direct_T(n,sets,I,p):
    E=eye(n);T=[None]*n
    for k in I:
        a,b,c=sorted(sets[k]);T[a]=E[b];T[b]=E[c];T[c]=scale(E[a],p[k])
    assert all(v is not None for v in T);return tuple(transpose(T))


def fixtures():
    rng=random.Random(6609);yes=no=queries=0
    for n in (6,9):
        S=tuple(frozenset(v)for v in combinations(range(n),3))
        for k in range(18):
            J=rng.sample(S,5+k%5)
            if set().union(*J)!=set(range(n)):continue
            P,A,qs=encode(n,J);D,e=prepare(P,n,A,());assert D is not None,e
            assert all(len(x[0])==1 for x in D['X'])
            worked=False
            for I in combinations(range(len(J)),n//3):
                Z=set(I);m=tuple(int(j in Z)for j in range(len(J)));c,err=quotas(D,m)
                truth=exact_cover(n,J,I);assert (c is not None)==truth,(n,J,I,c,err);queries+=1
                if truth:
                    T=direct_T(n,J,I,qs);check(D,T,A,());worked=True
            if worked:yes+=1
            else:no+=1
    assert yes and no
    return dict(exact_cover_yes=yes,exact_cover_no=no,allocations_verified=queries)

if __name__=='__main__':print(json.dumps(fixtures(),sort_keys=True))
