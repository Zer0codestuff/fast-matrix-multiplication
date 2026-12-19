#!/usr/bin/env python3
"""Verify centroid factorization and rank-triple cancellation independently."""
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
import json
from catalyst_centroid import terms as cw


def MM(a,b,c):
    return [(i*b+j,j*c+k,k*a+i)for i,j,k in product(range(a),range(b),range(c))], (a*b,b*c,c*a)


def tensor(A,B):
    X,D=A;Y,E=B
    return [tuple(x*e+y for x,y,e in zip(s,t,E))for s,t in product(X,Y)],tuple(d*e for d,e in zip(D,E))


def sumt(P):
    S=[];D=[0,0,0]
    for T,E in P:
        S.extend(tuple(a+b for a,b in zip(s,D))for s in T)
        D=[a+b for a,b in zip(D,E)]
    return S,tuple(D)


def centroid(X):
    T,D=X
    # In a partial-linear support every fixed pair determines at most one
    # remaining label. The common-action equations are exactly equal/zero
    # equations on endomorphism entries, not a dimension formula.
    dic=[{}for _ in range(3)]
    for q in range(3):
        for t in T:
            k=t[:q]+t[q+1:]
            assert k not in dic[q];dic[q][k]=t[q]
    offsets=[0,D[0]**2,D[0]**2+D[1]**2];Z=sum(d*d for d in D)
    P=list(range(Z+1))
    def root(x):
        while P[x]!=x:
            P[x]=P[P[x]];x=P[x]
        return x
    for t in product(*(range(d)for d in D)):
        rows=[]
        for q in range(3):
            k=t[:q]+t[q+1:]
            rows.append(offsets[q]+t[q]*D[q]+dic[q][k]if k in dic[q]else Z)
        P[root(rows[0])]=root(rows[1]);P[root(rows[0])]=root(rows[2])
    return len({root(x)for x in range(Z+1)})-1


def cancelled_profiles():
    vals=list(product(range(1,4),repeat=3))
    catalysts=[[(1,1,1),(2,3,2)],[(1,2,3),(3,2,1),(2,3,1)],[(2,2,2)]*2]
    shapes=[]
    for s in combinations_with_replacement(vals,2):
        shapes.append(tuple(sorted(tuple((a*b,b*c,c*a))for a,b,c in s)))
    assert len(shapes)==len(set(shapes))
    for D in catalysts:
        seen=set()
        for S in shapes:
            P=tuple(sorted(tuple(x*y for x,y in zip(s,d))for s,d in product(S,D)))
            assert P not in seen;seen.add(P)
    return len(shapes)*len(catalysts)


def run():
    W=([(0,0,1),(0,1,0),(1,0,0)],(2,2,2))
    G=([(0,0,0),(1,1,1)],(2,2,2))
    L=(cw(2),(6,6,6))
    U=([(0,0,0)],(1,1,1))
    cats=[("W",W,2),("GHZ",G,2),("cyclic_2",L,9),
          ("W_plus_unit",sumt([W,U]),3)]
    entries=[]
    for name,C,expected in cats:
        assert centroid(C)==expected
        for a,b,c in [(1,1,2),(2,1,3),(2,2,2),(3,2,2)]:
            P=tensor(MM(a,b,c),C)
            d=centroid(P);assert d==expected
            entries.append(dict(catalyst=name,format=[a,b,c],shape=P[1],centroid=d))
        P=tensor(sumt([MM(1,2,1),MM(2,1,1)]),C)
        assert centroid(P)==2*expected
    gaps=0
    for n in range(2,100):
        S=[(n,n,n)]*6
        T=[tuple(n+e*int(i==j)for i in range(3))for j,e in product(range(3),(-1,1))]
        assert len(S)==len(T) and Counter(S)!=Counter(T)
        assert all(sum(a[i]*a[j]for a in S)==sum(a[i]*a[j]for a in T)
                   for i,j in [(0,1),(1,2),(2,0)])
        gaps+=1
    return dict(companion_systems=entries,exact_cancellation_fixtures=cancelled_profiles(),
                fully_saturated_no_catalyst_family_cases=gaps)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
