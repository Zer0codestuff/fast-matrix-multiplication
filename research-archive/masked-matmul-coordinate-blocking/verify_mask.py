#!/usr/bin/env python3
"""Finite exact replay only, independent of entropy/exponent assumptions."""
from collections import Counter, defaultdict
from itertools import product, permutations
from math import factorial
import random


def clean(v):
    return {k:x for k,x in v.items() if x}


def degeneration(d,k):
    t=d//4
    src={*product(range(d),range(d)),*product(range(d,2*d),range(d-t,2*d-t))}
    target=set()
    coeff=Counter()
    for r,j in src:
        if r in range(t):
            X=((r,0,1),)
            if j<d-t:
                Z=((r,1,1),)
            else:
                Z=((r,1,1),(r+d,0,-1))
        elif d<=r<d+t:
            X=((r-d,0,1),(r,1,1))
            Z=((r,0,1),) if j<d else ((r-d,1,1),)
        else:
            X=((r,0,1),)
            Z=((r,1,1),)
        for (u,p,x),(v,q,z),i in product(X,Z,range(k)):
            coeff[(p+q,u,i,j,v)]+=x*z
    # Build target directly from the 4 x 3 incidence pattern, not from either map.
    rows=[list(range(t,d)),list(range(d+t,2*d)),list(range(t)),list(range(d,d+t))]
    cols=[list(range(d-t)),list(range(d-t,d)),list(range(d,2*d-t))]
    blocks={(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1)}
    for a,b in blocks:
        target.update(product(rows[a],cols[b]))
    got=clean(coeff)
    rhs={(1,x,i,y,x):1 for x,y in target for i in range(k)}
    assert {q:z for q,z in got.items() if q[0]<=1}==rhs
    rhs2={(2,x+d,i,y,x):1 for x in range(t) for y in cols[2] for i in range(k)}
    assert {q:z for q,z in got.items() if q[0]>=2}==rhs2
    assert len(target)==2*d*d and len([1 for x,y in target if x in rows[3]])==d*d//16
    best=bestV=0
    for mask in range(1,1<<len(rows)):
        eligible=list(range(len(cols)))
        nr=0
        for i in range(len(rows)):
            if mask>>i&1:
                nr+=len(rows[i]); eligible=[j for j in eligible if (i,j) in blocks]
        area=nr*sum(len(cols[j]) for j in eligible)
        best=max(best,area)
        if mask>>3&1: bestV=max(bestV,area)
    assert (best,bestV)==(d*d,d*d//2)
    return len(rhs),len(rhs2),best,bestV


def multi(c):
    n=factorial(sum(c))
    for a in c:n//=factorial(a)
    return n


def type_rect(m, word, w, xs_all):
    t=Counter(word)
    cond=Counter(zip(w,word))
    cx=Counter((k,r) for k,(r,c) in zip(w,word))
    cy=Counter((k,c) for k,(r,c) in zip(w,word))
    A=[x for x in xs_all if Counter(zip(w,x))==cx]
    B=[y for y in xs_all if Counter(zip(w,y))==cy]
    intersection={(x,y) for x,y in product(A,B) if Counter(zip(x,y))==t}
    target_cond=set()
    for x,y in intersection:
        if Counter(zip(w,zip(x,y)))==cond:target_cond.add((x,y))
    assert target_cond
    total=1
    for label in set(w):total*=multi([q for (l,d),q in cond.items() if l==label])
    assert total==len(target_cond)
    S={(tuple(x for x,y in p),tuple(y for x,y in p)) for p in set(permutations(word))}
    ids=list(range(m)); rotated=defaultdict(set)
    for perm in set(permutations(ids)):
        for x,y in intersection:
            rotated[perm].add((tuple(x[i] for i in perm),tuple(y[i] for i in perm)))
    assert set.union(*rotated.values())==S
    frequencies=Counter(pair for tr in rotated.values() for pair in tr)
    assert len(set(frequencies.values()))==1
    assert len(S)==multi(list(t.values()))
    return len(S),len(intersection),len(target_cond)


def main():
    print('DEGENERATION: d, k, exact degree-1 coefficients, degree-2 remainder, max box, max V box')
    for d,k in [(4,1),(4,7),(8,2),(16,4),(20,13),(36,9)]:
        print(d,k,*degeneration(d,k))
    random.seed(2241)
    _,full_lift,local_lift=type_rect(4,((0,0),(1,1),(0,1),(1,0)),(0,0,1,1),list(product(range(2),repeat=4)))
    assert (full_lift,local_lift)==(8,4)
    ntypes=1
    strict_inter=1
    for m in range(2,7):
        for i in range(22 if m<6 else 10):
            word=tuple((random.randrange(3),random.randrange(3)) for _ in range(m))
            w=tuple(random.randrange(3) for _ in range(m))
            a,c,t=type_rect(m,word,w,list(product(range(3),repeat=m)))
            ntypes+=1
            strict_inter+=c>t
    print('CONDITIONAL TYPE: exact conditional multinomial + transitive coverage',ntypes,'instances, padded excess present',strict_inter)

if __name__=='__main__': main()
