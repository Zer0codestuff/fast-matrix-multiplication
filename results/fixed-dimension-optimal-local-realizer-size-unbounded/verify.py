#!/usr/bin/env python3
"""Exact finite controls for the fixed-dimension local-realizer counterexample."""
from itertools import permutations, combinations
from collections import Counter
import json


def relation(u,v):
    g,i=u; h,j=v
    if g in 'ax' and h in 'by':
        return i>j or (i==j and (g,h) in (('a','y'),('x','b')))
    if g in 'az' and h in 'cw':
        return i<j or (i==j and (g,h) in (('a','w'),('z','c')))
    if g=='x' and h in 'cw' or g=='z' and h in 'by':
        return True
    if g=='x' and h=='a':
        return i>j
    if g=='z' and h=='a':
        return i<j
    return False


def literal_orders(n):
    I=range(1,n+1); J=range(n,0,-1)
    def bank(roles, indices):
        return [(r,i) for i in indices for r in roles]
    A=bank('z',J)+bank('ayxb',J)+bank('cw',J)
    B=bank('x',I)+bank('awzc',I)+bank('by',I)
    Ap=bank('z',J)+bank('xbay',J)+bank('cw',J)
    Bp=bank('x',I)+bank('zcaw',I)+bank('by',I)
    local=[A,B]+[[('b',i),('c',i),('a',i)] for i in I]
    return [A,B,Ap,Bp],local


def pos(order):
    assert len(set(order))==len(order)
    return {v:j for j,v in enumerate(order)}


def control_obstruction(vertices,required,E,counts):
    """For every induced order, the listed required inequalities cannot coexist."""
    induced=[(u,v) for u in vertices for v in vertices if (u,v) in E]
    for order in permutations(vertices):
        p=pos(order)
        counts['obstruction_orders']+=1
        valid=all(p[u]<p[v] for u,v in induced)
        if valid:
            counts['valid_induced_orders']+=1
            assert not all(p[u]<p[v] for u,v in required)
    counts['obstruction_instances']+=1


def verify(n,counts):
    I=range(1,n+1)
    V=[(r,i) for i in I for r in 'axzbycw']
    E={(u,v) for u in V for v in V if relation(u,v)}
    succ={u:set() for u in V}
    for u,v in E:
        succ[u].add(v)
    assert all(u not in succ[u] for u in V)
    counts['irreflexive_vertices']+=len(V)
    for u in V:
        for v in succ[u]:
            for w in succ[v]:
                assert w in succ[u]
                counts['transitive_chains']+=1
    full,local=literal_orders(n)
    pp=[pos(o) for o in full]
    assert all(set(p)==set(V) for p in pp)
    extra={(('a',i),(r,i)) for i in I for r in 'bc'}
    for u in V:
        for v in V:
            if u==v:
                continue
            actual=(u,v) in E
            meet2=all(p[u]<p[v] for p in pp[:2])
            meet4=all(p[u]<p[v] for p in pp)
            assert meet2==(actual or (u,v) in extra)
            assert meet4==actual
            counts['full_order_pair_checks']+=2
    lp=[pos(o) for o in local]
    freq=Counter(v for o in local for v in o)
    for v in V:
        assert freq[v]==(3 if v[0] in 'abc' else 2)
        counts['frequency_checks']+=1
    for u in V:
        for v in V:
            if u==v:
                continue
            actual=(u,v) in E
            witness=any(u in p and v in p and p[u]<p[v] for p in lp)
            assert witness==((v,u) not in E)
            if actual:
                assert all(not (u in p and v in p) or p[u]<p[v] for p in lp)
            counts['local_order_pair_checks']+=1
    for i in I:
        for g in 'xz':
            for h in 'bc':
                a=("a",i); x=(g,i); b=(h,i)
                control_obstruction((a,x,b),((b,a),(a,x)),E,counts)
    for i,j in combinations(I,2):
        lo=[('a',i),('x',i),('a',j),('z',j)]
        hi=[('b',i),('y',i),('c',j),('w',j)]
        sub=lo+hi
        expected={(u,v) for k,u in enumerate(lo) for l,v in enumerate(hi) if k!=l}
        assert {(u,v) for u in sub for v in sub if (u,v) in E}==expected
        counts['standard_examples']+=1
        counts['standard_example_pair_checks']+=64
        ai,aj=('a',i),('a',j); bi,cj=('b',i),('c',j)
        control_obstruction((ai,aj,bi,cj),((bi,ai),(cj,aj)),E,counts)
        zi,xj=('z',i),('x',j)
        control_obstruction((ai,aj,zi,xj),((ai,zi),(aj,xj)),E,counts)
    counts['posets']+=1


if __name__=='__main__':
    counts=Counter()
    for n in range(2,49):
        verify(n,counts)
    print(json.dumps(dict(sorted(counts.items())),indent=2,sort_keys=True))
