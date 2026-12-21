#!/usr/bin/env python3
"""Exact small fixtures for the golden-book theorem; no packages needed."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import isqrt
import json

PARTS = (('X',), ('Y1','Y0'), ('Z1','Z0'))
VCLS = {v:i for i,vs in enumerate(PARTS) for v in vs}
MASS = {'X':(1,0), 'Y1':(0,1), 'Y0':(1,-1), 'Z1':(0,1), 'Z0':(1,-1)}
SCORE={(0,1):(0,1),(0,2):(0,1),(1,2):(1,0)}
def add(x,y): return x[0]+y[0],x[1]+y[1]
def sub(x,y): return x[0]-y[0],x[1]-y[1]
def mul(x,y):
    a,b=x; c,d=y
    return a*c+b*d,a*d+b*c-b*d
def sgn(x):
    # 2(a+b tau) = 2a-b+b sqrt(5); compare opposite signs by squaring.
    a,b=x; v=2*a-b
    if not b: return (v>0)-(v<0)
    if not v or (b>0)==(v>0): return 1 if b>0 else -1
    assert v*v != 5*b*b
    winner=v if v*v>5*b*b else b
    return (winner>0)-(winner<0)
def edges(a,b):
    u,v=sorted((a,b),key=VCLS.__getitem__)
    i,j=VCLS[u],VCLS[v]
    if i==j: return False
    if i==0: return v.endswith('1')
    return (u,v)!=('Y1','Z1')
def pattern_test():
    expected = [{'Y1 Z1'},{'X Z0','Z1 Z0'},{'X Y0','Y1 Y0'}]
    counts=[]; gaps=[]
    for i in range(3):
        vs=[v for j,P in enumerate(PARTS) if j!=i for v in P]
        scores={}
        for m in range(1<<len(vs)):
            keep=[v for j,v in enumerate(vs) if m>>j&1]
            if any(edges(a,b) for a,b in combinations(keep,2)): continue
            value=(0,0)
            for v in keep:
                value=add(value,mul(MASS[v],SCORE[tuple(sorted((i,VCLS[v])))]))
            scores[' '.join(keep)]=value
        mx=next(x for x in scores.values() if all(sgn(sub(x,y))>=0 for y in scores.values()))
        assert {k for k,v in scores.items() if v==mx}==expected[i]
        vals=[v for v in scores.values() if v!=mx]
        second=next(x for x in vals if all(sgn(sub(x,y))>=0 for y in vals))
        gaps.append(sub(mx,second)); counts.append(len(scores))
    holes={}
    for i,j in combinations(range(3),2):
        for a,b in product(PARTS[i],PARTS[j]):
            if edges(a,b): continue
            good=[u for u in PARTS[3-i-j] if edges(a,u) and edges(b,u)]
            assert good
            holes[a+b]=good
    # Factor a^2*t-a+(1-t) = t(a-t)(a-1) in Z[t]/(t^2+t-1).
    assert mul((0,1),add((1,0),(0,1)))==(1,0)
    assert mul((0,1),(0,1))==(1,-1)
    return {'counts':counts,'gaps':gaps,'forbidden_pair_common_groups':holes}

def matching_core():
    cls=((0,1),(2,3),(4,5))
    all_edges=[(x,y) for i,j in combinations(range(3),2) for x,y in product(cls[i],cls[j])]
    tri=[((x,y),(x,z),(y,z)) for x,y,z in product(*cls)]
    ntri0=nisolated=nmatches=orders=0
    for m in range(1<<12):
        E={e for q,e in enumerate(all_edges) if m>>q&1}
        if any(all(e in E for e in t) for t in tri): continue
        ntri0+=1
        zero=any(not any(tuple(sorted((x,y))) in E for y in cls[j])
                 for i,A in enumerate(cls) for x in A for j in range(3) if j!=i)
        if zero:
            nisolated+=1; continue
        nmatches+=1
        for i,j in combinations(range(3),2):
            assert sum((x,y) in E for x,y in product(cls[i],cls[j]))==2
        for rev in product((0,1),repeat=3):
            orders+=1
            local=[0,0,0]
            for i,j in combinations(range(3),2):
                if (cls[i][rev[i]],cls[j][1-rev[j]]) in E:
                    local[i]+=1; local[j]+=1
            assert local != [1,1,1]
    return {'triangle_free':ntri0,'with_empty_neighbor_group':nisolated,
            'all_pair_matchings':nmatches,'strict_order_tests':orders}

def book_census(n):
    # Monotonicity permits exactly floor(tau*n*n)+1 edges in each pair.
    target=next(k for k in range(n*n+1) if sgn((k,-n*n))>0)
    combos=[]
    for e in combinations(range(n*n),target):
        f=[0]*n; g=[0]*n
        for v in e:
            i,j=divmod(v,n); f[i]|=1<<j; g[j]|=1<<i
        combos.append((e,f,g))
    hist={}
    for a,b,c in product(combos,repeat=3): # X-Y, X-Z, Y-Z
        value=0
        for es,ff,gg in ((a[0],b[1],c[1]),(b[0],a[1],c[2]),(c[0],a[2],b[2])):
            for h in es:
                i,j=divmod(h,n); value=max(value,(ff[i]&gg[j]).bit_count())
        assert value
        hist[value]=hist.get(value,0)+1
    return {'N':n,'edge_counts':target,'graphs':len(combos)**3,
            'max_book_histogram':hist}

def type_fixture():
    # A small common YZ graph and restrictions on X's two spokes,
    # giving three distinguishable link shapes.
    E={(0,0),(0,1),(1,0),(1,2),(2,0),(2,2)}
    boxes=[({0,1},{0,1}),({0,2},{0,1,2}),({0,1,2},{0,2})]
    links=[{(i,j) for i in A for j in B}&E for A,B in boxes]
    counters=[0,0]
    for seed in ((0,1,2),(0,0,1,2)):
        source=set(product(*(links[x] for x in seed)))
        for word in set(permutations(seed)):
            mp=next(perm for perm in permutations(range(len(seed)))
                    if tuple(seed[i] for i in perm)==word)
            target=set(product(*(links[x] for x in word)))
            assert {tuple(row[i] for i in mp) for row in source}==target
            counters[0]+=1; counters[1]+=len(target)
    return {'same_type_maps':counters[0],'monomials':counters[1]}

def floor_tau(n):
    return (isqrt(5*n*n)-n)//2
def witness(n,u,k):
    names=range(n); N=n*n
    old=[{(i,j) for i,j in product(names,repeat=2) if j<u},
         {(i,j) for i,j in product(names,repeat=2) if j<u},
         {(i,j) for i,j in product(names,repeat=2) if i>=u or j>=u}]
    assert min(map(len,old))<=k
    masks=[set(sorted(S)[:k]) for S in old]
    initial=[set(S) for S in masks]
    additions=[]
    for i,S in enumerate(masks):
        d=k-len(S); s=isqrt(d-1)+1 if d else 0
        rows=range(s) if i<2 else range(s)
        cols=range(u,u+s) if i<2 else range(s)
        box=set(product(rows,cols))
        assert all(0<=x<n and 0<=y<n for x,y in box)
        assert not (box&old[i])
        extra=set(sorted(box)[:d]); assert len(extra)==d
        additions.append(extra); S.update(extra); assert len(S)==k
    def literal(S):
        return {(i,j,k) for i,j,k in product(names,repeat=3)
                if (i,j) in S[0] and (i,k) in S[1] and (j,k) in S[2]}
    assert not literal(initial)
    coeff={}
    for mode,extra in enumerate(additions):
        packet=[masks[i] if i<mode else extra if i==mode else initial[i] for i in range(3)]
        for u in literal(packet):
            coeff[u]=coeff.get(u,0)+1
    assert all(x==1 for x in coeff.values()) and set(coeff)==literal(masks)
    # Off-trace Brent positions are zero because each explicit ordered
    # rank-one term is emitted from a physical trace triple.
    return n**6,len(coeff)

def upper_fixtures():
    count=slots=terms=0
    q,n=1,2
    for j in range(3,12):
        k0=floor_tau(n*n)
        assert n*n-n*q-q*q==(-1)**(j-1)
        assert min(n*q,n*n-q*q)==k0
        if n>=5:
            for k in (k0+1,k0+min(q*q,(n-q)**2,3)):
                x,y=witness(n,q,k); count+=1;slots+=x;terms+=y
        q,n=n,q+n
    for n in (9,16,25,33,50):
        k=floor_tau(n*n)+1
        x,y=witness(n,floor_tau(n),k)
        count+=1;slots+=x;terms+=y
    return {'instances':count,'all_ordered_Brent_by_support':slots,'emitted_trace_terms':terms}

def exponents():
    for i in range(201):
        g=Fraction(i,100);t=g/2
        x=(1+g/4)**2
        if t:
            assert ((t+t+t*t)**2/(4*t*t))==x
        else:
            assert x==1
        assert x-Fraction(3,4)*(1+g)==(g-2)**2/16
    return 201

print(json.dumps({
    'template':pattern_test(),
    'two_by_two_by_two_cores':matching_core(),
    'book_census':[book_census(n) for n in (1,2,3)],
    'same_type_fixture':type_fixture(),
    'exact_upper_fixtures':upper_fixtures(),
    'shape_checks':exponents(),
}, indent=2, sort_keys=True))
