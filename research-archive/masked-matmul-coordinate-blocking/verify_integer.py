#!/usr/bin/env python3
"""Independent exact mechanics: signed permutation determinants, Laurent synthetic division, five-product identity."""
from collections import Counter
from itertools import permutations, product, combinations
from random import Random


def clean(a): return {k:v for k,v in a.items() if v}


def mul(a,b):
    z=Counter()
    for i,x in a.items():
        for j,y in b.items(): z[i+j]+=x*y
    return clean(z)


def trim(a, cap): return {k:v for k,v in a.items() if k<=cap}


def inversion(a, cap):
    lo=min(a); c=a[lo]; assert abs(c)==1
    p={i-lo:z for i,z in a.items()}
    q={0:c}
    for i in range(1,cap+lo+1):
        q[i]=-c*sum(z*q.get(i-j,0) for j,z in p.items() if j)
    return clean({j-lo:z for j,z in q.items()})


def minor_pow(nodes):
    r=Counter(); n=len(nodes)
    for order in permutations(range(n)):
        sign=(-1)**sum(order[i]>order[j] for i,j in combinations(range(n),2))
        r[sum(i*nodes[j] for i,j in enumerate(order))]+=sign
    return clean(r)


def polydown(poly,x,z):
    out=[{} for _ in range(len(poly)+1)]
    for j,c in enumerate(poly):
        for k,v in c.items():
            out[j][k+x]=out[j].get(k+x,0)+z*v
            out[j+1][k]=out[j+1].get(k,0)+v
    return [clean(v) for v in out]


def lagrange_nodes(nodes,precision):
    size=len(nodes); checks=0
    for i,u in enumerate(nodes):
        numer=[{0:1}]
        denom={0:1}
        for j,v in enumerate(nodes):
            if i==j: continue
            numer=polydown(numer,v,-1)
            denom=mul(denom,{u:1,v:-1})
        inverse=inversion(denom,precision)
        ds=mul(denom,inverse)
        assert trim(ds,precision+min(denom))=={0:1}
        for j,v in enumerate(nodes):
            directly=Counter()
            for k,coeff in enumerate(numer):
                for e,x in coeff.items(): directly[e+k*v]+=x
            assert clean(directly)==(denom if j==i else {})
            vals=Counter()
            for k,coeff in enumerate(numer):
                for e,x in mul(coeff,inverse).items(): vals[e+k*v]+=x
            assert trim(clean(vals),precision)==({0:1} if i==j else {})
            checks+=1
    return checks


def sch():
    F=[(((0,0,1),(1,2,1)),((2,0,1),(0,2,1)),((0,0,1),)),
       (((0,0,1),(2,2,1)),((3,0,1),),((0,0,1),(2,1,-1))),
       (((0,0,1),(3,2,1)),((2,0,1),(1,1,-1)),((1,0,1),)),
       (((0,0,1),(4,2,1)),((3,0,1),(1,1,1)),((1,0,1),(2,1,1))),
       (((0,0,-1),),((2,0,1),(3,0,1)),((0,0,1),(1,0,1)))]
    q=Counter()
    for a,b,c in F:
        for ((i,p,u),(j,k,v),(r,n,w)) in product(a,b,c):q[(p+k+n,i,j,r)]+=u*v*w
    assert {key:v for key,v in clean(q).items() if key[0]<=2}=={
       (2,0,0,0):1,(2,1,2,0):1,(2,2,3,0):1,(2,3,2,1):1,(2,4,3,1):1,(2,0,1,2):1}
    return len(clean(q))


rng=Random(2244); count=0
for n in range(1,8):
    for _ in range(22):
        nodes=sorted(rng.sample(range(1,28),n))
        d=minor_pow(nodes)
        expected={0:1}
        for a,b in combinations(nodes,2):expected=mul(expected,{a:-1,b:1})
        assert d==expected and abs(d[min(d)])==1
        count+=lagrange_nodes(nodes,12)
print('154 exact Vandermonde determinant expansions; Laurent interpolation coordinates',count)
print('Schonhage exact integer coefficient support',sch())
