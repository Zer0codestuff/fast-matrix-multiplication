#!/usr/bin/env python3
"""Exhaust cross-commuting matrix-unit supports through dimension four."""
from itertools import product
from math import isqrt
import json


def comps(D,arcs,mask):
    c=list(range(D))
    for k,(i,j) in enumerate(arcs):
        if mask>>k&1:
            a,b=c[i],c[j]
            c=[a if q==b else q for q in c]
    return len(set(c))


def exhaustive(d):
    arcs=[(i,j)for i,j in product(range(d),repeat=2)if i!=j]
    N=1<<len(arcs);bound=d*d//4+1;max_value=total=0
    forb=[sum(1<<l for l,(k,m) in enumerate(arcs) if j==k or m==i)for i,j in arcs]
    cc=[comps(d,arcs,k)for k in range(N)]
    for a in range(N):
        mask=N-1
        for k,r in enumerate(forb):
            if a>>k&1:mask&=~r
        b=mask
        while True:
            total+=1
            q=min(a.bit_count()+cc[b],b.bit_count()+cc[a])
            assert q<=bound
            max_value=max(q,max_value)
            if not b:break
            b=(b-1)&mask
    assert max_value==bound
    return dict(d=d,compatible_support_pairs=total,max_minimum_dimension=max_value)


def partition_bounds():
    # Bound over abstract category counts; this is independent of edge enumeration.
    cases=0
    for d in range(2,31):
        for a,b,x,y in product(range(d+1),repeat=4):
            z=d-a-b-x-y
            if z<0 or a>b or a+b+x+y<2:continue
            s=x+y;A=a*a+a*s+x*y;B=b*b+b*s+x*y
            if a<b:
                assert A+z+(b+s)//2<=d*d//4+1
            else:
                assert (A+B)//2+z+1<=d*d//4+1
            cases+=1
    return cases


def run():
    assert all((2*n-1)**2//4+1<n*n<=(2*n)**2//4+1 for n in range(2,500))
    assert 5*5//4+1<9<=6*6//4+1
    return dict(exhaustive=[exhaustive(d)for d in range(1,5)],
        category_inequalities=partition_bounds(),
        unbounded_family_dimensions_at_least="2*n in every mode",
        cyclic_4_example_dimensions_at_least=6)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
