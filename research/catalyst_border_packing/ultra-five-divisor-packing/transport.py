#!/usr/bin/env python3
"""All-source/all-target repeated-square slice transport; standard library."""
from collections import Counter
from itertools import product,combinations_with_replacement
from functools import lru_cache
import json


def coins(n,weights):
    if not weights: return [()] if n==0 else []
    w,*rest=weights
    return [(e,)+r for e in range(n//w+1) for r in coins(n-e*w,rest)]


def transport(source,target):
    # All source/target summands are specified by (multiplicity,width).
    a,b=zip(*source); u,v=zip(*target)
    D=sum(x*y for x,y in source)-sum(x*y for x,y in target)
    if D<0:return None
    powers=[max(0,x-D) for x in a]
    active=[i for i,p in enumerate(powers) if p]
    @lru_cache(None)
    def recurse(idx,remaining):
        if idx==len(active):return ()
        i=active[idx];p=powers[i]
        for e in coins(b[i],v):
            left=tuple(t-p*j for t,j in zip(remaining,e))
            if min(left)<0:continue
            tail=recurse(idx+1,left)
            if tail is not None:return (e,)+tail
        return None
    E=recurse(0,tuple(u))
    return dict(deficit=D,positive_rows=active,powers=powers,matrix=E)


def oracle_two(source,target):
    # Independent exhaustive enumeration by *columns*, exactly saturated.
    (a,b),(c,d)=source
    (u,v),(x,y)=target
    for i in range(u//a+1):
        for j in range(x//a+1):
            if (u-a*i)%c or (x-a*j)%c:continue
            s,t=(u-a*i)//c,(x-a*j)//c
            if i*v+j*y==b and s*v+t*y==d:return ((i,j),(s,t))
    return None


def verify_construction(source,target,E):
    offsets=[0]*len(target); seen=Counter()
    for (a,b),row in zip(source,E):
        entries=[]
        for j,(count,(u,v)) in enumerate(zip(row,target)):
            for h in range(count):
                off=offsets[j];offsets[j]+=a
                entries.extend((j,off,k) for k in range(v))
        assert len(entries)==b
        for i,k,l in product(range(a),range(b),range(b)):
            j,off,x=entries[k];t,other,y=entries[l]
            if j!=t or off!=other:continue
            r=off+i
            seen[((j,r,x),(j,x,y),(j,y,r))]+=1
    want=Counter(((j,i,k),(j,k,l),(j,l,i)) for j,(u,v) in enumerate(target)
                 for i,k,l in product(range(u),range(v),range(v)))
    assert seen==want and offsets==[u for u,v in target]
    return len(want)


def run():
    source=[(2,5),(3,2)];negative=[(2,2),(4,3)]
    fail=transport(source,negative);assert fail["matrix"] is None
    # Positive coupling across every source and every target.
    src=[(2,5),(3,7)];dst=[(8,2),(5,3)]
    sol=transport(src,dst);assert sol["matrix"]==((1,1),(2,1))
    direct=verify_construction(src,dst,sol["matrix"])
    groups={}
    for pair in combinations_with_replacement(product(range(1,5),range(1,6)),2):
        groups.setdefault(sum(x*y for x,y in pair),[]).append(pair)
    feasible=blocked=term_count=0;single_marginals_pass_but_blocked=0
    for ss in groups.values():
        for S in ss:
            for T in ss:
                if sum(y*y for x,y in T)>sum(y*y for x,y in S):continue
                C=transport(S,T)["matrix"]; B=oracle_two(S,T)
                assert (C is None)==(B is None)
                if C is None:
                    blocked+=1
                    if all(coins(b,[v for u,v in T]) for a,b in S) and all(
                        coins(u,[a for a,b in S]) for u,v in T):
                        single_marginals_pass_but_blocked+=1
                else:
                    feasible+=1;term_count+=verify_construction(S,T,C)
                    if sum(y*y for x,y in T)==sum(y*y for x,y in S):
                        assert sorted(S)==sorted(T)
    return dict(positive=dict(source=src,target=dst,certificate=sol,matched_trace_terms=direct),
                negative=dict(source=source,target=negative,certificate=fail),
                small_scan=dict(feasible=feasible,blocked=blocked,
                   blocked_despite_individual_coin_tests=single_marginals_pass_but_blocked,
                   exact_trace_monomials_checked=term_count))
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
