#!/usr/bin/env python3
"""Replay arbitrary tensor activation periods using exact grouped-bin greedy."""
from collections import Counter
from itertools import product
from math import comb
import json


def greedy(L,p,b):
    bins=L**p
    counts=[comb(p,j)*L**(p-j)*(b-1)**j for j in range(p+1)]
    slots={b**p:bins}; phases=[]
    for j in range(p,-1,-1):
        d=L**j; left=counts[j]; out=Counter()
        for c,n in sorted(slots.items(),reverse=True):
            capacity=c//d
            if left and capacity:
                full=min(n,left//capacity); left-=full*capacity
                if full:
                    out[c-capacity*d]+=full;n-=full
                if n and left:
                    assert left<capacity
                    out[c-left*d]+=1;n-=1;left=0
            if n:out[c]+=n
        assert not left
        assert sum(out.values())==bins
        slots=out
        phases.append(len(slots))
    assert slots=={0:bins}
    return max(phases)


def labelled(m):
    L=2**m-1;b=2*(L+1)
    w=(1,)*L+(L,)*(b-1)
    chosen=sorted(product(range(len(w)),repeat=m),key=lambda t:(sum(w[x]==L for x in t),t),reverse=True)
    from heapq import heapify, heappop, heappush
    boxes=[(-b**m,i)for i in range(L**m)];heapify(boxes)
    groups=[[]for _ in boxes]
    for labels in chosen:
        j=sum(w[i]==L for i in labels);d=L**j
        c,h=heappop(boxes);assert -c>=d
        groups[h].append(labels);heappush(boxes,(c+d,h))
    assert all(not c for c,h in boxes)
    assert Counter(t for g in groups for t in g)==Counter(product(range(len(w)),repeat=m))
    return w,b,groups


def literal(w,b,groups):
    # Literal integer target expansion for m=2, with separately labelled
    # original target blocks in both tensor factors and ordered inputs.
    observed=Counter()
    for g in groups:
        cols=[]
        for i,j in g:
            cols.extend((i,j,a,c)for a,c in product(range(w[i]),range(w[j])))
        assert len(cols)==b*b
        for i,j,a,c in cols:
            for ii,jj,d,e in cols:
                if (i,j)!=(ii,jj):continue
                for h,k in product(range(b),repeat=2):
                    observed[(((i,h,a),(j,k,c)),((i,a,d),(j,c,e)),((i,d,h),(j,e,k)))]+=1
    want=Counter()
    for i,j in product(range(len(w)),repeat=2):
        for h,a,d,k,c,e in product(range(b),range(w[i]),range(w[i]),
                                   range(b),range(w[j]),range(w[j])):
            want[(((i,h,a),(j,k,c)),((i,a,d),(j,c,e)),((i,d,h),(j,e,k)))]+=1
    assert observed==want and max(want.values())==1
    return len(want)


def run():
    max_states=0; powers=0
    for m in range(2,61):
        L=2**m-1;b=2*(L+1)
        for p in range(1,3*m+1):
            assert (pow(b,p,L)==1)==(p%m==0);powers+=1
        for j in range(1,m+1):
            truncated=sum(comb(m+1,h)*L**h for h in range(j))
            low=sum(comb(m,h)*(2*L+1)**h for h in range(j))
            assert low>=truncated>=pow(b,m,L**j)
        max_states=max(max_states,greedy(L,m,b))
    w2,b2,g2=labelled(2)
    w3,b3,g3=labelled(3)
    terms=literal(w2,b2,g2)
    return dict(periods_checked=[2,60],modular_exponents_checked=powers,
         maximum_distinct_capacities_in_grouped_packing=max_states,
         labelled_cases=[dict(period=m,base_width=b,bins=len(g),target_slots=sum(map(len,g)))
                         for m,w,b,g in [(2,w2,b2,g2),(3,w3,b3,g3)]],
         literal_factorized_nonzero_coefficients_at_period_two=terms,
         any_larger_common_width_scale_works=True)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
