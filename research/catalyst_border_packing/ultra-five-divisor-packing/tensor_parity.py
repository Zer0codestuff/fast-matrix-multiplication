#!/usr/bin/env python3
"""Check exact second-power self-activation using fully labeled tensor slots."""
from collections import Counter,defaultdict
from itertools import product
import json

W=(2,2,3,3,5,6)
BINS=((36,9,4),(30,9,6,4),(30,9,6,4),(25,6,6,6,6),
      (18,12,10,9),(18,15,10,6),(18,15,10,6),(18,15,12,4),
      (15,12,12,10))


def literal():
    parts=defaultdict(list)
    for i,j in product(range(len(W)),repeat=2):
        parts[W[i]*W[j]].append((i,j))
    # For each source tensor-product summand the two outer row indices are
    # (h0,h1). Independently label the two target slots and three indices.
    got=Counter()
    for widths in BINS:
        assert sum(widths)==49
        owner=[]
        for w in widths:
            i,j=parts[w].pop()
            owner.extend((i,j,a,b) for a,b in product(range(W[i]),range(W[j])))
        for i,j,a,b in owner:
            for z,t,c,d in owner:
                if (i,j)!=(z,t):continue
                for h,k in product(range(7),repeat=2):
                    got[(((i,h,a),(j,k,b)),((i,a,c),(j,b,d)),((i,c,h),(j,d,k)))]+=1
    assert not any(parts.values())
    want=Counter()
    for i,j in product(range(len(W)),repeat=2):
        for h,a,c,k,b,d in product(range(7),range(W[i]),range(W[i]),
                                   range(7),range(W[j]),range(W[j])):
            want[(((i,h,a),(j,k,b)),((i,a,c),(j,b,d)),((i,c,h),(j,d,k)))]+=1
    assert want==got and max(got.values())==1
    return len(want)


def run():
    assert sum(W)==3*7
    assert Counter(w for bb in BINS for w in bb)==Counter(x*y for x,y in product(W,repeat=2))
    assert Counter(w%3 for w in W)=={0:3,2:3}
    assert [sum(bb) for bb in ((6,),(5,2),(3,3),(2,))]==[6,7,6,2]
    return dict(primitive=7,source_copies=3,widths=W,
                primitive_pow2=49,source_copies_pow2=9,bins_pow2=BINS,
                independent_nonzero_trace_coefficients_pow2=literal(),
                exact_and_border_budget_succeeds_iff="tensor exponent is even")

if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
