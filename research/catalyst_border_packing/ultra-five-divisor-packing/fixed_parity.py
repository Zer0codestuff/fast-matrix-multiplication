#!/usr/bin/env python3
"""All-k parity law for ordinary 16x16 matrix-call cost."""
from itertools import product,combinations
from collections import Counter
import json


WIDTHS=(2,2,3,7,8,10)
def packing(k):
    groups=[]
    for t in range(0,k-1,2):
        groups += [[(t,0),(t,3),(t+1,3)],[(t,4),(t+1,4)],
                   [(t,5),(t,2),(t+1,2)],[(t+1,5),(t,1),(t+1,0),(t+1,1)]]
    if k%2:
        t=k-1;groups += [[(t,5),(t,2),(t,0)],[(t,4),(t,3)],[(t,1)]]
    return groups


def literal(k):
    bins=packing(k);seen=Counter()
    for parts in bins:
        A={};B={};C={};start=0
        for t,h in parts:
            v=WIDTHS[h]
            for i,j in product(range(16),range(v)):
                A[i,start+j]=(t,h,i,j);C[start+j,i]=(t,h,j,i)
            for j,l in product(range(v),repeat=2):
                B[start+j,start+l]=(t,h,j,l)
            start+=v
        assert start<=16
        for (i,j),x in A.items():
            for (jj,l),y in B.items():
                if j==jj and (l,i) in C:seen[x,y,C[l,i]]+=1
    want=Counter(((t,h,i,j),(t,h,j,l),(t,h,l,i))for t in range(k)
        for h,v in enumerate(WIDTHS) for i,j,l in product(range(16),range(v),range(v)))
    assert want==seen and max(seen.values())==1
    assert len(bins)==2*k+k%2
    return dict(k=k,calls=len(bins),separate_calls=3*k,coefficients=len(want))


def run():
    widths=(2,3,7,8,10);weight=(0,0,1,1,2)
    patterns=[p for p in product(*(range(16//v+1)for v in widths))
              if sum(a*b for a,b in zip(p,widths))==16]
    assert all(sum(a*b for a,b in zip(p,weight))<=2 for p in patterns)
    tight=[p for p in patterns if sum(a*b for a,b in zip(p,weight))==2]
    assert all(p[2]%2==0 and p[3]%2==0 for p in tight)
    assert not any(sum(WIDTHS[i]for i in subset)==16
               for n in range(7) for subset in combinations(range(6),n))
    samples=[literal(k)for k in range(1,13)]
    return dict(all_k_exact_cost="2k + (k mod 2)",primitive="MM(16,16,16)",
           per_job_widths=WIDTHS,constant_row_count=16,types=widths,weight=weight,
           complete_width_16_patterns=patterns,maximum_weight_patterns=tight,
           tested=samples,total_integer_coefficients=sum(x["coefficients"]for x in samples))
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
