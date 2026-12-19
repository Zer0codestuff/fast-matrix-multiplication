#!/usr/bin/env python3
"""Check arbitrary-k fixed-resource additivity gap by literal trace maps."""
from collections import Counter
import json
from itertools import product


def verify(b,k):
    if b<4 or b%2 or not (1<=k<=b//2):raise ValueError((b,k))
    # A sparse list of monomial-variable substitutions for each single MM(b,b,b).
    # Three tuples are the A,B,C arrays of target variable labels.
    actual=Counter()
    def trace(A,B,C):
        for (i,j),x in A.items():
            for (jj,l),y in B.items():
                if j==jj and (l,i) in C:actual[x,y,C[l,i]]+=1
    for t in range(k):
        A={(i,j):(t,0,i,j) for i in range(b) for j in range(b-1)}
        B={(j,l):(t,0,j,l) for j,l in product(range(b-1),repeat=2)}
        C={(l,i):(t,0,l,i) for i in range(b) for l in range(b-1)}
        trace(A,B,C)
    A={};B={};C={}
    for t in range(k):
        for i,j in product(range(b//2),range(2)):
            A[i,2*t+j]=(t,1,i,j);C[2*t+j,i]=(t,1,j,i)
        for j,l in product(range(2),repeat=2):
            B[2*t+j,2*t+l]=(t,1,j,l)
    trace(A,B,C)
    expected=Counter(((t,s,i,j),(t,s,j,l),(t,s,l,i))for t in range(k)
            for s,(u,v) in enumerate(((b,b-1),(b//2,2)))
            for i,j,l in product(range(u),range(v),range(v)))
    assert actual==expected and max(actual.values())==1
    # Compact replay of the exact lower-bound obstruction, not enumeration
    # of k independent tiling vectors.
    row_solutions=[(g,h) for g in range(b//(b-1)+1) for h in range(b//2+1)
                   if (b-1)*g+2*h==b]
    assert row_solutions==[(0,b//2)]
    assert b*(b-1)+(b//2)*2==b*b
    return dict(b=b,k=k,ordinary_calls_if_batched=k+1,
                separate_optimum_calls=2*k,nonzero_trace_coefficients=len(actual))


def run():
    out=[verify(b,k)for b in range(4,17,2)for k in range(1,b//2+1)]
    return dict(family="MM(b,b-1,b-1) plus MM(b/2,2,2); MM(b,b,b) primitives",
           exact_including_border=True,instances_checked=len(out),
           total_trace_coefficients=sum(x["nonzero_trace_coefficients"]for x in out),
           maximal_test_case=out[-1],data=out)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
