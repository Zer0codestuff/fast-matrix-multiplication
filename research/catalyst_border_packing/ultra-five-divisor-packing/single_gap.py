#!/usr/bin/env python3
"""Literal coefficient replay for batching a SINGLE ordinary rectangular format."""
from itertools import product
from collections import Counter
import json


def replay(q,k,shared=False):
    b=4*q+2;u=(2*q+1)**2;g=4
    ops=[k*u] if shared else [u]*k
    # Deliberately independent input and output labels for independent jobs.
    slots=[(t,off, min(b,n-off)) for t,n in enumerate(ops) for off in range(0,n,b)]
    observed=Counter()
    for start in range(0,len(slots),q):
        A={};B={};C={}
        for h,(t,off,n) in enumerate(slots[start:start+q]):
            for i,j in product(range(n),range(g)):
                A[i,g*h+j]=(t,off+i,j)
                C[g*h+j,i]=(t,j,off+i)
            for j,l in product(range(g),repeat=2):
                B[g*h+j,g*h+l]=(t,j,l)
        for (i,j),x in A.items():
            for (jj,l),y in B.items():
                if j==jj and (l,i) in C:observed[x,y,C[l,i]]+=1
    want=Counter(((t,i,j),(t,j,l),(t,l,i))for t,n in enumerate(ops)
                 for i,j,l in product(range(n),range(g),range(g)))
    assert want==observed and max(observed.values())==1
    calls=(len(slots)+q-1)//q
    assert b*b==4*u and b%4==2
    assert calls==k+(k+(2*q if shared else q)-1)//(2*q if shared else q)
    return dict(q=q,b=b,width=4,base_job_rows=u,k=k,shared=shared,calls=calls,
                coefficient_count=len(observed))


def run():
    separate=[];shared=[]
    for q in range(1,7):
        for k in range(1,q+1):
            z=replay(q,k);assert z["calls"]==k+1;separate.append(z)
        for k in range(1,2*q+1):
            z=replay(q,k,True);assert z["calls"]==k+1;shared.append(z)
    return dict(independent_cases=len(separate),shared_cases=len(shared),
                nonzero_trace_coefficients=sum(x["coefficient_count"]for x in separate+shared),
                independent_example=replay(4,4),shared_example=replay(4,8,True),
                largest_independent=separate[-1])
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
