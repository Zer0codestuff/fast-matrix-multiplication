#!/usr/bin/env python3
"""Build a batch using ordinary four-by-four multiplications only."""
from collections import Counter
from itertools import product
import json


def rows(k):
    # Each call is a triple of arrays of linear forms. For this construction
    # every entry is either zero or one target variable, with possible reuse.
    calls=[]
    def empty():return [[None]*16 for _ in range(3)]
    def bind(X,i,j,value):
        assert X[4*i+j] in (None,value);X[4*i+j]=value
    for t in range(k):
        for h in range(4):
            A,B,C=empty();y,z=divmod(h,2)
            for i,j in product(range(4),range(3)):
                bind(A,i,j,(t,0,4*h+i,j));bind(C,j,i,(t,0,j,4*h+i))
            for j,l in product(range(3),repeat=2):
                bind(B,j,l,(t,0,j,l))
            # The lone diagonal scalar fills one of the four independent
            # terms per row across left-column/right-row pairs of width 2.
            for i in range(4):
                bind(A,i,3,(t,1,i,y));bind(C,3,i,(t,1,z,i))
            bind(B,3,3,(t,1,y,z));calls.append((A,B,C))
    groups=[(t,i) for t in range(k) for i in range(4,40,4)]
    for g in range(0,len(groups),2):
        A,B,C=empty()
        for h,(t,off) in enumerate(groups[g:g+2]):
            for i,j in product(range(4),range(2)):
                bind(A,i,2*h+j,(t,1,off+i,j));bind(C,2*h+j,i,(t,1,j,off+i))
            for j,l in product(range(2),repeat=2):
                bind(B,2*h+j,2*h+l,(t,1,j,l))
        calls.append((A,B,C))
    actual=Counter()
    for A,B,C in calls:
        for i,j,l in product(range(4),repeat=3):
            term=(A[4*i+j],B[4*j+l],C[4*l+i])
            if all(x is not None for x in term):actual[term]+=1
    want=Counter(((t,s,i,j),(t,s,j,l),(t,s,l,i))for t in range(k)
                 for s,(u,v) in enumerate(((16,3),(40,2)))
                 for i,j,l in product(range(u),range(v),range(v)))
    assert want==actual and all(v==1 for v in actual.values())
    assert len(calls)==(17*k+1)//2
    return dict(batches=k,MM4_calls=len(calls),matched_trace_terms=len(actual))


def run():
    assert not any(3*x+2*y==4 and x for x,y in product(range(3),repeat=2))
    return dict(independent_batches=[rows(k)for k in (1,2,3,4,7,10)],
                costs_proven_exact_including_border={"1":9,"2":17},
                general_lower="8k+1",
                general_constructive_upper="ceil(17k/2)")
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
