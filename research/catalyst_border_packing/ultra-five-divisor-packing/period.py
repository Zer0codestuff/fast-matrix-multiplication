#!/usr/bin/env python3
"""Verify arbitrary finite saturation period constructions with labelled slots."""
from collections import Counter
from itertools import product
import json


def data(m):
    if m<2:raise ValueError(m)
    c=m*(m+1);x=c+1;b=m*(x+1);L=b-c
    widths=[x]+[x+1]*(m-1)+[L]+[m]*m+[m+1]
    assert len(widths)==2*m+2 and sum(widths)==2*b
    return c,x,b,L,widths


def construct(m,k):
    c,x,b,L,w=data(m); bins=[]
    for base in range(0,(k//m)*m,m):
        ts=range(base,base+m)
        # One all-base-heavy bin, m-1 all-plus-heavy bins.
        all_small=[(t,j)for t in ts for j in range(m+1,2*m+1)]
        bins.append([(t,0)for t in ts]+[all_small.pop()])
        for h in range(1,m):
            bins.append([(t,h)for t in ts])
        # Fill exactly one large L with m pieces of width m+1.
        bins.append([(base,m)]+[(t,2*m+1)for t in ts])
        # The other m-1 large L's each take m+1 pieces of width m.
        for t in range(base+1,base+m):
            bins.append([(t,m)]+[all_small.pop()for _ in range(m+1)])
        assert not all_small
    leftover=[]
    for t in range((k//m)*m,k):
        bins.append([(t,h)for h in range(m)])
        bins.append([(t,m)]+[(t,j)for j in range(m+2,2*m+2)])
        leftover.append((t,m+1))
    if leftover:bins.append(leftover)
    got=Counter(pair for group in bins for pair in group)
    want=Counter(product(range(k),range(len(w))))
    assert got==want and max(sum(w[h]for t,h in g)for g in bins)<=b
    assert len(bins)==2*k+int(k%m!=0)
    if k%m==0:assert all(sum(w[h]for t,h in g)==b for g in bins)
    return w,b,bins


def full(m,k):
    widths,b,bins=construct(m,k);matches=0
    # Compare one output matrix entry at a time; spare source rows are
    # never implicit, and labels of different jobs/blocks remain distinct.
    seen=Counter()
    for parts in bins:
        owner={};start=0
        for t,h in parts:
            v=widths[h];owner.update({start+j:(t,h,j)for j in range(v)});start+=v
        for jj,(t,h,j) in owner.items():
            for ll,(s,g,l) in owner.items():
                if (t,h)!=(s,g):continue # B[jj,ll] is literally zero
                for i in range(b):
                    seen[(t,h,i,j,l)]+=1
    want=Counter((t,h,i,j,l)for t in range(k)for h,v in enumerate(widths)
                  for i,j,l in product(range(b),range(v),range(v)))
    assert want==seen and max(seen.values())==1
    return len(want)


def exhaust(m):
    c,x,b,L,w=data(m);types=[m,m+1,x,x+1,L];ws=[0,0,1,1,m]
    def walk(i,left,p):
        if i==len(types):
            if not left:yield p
            return
        for n in range(left//types[i]+1):
            yield from walk(i+1,left-n*types[i],p+[n])
    weight_tight=[];all_fill=0
    for p in walk(0,b,[]):
        all_fill+=1;weight=sum(a*d for a,d in zip(p,ws))
        assert weight<=m
        if weight==m:
            weight_tight.append(p);assert p[2]%m==0
    return dict(period=m,b=b,full_patterns=all_fill,tight_patterns=weight_tight)

def run():
    tested=0
    for m in range(2,31):
        for k in range(1,2*m+2):
            construct(m,k);tested+=1
    checks=[dict(m=m,k=k,trace_coeffs=full(m,k))for m,k in
            [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3)]]
    return dict(all_k_cost="2k + indicator(m does not divide k)",
        all_periods="m>=2",primitive="b=m*(m*m+m+2)",
        labelled_schedule_checks=tested,
        complete_small_bin_enumerations=[exhaust(m)for m in range(2,7)],
        independent_trace_checks=checks,total_trace_coefficients=sum(x["trace_coeffs"]for x in checks))
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
