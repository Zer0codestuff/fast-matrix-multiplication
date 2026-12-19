#!/usr/bin/env python3
"""Orbit and cyclotomic-trace validation. Pure integer arithmetic for all results."""
from itertools import product
from collections import Counter
import json
def orbits(p,k):
    A=list(product(range(p),repeat=k));H=[x for x in A if x[0]==1];left=set(A);hist=Counter()
    def mul(x,y):return tuple(sum(x[i]*y[j-i] for i in range(j+1))%p for j in range(k))
    while left:
        x=min(left);Y=[mul(h,x) for h in H];orbit=set(Y)
        assert orbit<=left;left-=orbit
        st=Y.count(x);v=next((i for i,z in enumerate(x) if z),k)
        if v<k:assert st==p**v and len(orbit)==p**(k-1-v)
        else:assert st==len(H) and len(orbit)==1
        hist[(v,st,len(orbit))]+=1
    D=sum(st*d*n for (v,st,d),n in hist.items())
    sumsq=sum(st*d*d*n for (v,st,d),n in hist.items())
    assert D==(1+k*(p-1))*p**(k-1) and sumsq==len(A)*len(H)
    return dict(p=p,k=k,n=sumsq,sum_degrees=D,orbits=[dict(valuation=v,stabilizer=st,size=d,count=n) for (v,st,d),n in sorted(hist.items())])
def trace(p,a):
    M=p**a;d=M-M//p
    def tr(h):
        if h%M==0:return d
        return -M//p if h%(M//p)==0 else 0
    for i,j in product(range(d),repeat=2):
        assert M*tr(i+j)==sum(tr(i+h)*tr(j-h) for h in range(M))
    return dict(M=M,phi=d,trace_pair_checks=d*d)
if __name__=='__main__':
    print(json.dumps(dict(orbit_cases=[orbits(p,k) for p,K in [(2,8),(3,5),(5,3)] for k in range(1,K+1)],
                          trace_cases=[trace(p,a) for p,K in [(2,7),(3,4),(5,3)] for a in range(1,K+1)]),indent=2))
