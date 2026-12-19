#!/usr/bin/env python3
"""Exhaust exact stabilizer incidence in small phase groups."""
from itertools import product
from collections import Counter
import json
from character_subgroups_test import subs
def check(l,n):
    d0=n-1
    E=[(0,)*d0]+[tuple(int(j==i) for j in range(d0)) for i in range(d0)]
    P=[tuple((a-b)%l for a,b in zip(u,v)) for u in E for v in E]
    T=[(n*i+j,n*j+k,n*k+i) for i,j,k in product(range(n),repeat=3)]
    A=[(n*i+j,n*j+k,n*k+i) for i,j,k in product(range(n),repeat=3) if len({i,j,k})==3]
    counts=Counter();Mx={};Mxall={}
    for D in subs(l,d0):
        C=[min(tuple((x+t)%l for x,t in zip(u,v)) for v in D) for u in P]
        s=lambda t:tuple(C[i] for i in t)
        a=max(Counter(map(s,A)).values())
        crt={tuple(P[i] for i in t):s(t) for t in T}
        allmax=max(Counter(crt.values()).values())
        L=len(D);assert a<=L
        if l>=7:assert allmax<=L
        counts[L]+=1;Mx[L]=max(a,Mx.get(L,0));Mxall[L]=max(allmax,Mxall.get(L,0))
    return dict(order=l,n=n,subgroups=sum(counts.values()),max_distinct=Mx,max_all_charts=Mxall)
if __name__=='__main__':print(json.dumps([check(l,n) for l,n in ((3,3),(3,4),(3,5),(3,6),(5,3),(5,4),(5,5),(7,3),(7,4),(7,5))],indent=2))
