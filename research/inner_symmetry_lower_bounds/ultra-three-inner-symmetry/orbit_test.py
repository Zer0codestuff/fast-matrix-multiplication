#!/usr/bin/env python3
"""Exhaust cyclic projective orbits of two coefficient rows over prime fields.
Compare the orbit length against independent root-multiplicity capacity.
No external packages, numerical rank tests, or lookup tables."""
from itertools import product
from collections import Counter
import json

def trim(a,p):
    a=[t%p for t in a]
    while a and not a[-1]:a.pop()
    return tuple(a)
def qr(a,b,p):
    a=list(trim(a,p));b=trim(b,p);q=[0]*max(0,(len(a)-len(b)+1))
    while len(a)>=len(b):
        k=len(a)-len(b);v=a[-1]*pow(b[-1],-1,p)%p;q[k]=v
        for j,c in enumerate(b):a[k+j]=(a[k+j]-v*c)%p
        while a and not a[-1]:a.pop()
    return trim(q,p),tuple(a)
def factor(n,p):
    orig=(-1,)+(0,)*(n-1)+(1,)
    f=trim(orig,p);fs=[];d=1
    while d*2<=len(f)-1:
        for cs in product(range(p),repeat=d):
            g=cs+(1,);e=0
            while len(f)>=len(g):
                q,r=qr(f,g,p)
                if r:break
                e+=1;f=q
            if e:fs.append((g,e))
        d+=1
    if len(f)>1:fs.append((f,1))
    assert sum((len(g)-1)*e for g,e in fs)==n
    return fs
def check(n,p):
    fs=factor(n,p)
    rows=list(product(range(p),repeat=n))
    zero=(0,)*n; maps=[];acts=[]
    for row in rows:
        mask=0
        for k,(g,e) in enumerate(fs):
            if qr(row,g,p)[1]:mask|=1<<k
        acts.append(mask)
        if row==zero:maps.append(None);continue
        j=next(j for j,v in enumerate(row) if v)
        m={}
        for L in range(1,n+1):
            rot=row[-L:]+row[:-L]
            a=rot[j]*pow(row[j],-1,p)%p
            if a and all(x%p==(a*y)%p for x,y in zip(rot,row)):m[L]=a
        maps.append(m)
    buckets={k:sum((len(g)-1)*e for s,(g,e) in enumerate(fs) if k>>s&1) for k in range(1<<len(fs))}
    ans=Counter();alls=range(len(rows))
    for i,mi in enumerate(maps):
        for j,mj in enumerate(maps):
            if i==0 and j==0:continue
            if mi is None:L=min(mj)
            elif mj is None:L=min(mi)
            else:L=next(k for k in mi if mi[k]==mj.get(k))
            active=buckets[acts[i]|acts[j]]
            assert active<=L
            ans[L-active]+=1
    return dict(field=p,n=n,irreducible_degree_multiplicities=[(len(g)-1,e) for g,e in fs],
                nonzero_row_pairs=sum(ans.values()),capacity_gap_histogram=dict(sorted(ans.items())))
if __name__=="__main__":
    print(json.dumps([check(n,p) for p,ns in [(2,(2,3,4,5,6,8)),(3,(2,3,4,5,6)),(5,(2,3))] for n in ns],indent=2))
