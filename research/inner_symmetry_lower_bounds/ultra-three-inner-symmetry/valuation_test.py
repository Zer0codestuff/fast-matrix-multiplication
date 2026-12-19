#!/usr/bin/env python3
"""Orbit valuations: exhaust all ternary vectors on C8/D8 and audit both dyadic examples."""
from itertools import product
from functools import reduce
from math import gcd
from collections import Counter
import json
from dihedral8_test import build as dihedral
from truncated32_test import build as trunc,G,times
def norm(x):
    first=next(v for v in x if v)
    g=reduce(gcd,x)
    if first<0:g=-g
    return tuple(a//g for a in x)
def val(x):
    if not x:return 10000
    return (abs(x)&-abs(x)).bit_length()-1
def act(t,per,m,p):
    x,y,z=t;n=len(per)
    return (norm([x[n*i+per[j]] for i in range(m) for j in range(n)]),norm([y[p*per[j]+k] for j in range(n) for k in range(p)]),norm(z))
def audit(ts,per,m,p,den):
    n=len(per[0]);by={}
    for t in ts:
        d=max(0,val(den)-sum(val(reduce(gcd,v)) for v in t));s=tuple(map(norm,t));assert s not in by;by[s]=d
    unused=set(by);hist=Counter()
    while unused:
        t=min(unused);orbit={act(t,g,m,p) for g in per};assert orbit<=unused
        ds={by[z] for z in orbit};assert len(ds)==1;d=next(iter(ds))
        x=t[0];rowval=min(val(sum(x[n*i:n*(i+1)])) for i in range(m))
        assert rowval>=max(0,val(n)-val(len(orbit)))
        unused-=orbit;hist[(len(orbit),d,rowval)]+=1
    useful=sum(c for (L,d,v),c in hist.items() if L*(2**d)>=n)
    mass=sum(L*(2**d)*c for (L,d,v),c in hist.items())
    assert useful>=m*p and mass>=m*n*p
    return dict(shape=[m,n,p],terms=len(ts),max_den_exp=max(by.values()),den_mass=mass,naive=m*n*p,qualifying_orbits=useful,rows=[dict(orbit_length=L,den_exp=d,min_rowsum_valuation=None if v==10000 else v,orbits=c) for (L,d,v),c in sorted(hist.items())])
def exhaust(per):
    n=len(per[0]);h=Counter();hits=0
    for v in product((-1,0,1),repeat=n):
        if not any(v):continue
        L=len({norm([v[j] for j in g]) for g in per})
        req=max(0,val(n)-val(L));actual=val(sum(v));assert actual>=req;hits+=int(actual==req)
        h[L]+=1
    return dict(nonzero=sum(h.values()),attains_required_valuation=hits,period_histogram=h)
if __name__=='__main__':
    gg,f,ds=dihedral();dp=[[gg.index(f(g,h)) for h in gg] for g in gg]
    cp=[[(j+k)%8 for j in range(8)] for k in range(8)]
    _,tt=trunc();tp=[[G.index((times(c,a),d^times(c,b))) for a,b in G] for c,d in G]
    print(json.dumps(dict(C8=exhaust(cp),D8=exhaust(dp),audits=[audit(ds,dp,2,2,8),audit(tt,tp,4,4,8)]),indent=2))
