#!/usr/bin/env python3
"""Independent exact check of the cubic multiplicative isolator of F279 §4."""
from functools import lru_cache
from itertools import product
from random import Random
import json

ZERO=(0,0,0)
ONE=(1,0,0)
# pi^3 - 7 pi^2 + 14 pi - 7; v7(pi)=1/3 (Eisenstein).
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def mul(x,y):
    a=[0]*5
    for i,j in product(range(3),repeat=2): a[i+j]+=x[i]*y[j]
    for i in [4,3]:
        a[i-1]+=7*a[i]
        a[i-2]-=14*a[i]
        a[i-3]+=7*a[i]
    return tuple(a[:3])
def vp(n):
    assert n
    z=0
    while n%7==0:n//=7;z+=1
    return z
def v3(x):
    return min((3*vp(c)+i for i,c in enumerate(x) if c),default=1000000)
def f(x):
    # f_d(x)=x^3-x^2-2x+1.
    x2=mul(x,x); x3=mul(x2,x)
    return sub(sub(x3,x2),sub(tuple(2*y for y in x),ONE))
roots=((-2,1,0),(-2,4,-1),(5,-5,1))
assert all(f(x)==ZERO for x in roots)
assert [v3(sub(x,y)) for x in roots for y in roots if x!=y]==[1]*6

def orbit(ws):
    return tuple(tuple((a+t)%3 for a in ((0,)+w)) for w in ws for t in range(3))
def filter_min(ys,h):
    ys=tuple(ys); path=[]; alive=ys
    def select(j,chosen):
        nonlocal alive
        rejects=sorted(set(w[j] for w in alive)-{chosen})
        path.extend((j,a) for a in rejects)
        alive=tuple(w for w in alive if w[j]==chosen)
    select(0,0)
    branchprod=1
    while len(alive)>1:
        j=next(j for j in range(1,h) if len({w[j] for w in alive})>1)
        vals=sorted(set(w[j] for w in alive))
        chosen=min(vals,key=lambda a:sum(w[j]==a for w in alive))
        branchprod*=len(vals); select(j,chosen)
    assert branchprod<=len(ys)//3
    for y in ys:
        v=ONE
        for j,a in path: v=mul(v,sub(roots[y[j]],roots[a]))
        assert (v!=ZERO)==(y==alive[0])
        if v!=ZERO: assert v3(v)==len(path)
    return len(path)

@lru_cache(None)
def L(q):
    ans=0;a=0
    while 2**a<=q:
        b=0
        while 2**a*3**b<=q:
            ans=max(ans,a+2*b)
            b+=1
        a+=1
    return ans
rng=Random(785)
cases=0;point_checks=0;by_size={}
for h in range(1,6):
    w=list(product(range(3),repeat=h-1))
    if h<=3:
        samples=[tuple(x for j,x in enumerate(w) if mask>>j&1) for mask in range(1,2**len(w))]
    else:
        samples=[w[:3**k] for k in range(h)]+[rng.sample(w,rng.randrange(1,len(w)+1)) for _ in range(180)]
    for ws in samples:
        ys=orbit(ws)
        cost=filter_min(ys,h)
        assert cost<=2+L(len(ws))
        cases+=1;point_checks+=len(ys)
        by_size[h]=by_size.get(h,0)+1
# Check the algebraic inversion and both roundings without floating point.
bound_cases=0
for h in range(1,10):
    s=3**(h-1)
    for Delta in range(1,s+1):
        first=(2*(h-1)-L(s//Delta)+2)//3
        assert first>=0 and 3**(3*first)>=Delta**2
        if 2*Delta>s: assert first==(2*(h-1)+2)//3
        bound_cases+=1
report=dict(valuation_convention='v3 = 3*v7, Eisenstein ring arithmetic over Z',
            orbit_sets=cases, sets_by_h=by_size,exact_valuation_or_zero_checks=point_checks,
            integer_rank_depth_implications=bound_cases)
with open('audit-D785-F279-cubic-packets.json','w') as f0:json.dump(report,f0,indent=2);f0.write('\n')
print(report)
