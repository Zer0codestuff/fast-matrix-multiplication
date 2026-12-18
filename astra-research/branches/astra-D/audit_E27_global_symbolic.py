"""Small exact regularized orbit system for the E27 final rank-one drop."""
from pathlib import Path
from itertools import product
from functools import lru_cache as memo
from collections import defaultdict, Counter
import json,math
import sympy as sp
# The imported D audit verifies eight merge rules, and populates D's six-cut model.
import audit_E_pairmerge_symbolic as A
from audit_E_partial_C17 import S,E,D,tagify
P=E/'49x54x53_m60289_Q_global_pair_drop.json'
s=json.load(P.open())
j=1;r,b=(j+1)%3,(j+2)%3
tags=[S.decode(tagify(k)) for k,v in s['relations'][0]]
pivot=S.decode(tagify(s['pivots'][0]))
assert len(tags)==len(set(tags)) and tags.count(pivot)==1 and not S.vs(*pivot[1])
deaths=A.prior|{t['dst'] for t in A.rows}
assert not set(tags)&deaths and not set(tags)&A.B
x=sp.Symbol('m')
def f(a,r):return math.prod(a-i for i in range(r))
def visible(ax):
    F=S.row_options(ax,5)
    if ax==2:F=[q for q in F if q!=(0,2)]
    return F+list(product(range(2),range(6,13)))
@memo(None)
def c(ax,t,u,v):return A.val(ax,t,u,v)
@memo(None)
def canon(uv):
    z={};return tuple((a,k if k<6 else z.setdefault(k,6+len(z))) for a,k in uv)
@memo(None)
def shape_data(t):
    return set(S.vs(*t[1]))
@memo(None)
def nonzero_rows(t,ax):
    out=[]
    for u,v in product(visible(ax),visible((ax+1)%3)):
        x=c(ax,t,u,v)
        if x:out.append((u,v,x))
    return out
def column(t):
    a=shape_data(t);n=len(a);stab=3 if t[0]=='triangle_cube' and n==3 else 1
    O=defaultdict(lambda:S.zero)
    for u,v,x in nonzero_rows(t,r):
        for p,q,y in nonzero_rows(t,b):
            coords=(u,v,p,q)
            z=canon(coords)
            B={k for _,k in coords if k>=6}
            g=len(B);k=len(B-a);inter=len(B&a)
            assert k==g-inter
            w=S.K(f(S.m-g,n-inter))/(stab*f(7-n,k))
            O[z]+=w*x*y
    return {q:v for q,v in O.items() if v}
def cap(T,n):
    P={}
    for q in T:
        r=list(q)
        for i,v in P.items():
            a=r[i]
            if a:r=[u-a*x for u,x in zip(r,v)]
        i=next((k for k,s in enumerate(r) if s),None)
        if i is None:continue
        if i==n:raise RuntimeError('No verified rational-function extension for this support')
        z=r[i];P[i]=[x/z for x in r]
    out=[S.zero]*n
    for i,r in sorted(P.items(),reverse=True):
        out[i]=r[n]-sum((r[j]*out[j] for j in range(i+1,n)),S.zero)
    return out,len(P)
def read_all():
    T={}
    for tag in tags:
        T[tag]=column(tag);print('pair orbit column',tag,len(T[tag]),flush=True)
    F=[t for t in tags if t!=pivot];N=len(F)
    U=set().union(*(set(v) for v in T.values()))
    v,r=cap([*[tuple([T[t].get(k,S.zero) for t in F]+[-T[pivot].get(k,S.zero)]) for k in sorted(U)]],N)
    d=dict(zip(F,v));d[pivot]=S.one
    assert all(not sum((T[t].get(k,S.zero)*w for t,w in d.items()),S.zero) for k in U)
    den=set()
    for c in d.values():
        p=sp.Poly(c.denom.as_expr(),x,domain=sp.QQ).monic().as_expr()
        assert not any(i.is_Integer and i>=0 for i in sp.ground_roots(p,x))
        den.add(str(p))
    o=dict(domain='integer d>=6',formula='R(2d)-46d-15',pivot=pivot,distinct_nonzero=len([w for w in d.values() if w]),
        coefficient_orbits=len(U),system_rank=r,denominators=sorted(den),relation=[[k,str(w)] for k,w in d.items() if w])
    (D/'audit_E27_global_symbolic_result.json').write_text(json.dumps(o,indent=2)+'\n')
    print(o,flush=True)
if __name__=='__main__':read_all()
