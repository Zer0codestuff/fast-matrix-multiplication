#!/usr/bin/env python3
"""Replay bounded dyadic shear lift; each parameter expanded in signed powers of two."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json

def add(a,b,t=Q(1)):
    c=defaultdict(Q,a)
    for i,x in b.items():c[i]+=t*x
    return {i:x for i,x in c.items() if x}
def vec(i):return {i:Q(1)}
def expand(l):
    s=defaultdict(Q)
    for a,b,c in l:
        for i,j,k in product(a,b,c):s[i,j,k]+=a[i]*b[j]*c[k]
    return {k:x for k,x in s.items() if x}
def norm(t):
    if not all(t):return None
    scale=1; factors=[]
    for f in t:
        lead=f[min(f)];scale*=lead
        factors.append(tuple(sorted((k,v/lead) for k,v in f.items())))
    return (scale,*factors)
def bits(v):
    assert v.denominator&(v.denominator-1)==0
    return [Q((1 if v>=0 else -1)*(1<<i),v.denominator) for i in reversed(range(abs(v.numerator).bit_length())) if abs(v.numerator)>>i&1]

def run(v):
    g=len(v);d=g+1
    # Ignore p for shape; X is fixed per fixture with X v=0, X ghost=0.
    X=[{0:-v[j],j:v[0]} for j in range(1,g)]
    def canon(w):
        A=[]
        for i in range(d):
            A.append((add(vec(i),{j+d:xx[i] for j,xx in enumerate(X) if xx.get(i,0)}),
                      add(vec(i),vec(d),w[i]),vec(0)))
        return A+[(vec(i),vec(d),add(vec(i+1),vec(0),-w[i])) for i in range(d)]
    start=canon([Q(0)]*d);target=expand(start);ts=list(start);count=0;maxval=Q(1)
    def check(inp):
        nonlocal maxval
        t=[norm(a) for a in inp]
        assert None not in t and len(set(t))==len(inp) and len(inp)==2*d
        assert expand(inp)==target
        entries=[abs(x) for a in inp for f in a for x in f.values()]
        assert all(x.denominator&(x.denominator-1)==0 for x in entries)
        maxval=max(maxval,*entries)
    def shear(i,j,s,u,v,w):
        nonlocal count
        for p in bits(s):
            f,g0=list(ts[i]),list(ts[j])
            assert f[w]==g0[w]
            # The pure donor can be represented with p*g[u] and g[v]/p.
            # These are dyadic signed-unit witness factors even for tiny p.
            np=add({},g0[v],1/p)
            assert all(x.denominator&(x.denominator-1)==0 for x in np.values())
            f[u]=add(f[u],g0[u],p)
            g0[v]=add(g0[v],f[v],-p)
            ts[i],ts[j]=tuple(f),tuple(g0)
            count+=1;check(ts)
    for k,s in enumerate(v):
        shear(g,k,s,0,1,2);shear(d+g,d+k,s,0,2,1)
    assert ts[g][0]==ts[d+g][0]=={i:x for i,x in enumerate(v+[Q(1)]) if x}
    shear(g,d+g,Q(1),1,2,0)
    for k in reversed(range(g)):
        shear(g,k,-v[k],0,1,2);shear(d+g,d+k,-v[k],0,2,1)
    assert ts==canon(v+[Q(1)])
    shear(g,d+g,Q(-1),1,2,0)
    assert ts==canon(v+[Q(0)])
    return {'difference':[str(x) for x in v],'actual_unit_witness_flips':count,'maximum_displayed_factor_entry':str(maxval),
            'minimum_products':len(ts),'tensor_nonzeros':len(target)}

runs=[run([Q(x,y) for x,y in a]) for a in [[(3,8),(-5,16),(7,32)],[(57,64),(-3,4),(1,8),(3,2)],[(1,2**80),(-3,2**15),(7,16)],[(0,1),(3,2**193),(1,16),(-1023,1024)],[(0,1),(0,1),(0,1)]]]
out={'fixtures':runs,'total_literal_unit_witness_flips':sum(t['actual_unit_witness_flips'] for t in runs),'scope':'Fixture checks only the bounded dyadic shared-side lift, not the general D765 source proof.'}
Path('audit-D768-dyadic-ghost-basis.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
