#!/usr/bin/env python3
"""Replay unit integral D754 lifts of nonprimitive signed column differences."""
from collections import defaultdict
from functools import reduce
from itertools import product
from math import gcd
from pathlib import Path
import json

def add(a,b,t=1):
    c=defaultdict(int,a)
    for i,x in b.items():c[i]+=t*x
    return {i:x for i,x in c.items() if x}
def vec(i):return {i:1}
def neg(a):return {i:-v for i,v in a.items()}
def expand(l):
    s=defaultdict(int)
    for a,b,c in l:
        for i,j,k in product(a,b,c):s[i,j,k]+=a[i]*b[j]*c[k]
    return {k:x for k,x in s.items() if x}
def norm(t):
    from fractions import Fraction
    if not all(t):return None
    scale=1; factors=[]
    for f in t:
        lead=f[min(f)];scale*=lead
        factors.append(tuple(sorted((k,Fraction(v,lead)) for k,v in f.items())))
    return (scale,*factors)

def column_G_program(p):
    z=list(p);ops=[]
    for j in range(1,len(z)):
        while z[j]:
            q=z[0]//z[j]
            sign=-1 if q>0 else 1
            for _ in range(abs(q)):
                z[0]+=sign*z[j];ops.append(('add',j,0,-sign))
            z[0],z[j]=z[j],z[0];ops.append(('swap',0,j,0))
    if z[0]==-1:
        z[0]=1;ops.append(('sign',0,0,0))
    assert z==[1]+[0]*(len(p)-1)
    return ops

def run(v):
    d=len(v); scale=reduce(gcd,v)
    p=[k//scale for k in v]
    if not any(p):raise ValueError(v)
    # The d-1 rows pair p_0 and p_j, so the signed primitive p is in their kernel.
    X=[{0:-p[j],j:p[0]} for j in range(1,d)]
    def canon(w):
        A=[]
        for i in range(d):
            A.append((add(vec(i),{j+d:xx[i] for j,xx in enumerate(X) if xx.get(i,0)}),
                      add(vec(i),{d:1},w[i]),vec(0)))
        return A+[(vec(i),vec(d),add(vec(i+1),vec(0),-w[i])) for i in range(d)]
    start=canon([0]*d);target=expand(start);ts=list(start);count=0
    def check():
        t=[norm(a) for a in ts]
        assert None not in t and len(set(t))==len(ts) and len(ts)==2*d
        assert expand(ts)==target
    def shear(i,j,s,u,v,w):
        nonlocal count
        f,g=list(ts[i]),list(ts[j])
        assert f[w]==g[w] and abs(s)==1
        f[u]=add(f[u],g[u],s)
        g[v]=add(g[v],f[v],-s)
        ts[i],ts[j]=tuple(f),tuple(g)
        count+=1;check()
    def apply(op,inverse=False):
        kind,i,j,s=op
        if kind=='add':
            for offset,other,common in ((0,1,2),(d,2,1)):
                shear(i+offset,j+offset,-s if inverse else s,0,other,common)
        if kind=='swap':
            for offset in (0,d):ts[offset+i],ts[offset+j]=ts[offset+j],ts[offset+i]
        if kind=='sign':
            for offset,other in ((0,1),(d,2)):
                f=list(ts[offset+i]);f[0]=neg(f[0]);f[other]=neg(f[other]);ts[offset+i]=tuple(f)
        check()
    ops=column_G_program(p)
    for op in ops:apply(op)
    assert ts[0][0]==ts[d][0]=={i:x for i,x in enumerate(p) if x}
    for _ in range(scale):shear(0,d,1,1,2,0)
    for op in reversed(ops):apply(op,True)
    assert ts==canon(v)
    return {'difference':v,'gcd':scale,'minimum_products':len(ts),'actual_unit_flips':count,'basis_operations_one_direction':len(ops),'tensor_nonzeros':len(target)}

runs=[run(v) for v in ([6,12,-18,0],[0,-25,15,10],[14,-21,35],[0,-13],[57,66,-123,15,0],[-100,0,75,-50])]
out={'fixtures':runs,'total_literal_unit_flips':sum(t['actual_unit_flips'] for t in runs),'scope':'Supports general primitive-direction Euclidean lift with integral factors; not a replay of the unbounded machine.'}
Path('audit-D766-primitive-integer-lift.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
