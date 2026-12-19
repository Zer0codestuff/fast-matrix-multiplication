#!/usr/bin/env python3
"""Exhaust invariant-subspace filtration inequalities over F2; replay cycle counts and actual scheme witnesses."""
import json, hashlib, math,itertools,collections
from pathlib import Path
src=Path(__file__).resolve().parent.parent/'astra-A'/'FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json'
def rref(xs):
    p={}
    for x in xs:
        while x and x.bit_length() in p:x^=p[x.bit_length()]
        if x:p[x.bit_length()]=x
    for j in sorted(p):
        for k in sorted(p):
            if k>j and (p[k]>>(j-1))&1:p[k]^=p[j]
    return tuple(p[j] for j in sorted(p))
def subspaces(n):
    for mask in range(1<<n):
        piv=[j for j in range(n) if (mask>>j)&1]
        free=[(k,i) for k,j in enumerate(piv) for i in range(j) if not ((mask>>i)&1)]
        for opts in range(1<<len(free)):
            rows=[1<<j for j in piv]
            for f,(k,i) in enumerate(free):
                if opts>>f&1:rows[k]^=1<<i
            yield tuple(rows)
def filtration(ls):
    off=[];j=0;high=0
    for s in ls:off.append(j);high|=1<<(j+s-1);j+=s
    def t(x):return (x&~high)<<1
    counts=collections.Counter()
    alln=0
    for U in subspaces(j):
        alln+=1
        if len(rref(U+tuple(t(v) for v in U)))!=len(U):continue
        total=0
        for h in range(1,max(ls)+1):
            mask=sum(1<<o for o,s in zip(off,ls) if s>=h)
            total+=len(rref([x&mask for x in U]))
        assert total<=len(U)
        counts[len(U)-total]+=1
    return dict(block_lengths=ls,all_subspaces=alln,invariant_subspaces=sum(counts.values()),gap_histogram=dict(sorted(counts.items())))
def parts(n,lo=1):
    if not n:yield ()
    for j in range(lo,n+1):
        for t in parts(n-j,j):yield (j,)+t
def blocked(n,mp):
    qs=[]
    for q in parts(n):
        d=sum((-1)**(k+1)*sum(math.gcd(*v) for v in itertools.combinations(q,k)) for k in range(1,len(q)+1))
        lb=(mp-1)*d+n
        if lb<=313:continue
        size=math.factorial(n)
        for k,h in collections.Counter(q).items():size//=k**h*math.factorial(h)
        qs.append(dict(cycles=q,minpoly_degree=d,lower_bound=lb,multiplicity=size))
    return dict(n=n,mp=mp,blocked=sum(x['multiplicity'] for x in qs),total=math.factorial(n),types=qs)
def check():
    buf=src.read_bytes()
    assert hashlib.sha256(buf).hexdigest()=='3d628b407fbbae4dc43d768b86972fe7025342fc3dbd6e45d110894dcaff4eef'
    data=json.loads(buf);out=[]
    for axis in range(3):
        a,b,c=(data['n'][(axis+j)%3] for j in range(3));u=data['uvw'[axis]];w=data['uvw'[(axis+2)%3]]
        def key(z):return tuple(j for j,x in enumerate(z) if x)
        cnt=collections.Counter(map(key,w));units={};edges={}
        for i,z in enumerate(w):
            if cnt[key(z)]!=1:continue
            for r in range(a):
                s=key(u[i][r*b:(r+1)*b])
                if len(s)==1:units.setdefault(s[0],(i,r))
                for j,k in itertools.combinations(s,2):edges.setdefault((j,k),(i,r))
        assert len(units)==b
        vertices={0};tree=[]
        while len(vertices)<b:
            e=next((x for x in edges if len(vertices&set(x))==1),None);assert e
            vertices.update(e);tree.append(dict(vertices=e,term_row=edges[e]))
        out.append(dict(shape=(a,b,c),coordinate_rows=units,diagonal_equality_tree=tree,term_indices='zero-based'))
    return out
if __name__=='__main__':
    print(json.dumps(dict(filtrations=[filtration(x) for x in ((2,1),(3,2),(3,2,1),(2,2,1,1),(4,2))],
                          permutations=[blocked(7,63),blocked(9,49)],one_sided_scalar_witness=check()),indent=2))
