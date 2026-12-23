#!/usr/bin/env python3
"""Replay the cone-cover upper on all formal ordered coefficients; additions are disjoint symbolic unions."""
import json
from itertools import product
from math import comb

def submasks(mask):
    s=mask
    while True:
        yield s
        if not s:
            return
        s=(s-1)&mask

def local_partition(k,B):
    classes=[]
    for j in range(k+1):
        a=next(a for a in range(j+1) if comb(k-a,j-a)<=B)
        rows=[i for i in range(1<<k) if i.bit_count()==j]
        cores=[i for i in range(1<<k) if i.bit_count()==a]
        left=set(rows)
        while left:
            cc,group=max(((c,tuple(i for i in sorted(left) if i&c==c))
                          for c in cores),key=lambda p:(len(p[1]),p[0]))
            assert 0<len(group)<=B
            assert len(group)*len(cores)>=len(left)*comb(j,a)
            left.difference_update(group)
            classes.append((cc,group))
    assert sorted(i for _,g in classes for i in g)==list(range(1<<k))
    return classes

def lift(L,small):
    return sum(L[i] for i in range(len(L)) if small>>i&1)

def compose(classes,sizes):
    shifts=[sum(sizes[:i]) for i in range(len(sizes))]
    for pick in product(*classes):
        c=sum(g[0]<<s for g,s in zip(pick,shifts))
        rows=[sum(x<<s for x,s in zip(r,shifts)) for r in product(*(g[1] for g in pick))]
        yield c,rows

def run(sizes,Bs):
    k=sum(sizes)
    full=(1<<k)-1
    B=1
    for b in Bs:B*=b
    classes=[local_partition(n,b) for n,b in zip(sizes,Bs)]
    expect_total=1
    for n,C in zip(sizes,classes):expect_total*=sum(1<<(n-c.bit_count()) for c,r in C)
    seen={}
    queries,adds,max_state,ng=0,0,0,0
    for core,rows in compose(classes,sizes):
        ng+=1
        assert 0<len(rows)<=B and all(core&i==core for i in rows)
        free=[1<<i for i in range(k) if not core>>i&1]
        depth=min(len(free),B.bit_length()-1)
        prefix=free[:depth]
        suffix_mask=sum(free[depth:])
        assert len(rows)<=2*(1<<depth) or depth==len(free)
        cur=[0]*len(rows)
        for U in submasks(suffix_mask):
            work=[1<<(core|U|lift(prefix,u)) for u in range(1<<depth)]
            queries+=len(work)
            max_state=max(max_state,len(rows)+len(work))
            for bit in range(depth):
                for i in range(1<<depth):
                    if i>>bit&1:continue
                    a,b=work[i],work[i|(1<<bit)]
                    assert not a&b
                    work[i]=a|b
                    adds+=1
            for j,I in enumerate(rows):
                if I&suffix_mask&~U:continue
                small=sum(1<<t for t,q in enumerate(prefix) if I&q)
                assert not cur[j]&work[small]
                cur[j]|=work[small]
                adds+=1
        for i,v in zip(rows,cur):
            assert i not in seen
            seen[i]=v
    assert queries==expect_total
    assert len(seen)==1<<k
    for i in range(1<<k):
        mask=sum(1<<(i|s) for s in submasks(full^i))
        assert seen[i]==mask
    assert max_state<=2*B and adds<= (k+2)*queries
    return {'size':k,'sizes':sizes,'local_cap':Bs,'global_groups':ng,
            'ordered_coefficients':1<<(2*k),'queries':queries,
            'real_additions_including_first_update':adds,'peak_input_and_output_state':max_state}

cases=[]
for n in range(1,8):
    for B in {1,2,min(5,1<<n),min(11,1<<n),1<<n}:
        if B<=1<<n:cases.append(((n,),(B,)))
cases += [((2,3),(2,3)),((3,4),(3,5)),((3,3,3),(2,3,4)),((2,5,2),(2,19,3)),((1,2,6),(1,4,11))]
out=[run(*case) for case in cases]
print(json.dumps({'fixtures':len(out),'ordered_coefficients':sum(x['ordered_coefficients'] for x in out),
                  'cases':out},indent=2))
