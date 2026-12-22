#!/usr/bin/env python3
"""Independent Borel pair apolar (210)/(120) profiles for full <2,2,t>."""
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
import sys
# Choices for End(V)/I: packets 1=E01, 2=E00 mod I, 4=E10.
def flags(p):
    return [0,1,3,7] if p!=2 else [0,1,3,5,7]
def types(p):
    return [(u,v) for u in flags(p) for v in flags(p) if v&u==v]
def cost(c):return sum(x.bit_count() for x in c)
def basis(typ):
    out=[]
    for w,c in enumerate(typ):
        for u,f in enumerate(c):
            A0=2*u;B0=2*w
            out.append([(A0,B0),(A0+1,B0+1)])          # I
            if f&1:out.append([(A0,B0+1)])              # E01
            if f&2:out.append([(A0,B0)])                # E00
            if f&4:out.append([(A0+1,B0)])              # E10
    return out
def rank(cols,p):
    pivot={}
    for col in cols:
        col={i:a%p for i,a in col.items() if a%p}
        while col:
            k=min(col);a=col[k]
            if k not in pivot:
                iv=pow(a,-1,p)
                pivot[k]={i:v*iv%p for i,v in col.items()}
                break
            for i,b in pivot[k].items():
                v=(col.get(i,0)-a*b)%p
                if v:col[i]=v
                else:col.pop(i,None)
    return len(pivot)
def wedge(i,j):
    return (i,j,1) if i<j else (j,i,-1)
def kernel(typ,p,mode,cross=False):
    terms=basis(typ)
    cols=[]
    for t in terms:
        for i in range(4 if mode==0 else 2*len(typ)):
            col={}
            for a,b in t:
                z=(a,b)[mode]
                if z==i:continue
                if cross and i//2==z//2:continue
                x,y,s=wedge(i,z)
                key=((b,a)[mode],x,y)
                col[key]=col.get(key,0)+s
            if cross and not col:                 # only external opposite width
                assert len({b//2 for _,b in t})==1
                if i//2==t[0][1]//2:continue
            cols.append(col)
    return len(cols)-rank(cols,p)
def partitions(n,p):
    def rec(T,left,last):
        if len(T)==n:
            if not left:yield tuple(T)
            return
        for c in types(p):
            k=cost(c)
            if k>left or (last[0]&c[0],last[1]&c[1])!=c:
                continue
            if left-k>(n-len(T)-1)*k:continue
            yield from rec(T+[c],left-k,c)
    yield from rec([],n,(7,7))
for p in (2,3,5,101):
    ty=types(p)
    A={c:kernel([c],p,0) for c in ty}
    B={c:kernel([c],p,1) for c in ty}
    C={(c,d):kernel([c,d],p,1,True) for c in ty for d in ty}
    for t in range(2,int(sys.argv[1]) if len(sys.argv)>1 else 13):
        hist=Counter(); passing=[]
        for P in partitions(t,p):
            a=sum(A[c] for c in P)
            b=sum(B[c] for c in P)+sum(C[c,d] for c,d in combinations(P,2))
            if t<=4:
                assert a==kernel(P,p,0)
                assert b==kernel(P,p,1)
            hist[(a>=3*t,b>=3*t)]+=1
            if min(a,b)>=3*t:passing.append((a,b,P))
        print("p=%d t=%d shapes=%d both=%d A-only=%d B-only=%d" %
           (p,t,sum(hist.values()),hist[1,1],hist[1,0],hist[0,1]))
        if t<=8:
            for a,b,P in passing:print(" pass",a,b,P)
