#!/usr/bin/env python3
"""p-denominator obstruction to arbitrary non-diagonal constant isotopy of F757."""
from itertools import product, permutations, combinations
from collections import defaultdict
from fractions import Fraction
import sys
sys.path.insert(0,"../astra-E")
from F757_verify_width6_geometric_upper19 import X8,X11,rowmap,transpose_factor
X19=[(transpose_factor(A),C,B) for A,B,C in X11]+[(rowmap(A,{1:5,2:6,3:1}),B,rowmap(C,{1:5,2:6,3:1})) for A,B,C in X8]
def vp(x,p):
    c=0;n=x.numerator;d=x.denominator
    while n%p==0:c+=1;n//=p
    while d%p==0:c-=1;d//=p
    return c
def trace(A,B,C):
    val=defaultdict(Fraction)
    for (a,e),(b,f),(c,g) in product(A,B,C):
        a0,a1=divmod(a,10);b0,b1=divmod(b,10);c0,c1=divmod(c,10)
        if a1==b0 and b1==c1 and a0==c0:val[e,f,g]+=A[a,e]*B[b,f]*C[c,g]
    return {i:x for i,x in val.items() if x}
N=len(X19)
T={(i,j,k):trace(X19[i][0],X19[j][1],X19[k][2]) for i,j,k in product(range(N),repeat=3)}
# Type-specific p-adic isotopies can vary in Laurent parameter?
# Trace *polynomials* are invariant even under such isotopies, while scalar
# gauges with t-dependence cancel over the closed permutation network.
def tr_poly(t):
    out=defaultdict(Fraction)
    for es,v in t.items():out[sum(es)]+=v
    return {i:v for i,v in out.items() if v}
P={q:tr_poly(t) for q,t in T.items()}
def mul(a,b):
    o=defaultdict(Fraction)
    for (i,x),(j,y) in product(a.items(),b.items()):o[i+j]+=x*y
    return {i:v for i,v in o.items() if v}
for p in (2,3,5,7):
    whole=None; jet=None; both_sign=None
    for d in (1,2,3):
        for I in combinations(range(N),d):
            for J,K in product(permutations(I),repeat=2):
                tube=tuple(zip(I,J,K))
                if any(not T[q] for q in tube):continue
                if all(P[q] for q in tube):
                    v={0:Fraction(1)}
                    for q in tube:v=mul(v,P[q])
                    if v.get(0) and vp(v[0],p)<0 and whole is None:
                        whole=(tube,v[0])
                    if v:
                        a=min(v);b=max(v)
                        # If unit t-reparameterization allowed, can ignore.
                        # If t->p^h t, record opposite-sign exponents as bound.
                        negs=[(Fraction(-vp(x,p),i),i,x) for i,x in v.items() if i<0]
                        poss=[(Fraction(-vp(x,p),i),i,x) for i,x in v.items() if i>0]
                        if negs and poss and min(negs)<max(poss) and both_sign is None:
                            both_sign=(tube,min(negs),max(poss))
                if jet is None:
                    for L in product(*(T[q].items() for q in tube)):
                        E=sum(sum(x[0]) for x in L); v=Fraction(1)
                        for x,y in L:v*=y
                        if E==0 and vp(v,p)<0:jet=(tube,L,v);break
                if whole and jet:break
            if whole and jet:break
        if whole and jet:break
    print("p=%d invariant full-poly obstruction %s"%(p,whole))
    print("p=%d invariant split-exponent obstruction %s"%(p,jet))
    print("p=%d opposite-sign support obstruction %s"%(p,both_sign))

# Hitting bound: any frozen original block must avoid all bad invariant networks
# whose supports are fully frozen. Keep only invariants that are constant in t.
bad={p:set() for p in (2,3,5,7)}
for d in (1,2,3):
    for I in combinations(range(N),d):
        target=sum(1<<j for j in I)
        for J,K in product(permutations(I),repeat=2):
            tube=tuple(zip(I,J,K))
            if any(not P[q] for q in tube):continue
            val={0:Fraction(1)}
            for q in tube:val=mul(val,P[q])
            if len(val)==1 and 0 in val:
                for p in bad:
                    if vp(val[0],p)<0:bad[p].add(target)

def independent(B):
    maximal=0;good=0; masks=range(1<<N)
    singles=sum(b for b in B if b.bit_count()==1)
    B=[b for b in B if b&singles==0]
    for m in masks:
        if m&singles or m.bit_count()<=maximal:continue
        if not any(m&b==b for b in B):
            good=m;maximal=m.bit_count()
    return maximal,[i+1 for i in range(N) if good>>i&1]
for p in tuple(bad)+('all',):
    B=bad[p] if p!='all' else set.union(*bad.values())
    result=independent(B)
    print("p=%s bad supports sizes %s; max unchanged %s; changed ≥%d"%(p,[sum(b.bit_count()==d for b in B)for d in (1,2,3)],result,N-result[0]))
