#!/usr/bin/env python3
from fractions import Fraction as F
import json
from collections import Counter
from itertools import product
from functools import lru_cache
from math import comb
from random import Random
def pw(e):return F(1<<e) if e>=0 else F(1,1<<(-e))
def rn(x,p):
    x=F(x)
    if not x:return x
    sig=1 if x>0 else -1;x=abs(x)
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<pw(e):e-=1
    step=pw(e-p+1);q=x/step;a,b=divmod(q.numerator,q.denominator)
    return sig*step*(a+(2*b>q.denominator or (2*b==q.denominator and a%2)))
C=Counter()
INF='positive_infinity'
def add(a,b,p,emax=15):
    if a==INF or b==INF:
        assert a==INF or a>=0 or isinstance(a,F)
        return INF
    z=rn(a+b,p)
    if z>=pw(emax+1):return INF
    assert z>-pw(emax+1)
    return z
def local(p,v):
    m=1<<(p-1);u=pw(-p-1);T=2*m*u
    A=8*m*u;z=rn(A+8*u*v-A,p)
    c=T-u;d=m*u-u
    w=rn(z+c,p);q=rn(z+d,p)
    out=rn(w-q,p)
    assert out==(m+v)*u
    for a in (A,A+8*u,z,c,d,w,q,out):
        if a:assert u/4<=abs(a)<=3 and rn(a,p)==a
    C['three_layer_reset_cases']+=1
    return out
def chain(p,s,word,emax=15):
    u=pw(-p-1);T=2**p*u
    F0=(-2*u,-T,T,2*u);G=(u,T,-T)
    s=add(s,-u,p,emax)
    for bits in word:
        for v in bits:
            if v:
                for a in F0:s=add(s,a,p,emax);C['latch_additions']+=1
        for a in G:s=add(s,a,p,emax);C['latch_additions']+=1
    return add(s,u,p,emax)
for p in range(8,114):
    for v in (0,1):local(p,v)
    u=pw(-p-1)
    for bits in product(range(2),repeat=4):
        for t in (0,1,2,3,7,128,10000,INF):
            s=INF if t==INF else rn(t*u,p)
            z=chain(p,s,[bits,bits[::-1]])
            if t==0:assert z==(not any(bits))*u
            else:assert z==INF or z>=u
            if t in (0,1):assert z!=INF and z in (0,u)
            C['path_state_cases']+=1
    for emax in (15,127):
        z=rn(pw(emax+1)-pw(emax-p+1),p)
        for bits in ((0,0),(1,1)):assert chain(p,z,[bits],emax)==INF or chain(p,z,[bits],emax)>=u
@lru_cache(None)
def trees(n):
    if n==1:return (None,)
    return tuple((a,b) for k in range(1,n) for a in trees(k) for b in trees(n-k))
@lru_cache(None)
def stats(T):
    if T is None:return 0,0,1
    h,r,n=stats(T[0]);j,s,l=stats(T[1])
    return max(h,j)+1,max(r,s)+(r==s),n+l
def minor(T,r):
    if r==0:return None
    a,b=T
    if stats(a)[1]>=r:return minor(a,r)
    if stats(b)[1]>=r:return minor(b,r)
    assert stats(a)[1]>=r-1 and stats(b)[1]>=r-1
    return minor(a,r-1),minor(b,r-1)
for n in range(1,11):
    for T in trees(n):
        h,r,k=stats(T);assert k==n and k<=sum(comb(h,i) for i in range(r+1))
        M=minor(T,r);assert stats(M)==(r,r,1<<r)
        C['shape_bound_and_minor_cases']+=1
for d in range(1,31):
    C0=4*d+3
    for n in range(1,51):
        for r in range(1,n):
            q=2*r-1;z=4*n*C0-2*r
            # sum floor((H-2)/C0)_+ >= (sum H)/C0 - q(1+2/C0)
            assert F(z,C0)-q*(1+F(2,C0))>=n
            C['core_capacity_cases']+=1
rng=Random(882801)
for p in (8,11,24,53,113):
    u=pw(-p-1)
    for _ in range(1000):
        active=[rng.randrange(2) for _ in range(15)];flags=[z*u for z in active[:8]]
        expected=any(active[:8]);unique=sum(active)<=1
        # irregular core with two child flags, a local chain of candidates, repeat.
        k=8
        while len(flags)>1:
            i=rng.randrange(len(flags)-1);s=add(flags.pop(i),flags.pop(i),p)
            if k<len(active):
                yes=active[k];k+=1;expected=expected or yes
                s=chain(p,s,[(0,0,0) if yes else (1,0,0)])
            flags.insert(i,s)
            if unique:assert set(flags)<={0,u}
        assert (flags[0]!=0)==expected
        C['irregular_core_flags']+=1
print(json.dumps(dict(sorted(C.items())),indent=2))
