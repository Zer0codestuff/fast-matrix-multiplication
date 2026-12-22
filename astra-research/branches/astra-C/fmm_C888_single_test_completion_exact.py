"""Exact small formal Shitov one-test matrices; checks known rank-four starts."""
from itertools import product
from collections import defaultdict

def neg(x):return tuple(-y for y in x)
def dot(a,b):
    v=[0]*5
    for g,h in zip(a,b):
        for i,j in product(range(3),repeat=2):v[i+j]+=g[i]*h[j]
    return tuple(v)
def ev(f,t):return sum(u*t**j for j,u in enumerate(f))
def check(c):
    F=(c,0,1)
    o=(0,0,0); one=(1,0,0); x=(0,1,0)
    sg={o,one,x,(0,0,1),(c,0,0),F}
    sg|={neg(g) for g in sg}
    H=[v for v in product(sorted(sg),repeat=3) if one in v or neg(one) in v]
    trow=(o,o,one); tcol=(one,o,F); assert trow in H and tcol in H
    stars=specified=0
    for a,b in product(H,repeat=2):
        d=dot(a,b)
        w0=d[0]       # rank-three Gram at all zero
        designated=(a,b)==(trow,tcol)
        w4=w0-c*designated
        if designated:
            assert d==F+(0,0) and w4==0 and w0!=0
            specified+=1
        elif any(d[1:]):
            stars+=1
        else:
            assert w4==d[0]
            specified+=1
        if c==-1 and (designated or not any(d[1:])):
            assert ev(d,1)==(0 if designated else d[0])
    print("f=x²%+d"%c,"labels",len(H),"stars",stars,"specified",specified,"known tape length",stars+4)
for c in (-1,-2,3):check(c)
