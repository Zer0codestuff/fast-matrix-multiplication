#!/usr/bin/env python3
"""436-product rational 4x32 by 32x4 MM with full left-regular group action."""
from itertools import product
from collections import Counter
import json,argparse
def times(x,y):
    z=0
    while y:
        if y&1:z^=x
        x<<=1;y>>=1
    return z&7
A=tuple(range(8));H=(1,3,5,7);inv={h:next(j for j in H if times(j,h)==1) for h in H}
G=list(product(H,A))
def chi(x,b):return 1-2*((times(x,b)>>2)&1)
def dual(h,x):return times(inv[h],x)
def mkbase():
    left=set(A);cols=[];ors=[]
    while left:
        x=min(left);seen=set();reps=[]
        for t in H:
            xt=dual(t,x)
            if xt not in seen:seen.add(xt);reps.append(t)
        assert seen<=left;left-=seen;ors.append(dict(x=x,d=len(seen)))
        for h in H:
            for t in reps:
                a0=times(h,inv[t]);l=dual(h,x)
                cols.append(tuple(chi(l,b) if a==a0 else 0 for a,b in G))
    assert len(cols)==32
    assert all(sum(a*b for a,b in zip(u,v))==8*int(i==j) for i,u in enumerate(cols) for j,v in enumerate(cols))
    return cols,ors
ST=[((1,0,0,1),(1,0,0,1),(1,0,0,1)),((0,0,1,1),(1,0,0,0),(0,0,1,-1)),
    ((1,0,0,0),(0,1,0,-1),(0,1,0,1)),((0,0,0,1),(-1,0,1,0),(1,0,1,0)),
    ((1,1,0,0),(0,0,0,1),(-1,1,0,0)),((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
    ((0,1,0,-1),(0,0,1,1),(1,0,0,0))]
def seed(d):
    if d==1:
        for i,k in product(range(4),repeat=2):
            yield ([int(a==i) for a in range(4)],[int(a==k) for a in range(4)],[int(a==4*i+k) for a in range(16)])
    elif d==2:
        for ii,kk in product(range(2),repeat=2):
            for x,y,z in ST:
                yield ([int(i//2==ii)*x[2*(i%2)+j] for i,j in product(range(4),range(2))],
                       [int(k//2==kk)*y[2*j+k%2] for j,k in product(range(2),range(4))],
                       [int(i//2==ii and k//2==kk)*z[2*(i%2)+k%2] for i,k in product(range(4),repeat=2)])
    elif d==4:
        for aa,bb in product(ST,repeat=2):
            yield tuple([a[2*(i//2)+k//2]*b[2*(i%2)+k%2] for i,k in product(range(4),repeat=2)] for a,b in zip(aa,bb))
    else:raise ValueError(d)
def build():
    cols,ors=mkbase();ts=[];ofs=0
    for o in ors:
        d=o['d']
        for h in H:
            group=cols[ofs:ofs+d];ofs+=d
            for x,y,z in seed(d):
                u=tuple(sum(x[i*d+l]*group[l][j] for l in range(d)) for i,j in product(range(4),range(32)))
                v=tuple(sum(y[4*l+k]*group[l][j] for l in range(d)) for j,k in product(range(32),range(4)))
                ts.append((u,v,tuple(z)))
    assert ofs==32 and len(ts)==436
    return ors,ts
def sig(t):
    x,y,z=t;s=next(q for q in x if q);r=next(q for q in y if q)
    return (tuple(q*s for q in x),tuple(q*r for q in y),tuple(q*r*s for q in z))
def sparse(t):return [[(i,x) for i,x in enumerate(v) if x] for v in t]
def check(ts,ors):
    S=Counter(map(sig,ts));assert len(S)==len(ts)
    num=[0]*(128*128*16)
    for t in ts:
        x,y,z=sparse(t)
        for i,a in x:
            for j,b in y:
                base=(128*i+j)*16
                for l,c in z:num[base+l]+=a*b*c
    for i,j,z in product(range(128),range(128),range(16)):
        row,a=divmod(i,32);b,k=divmod(j,4)
        assert num[(128*i+j)*16+z]==8*int(a==b and z==4*row+k)
    actions=[]
    for c,d in G:
        per=[G.index((times(c,a),d^times(c,b))) for a,b in G]
        trans=[(tuple(x[32*i+per[j]] for i,j in product(range(4),range(32))),
                tuple(y[4*per[j]+k] for j,k in product(range(32),range(4))),z) for x,y,z in ts]
        assert Counter(map(sig,trans))==S
        actions.append(dict(element=[c,d],fixed=sum(sig(u)==sig(v) for u,v in zip(ts,trans))))
    height=max(abs(q) for t in ts for v in t for q in v);assert height==1
    return dict(shape=[4,32,4],products=436,common_denominator=8,height=height,equations=len(num),orbits=ors,actions=actions)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--factors',action='store_true');args=p.parse_args()
    ors,ts=build();m=check(ts,ors)
    print(json.dumps(dict(metadata=m,factors=[sparse(t) for t in ts]) if args.factors else m,separators=(',',':')))
