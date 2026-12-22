#!/usr/bin/env python3
"""Locate residuals of exact independent cross cancellations in F857."""
from fmm_F857_width8_multi_term_cross_shift_scout import *
from math import inf
p=101;L=-3
X11t=[(transpose_factor(A),C,B) for A,B,C in X11]
X19=[tuple(mod(f,p) for f in t) for t in X11t+[(rowmap(A,{1:5,2:6,3:1}),B,rowmap(C,{1:5,2:6,3:1})) for A,B,C in X8]]
st=tuple(10*i+j for i,j in product((1,2),repeat=2))
SD=[tuple(mod(f,p) for f in t) for t in SS]
wanted={(10*i+k,10*k+j,10*i+j,0):1 for i in range(1,9)for k,j in product((1,2),repeat=2)}
Rng=Random(858)
def correct_short(T,E,order):
    cand=[]
    for i,(A,B,C) in enumerate(T):
        D=mul(B,C,p)
        d=min(e for b,c,e in D)
        for t in range(order-d,1-d):
            cand.append(((i,1,0,t),{(b,c,e+t):z for (b,c,e),z in D.items() if e+t<=0}))
    g=solver(cand,p)
    updates=[]
    for a in sorted(set(a for a,b,c,e in E)):
        r={(b,c,e):-x%p for (aa,b,c,e),x in E.items() if aa==a}
        z=g(r)
        if z is None:return
        updates.extend(((i,j,a,e),w) for (i,j,k,e),w in z)
    return update(T,updates,p)

def tangent(T,E):
    cand=[];longs=OIDS+LIDS
    for i,t in enumerate(T):
        v=list(map(val,t)); pole=-sum(v)
        if pole<=0:continue
        # A simultaneous perturbation of >= floor(pole/2)+1 on each
        # primitive factor kills all nonlinear terms at nonpositive degree.
        lo=pole//2+1
        for ell in range(3):
            support=st if ell==1 else longs
            for idx,e in product(support,range(v[ell]+lo,v[ell]+pole+1)):
                basis={};P=tuple(f if ii!=ell else {(idx,e):1}for ii,f in enumerate(t))
                for ((a,x),(b,y),(c,z)) in product(*P):
                    if x+y+z<=0:put(basis,(b,a,c,x+y+z),P[0][a,x]*P[1][b,y]*P[2][c,z],p)
                cand.append(((i,ell,idx,e),basis))
    g=solver(cand,p)
    z=g({k:(-w)%p for k,w in E.items()})
    return update(T,z,p) if z is not None else None

def hit(W,why):
    assert brent(W,p)==wanted
    with open('F858-width8_r25_p101.json','w') as f:json.dump([[[[i,e,x]for (i,e),x in f.items()]for f in t]for t in W],f)
    print('WIN',why)
    raise SystemExit
best=inf
count=0
for i,j in product(range(19),range(7)):
    A0,B0,C0=X19[i]
    e=val(B0);a=tuple(B0.get((k,e),0)for k in st)
    b=tuple(SD[j][1].get((k,0),0)for k in st)
    chart=match(a,b,p,Rng,0)
    if chart is None:continue
    Y=X19+[tuple(f for f in t)for t in isog(*chart,p)]
    A1,B1,C1=Y[19+j]
    ce=val(C0);B=shift(B0,-e);A=shift(A0,e+ce);C=shift(C0,-ce)
    g=val(A)+val(C)
    c0=gen(Y,i,19+j,0,L,p);c1=gen(Y,i,19+j,1,L,p)
    f0=solver(c0,p);f1=solver(c1,p)
    for h in range(L,g-L+1):
        R=target(B,A,shift(C1,-h),p);S=target(B,shift(A1,h),C,p)
        X=f0(R);Z=f1(S)
        if X is None or Z is None:continue
        count+=1
        Y1=update(update(Y,X,p),Z,p)
        W=getmerge(Y1,i,j,A,B,C,A1,C1,h,p)
        E=brent(W,p)
        for k,v in wanted.items():put(E,k,-v,p)
        err=len(E)
        if err<best:
            best=err
            print('best error',err,'seed',i,j,h,'share',sorted(set(k[0]for k,v in X)&set(k[0]for k,v in Z)),'coeffs',list(E.items())[:25],flush=True)
        if err==0:hit(W,('direct',i,j,h))
        if err<=12:
            G=correct_short(W,E,-5)
            if G is not None:hit(G,('short',i,j,h))
            G=tangent(W,E)
            if G is not None:hit(G,('tangent',i,j,h))
print('count',count,'best',best)
