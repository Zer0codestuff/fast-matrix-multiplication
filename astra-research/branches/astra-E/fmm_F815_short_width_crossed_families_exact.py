#!/usr/bin/env python3
"""Parametric, coefficientwise exact crossed companion uppers for widths 4–7."""
from F761_integral_corner_scout import X13
from F757_verify_width6_geometric_upper19 import X11,X8,transpose_factor,rowmap
from itertools import product
from pathlib import Path
from collections import defaultdict
from fractions import Fraction
import json

def add(A,i,e,x):
    if x:A[i,e]=A.get((i,e),0)+x

def reflect(A,axis):
    if axis==0:return {(10*(i//10)+3-i%10,e):v for (i,e),v in A.items()}
    return {(10*(3-i//10)+i%10,e):v for (i,e),v in A.items()}

def shift(A,e):
    return {(i,z+e):x for (i,z),x in A.items()}

def compose(X,Y,rows,reverse):
    return X+[(rowmap(reflect(A,0) if reverse else A,rows),
      reflect(B,1) if reverse else B,rowmap(C,rows)) for A,B,C in Y]

def source(t,p):
    X11t=[(transpose_factor(A),C,B) for A,B,C in X11]
    x8=X8
    if p==7 and t in (6,7):
        z=json.loads(Path('../astra-C/C-FMM-994-width6-border19-F7.json').read_text())
        T=[tuple({(i,e):v for i,e,v in F} for F in q) for q in z['terms']]
        if t==6:return T,[(7,3,22),(8,4,12),(18,5,12)]
        X11t=T[:11]
    if t==4:return X13,[(5,1,12),(7,3,12)]
    if t==5:return compose(x8,x8,{1:4,2:5,3:3},True),[(7,1,12),(15,4,22)]
    if t==6:return compose(X11t,x8,{1:5,2:6,3:1},False),[(7,3,22),(8,4,12),(18,5,12)]
    if t==7:return compose(X11t,X11t,{1:1,2:5,3:6,4:7},True),[(7,3,22),(8,4,12),(18,6,12),(19,7,22)]
    raise ValueError(t)

def reduce(x,p):
    x=Fraction(x)
    return x if not p else x.numerator*pow(x.denominator,-1,p)%p

def addcross(t,p,arms):
    """arms = (site index,lambda,a1,a2) per new input/output pair.
    Short a_j=a1*x_row,1+a2*x_row,2. Old crossed part is lambda*x_row,2*c_(width,1).
    """
    base,sites=source(t,p)
    T=[[{(i,e):reduce(x,p) for (i,e),x in F.items() if reduce(x,p)} for F in term] for term in base]
    uids={k:(ix,w,k0) for k,(ix,w,k0) in enumerate(sites)}
    axes={}
    for k,(ix,w,k0) in uids.items():
        A,B,C=T[ix]
        eB=min(e for i,e in B);eC=min(e for i,e in C)
        T[ix]=[shift(A,eB+eC),shift(B,-eB),shift(C,-eC)]
        B,C=T[ix][1:]
        bh={i:v for (i,e),v in B.items()if e==0}
        ch={i:v for (i,e),v in C.items()if e==0}
        assert set(bh)=={k0} and set(ch)=={10*w+1}, (t,p,k,ix,w,k0,bh,ch)
        axes[k]=(ix,w,k0,reduce(bh[k0]*ch[10*w+1],p))
    # Existing uses two-digit indices. For new indices rows≥10,
    # 10*w+j remains a unique injection and no formula reads digit widths of these.
    expected={(10*w+i,10*i+j,10*w+j,0):1 for w in range(1,t+1)
              for i,j in product((1,2),repeat=2)}
    for j,(k,lam,x,y) in enumerate(arms):
        ix,w,k0,beta=axes[k]
        v=10*(t+j+1)+1; row=k0//10
        x,y,lam=reduce(x,p),reduce(y,p),reduce(lam,p)
        assert x or y
        add(T[ix][0],v,0,reduce(Fraction(lam,beta),p))
        T.append([{(v,0):1},{(10*row+h,0):z for h,z in ((1,x),(2,y)) if z},{(v,0):1}])
        if lam:expected[v,k0,10*w+1,0]=lam
        if x:expected[v,10*row+1,v,0]=x
        if y:expected[v,10*row+2,v,0]=y
    return T,expected

def verify(t,p,arms):
    T,expected=addcross(t,p,arms)
    tot=defaultdict(Fraction);raw=rawneg=0
    for A,B,C in T:
        for (i,e),(j,f),(k,g) in product(A,B,C):
            tot[i,j,k,e+f+g]+=A[i,e]*B[j,f]*C[k,g]
            raw+=1;rawneg+=e+f+g<0
    got={k:reduce(v,p) for k,v in tot.items() if k[-1]<=0 and reduce(v,p)}
    assert got==expected,(t,p,got,expected)
    lcm=__import__('math').lcm(*(Fraction(x).denominator for term in T for F in term for x in F.values()))
    print('PASS',t,p,len(T),len(arms),raw,rawneg,len(expected),'denom',lcm)

if __name__=='__main__':
    for t,ps in [(4,(0,2,3,5,7,11)), (5,(0,3,5,7,11)), (6,(0,7,11)), (7,(0,7,11))]:
        for p in ps:
            _,sites=source(t,p)
            for k in range(len(sites)):verify(t,p,[(k,1,1,0)])
            verify(t,p,[(j%len(sites),[1,-1,2,-3][j%4],1,j%5) for j in range(11)])
