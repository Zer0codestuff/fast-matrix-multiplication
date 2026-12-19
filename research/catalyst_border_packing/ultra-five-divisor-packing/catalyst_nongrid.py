#!/usr/bin/env python3
"""An exact rational nongrid witness for complete profile-catalyst feasibility."""
from fractions import Fraction as F
from collections import defaultdict
from math import comb
import json


def hinge(A,t):
    return sum(w*max(F(0),x-t)for x,w in A.items())


def screen(A,B):
    assert sum(A.values())==sum(B.values())
    assert sum(x*w for x,w in A.items())==sum(x*w for x,w in B.items())
    return min(hinge(B,t)-hinge(A,t)for t in A.keys()|B.keys())


def round_out(A,q):
    out=defaultdict(F)
    for x,w in A.items():
        i=0
        while q**i>x:i-=1
        while q**(i+1)<=x:i+=1
        low,high=q**i,q**(i+1)
        w0=w*(high-x)/(high-low)
        if w0:out[i]+=w0
        if w-w0:out[i+1]+=w-w0
    return dict(out)


def translate(W,q):return {q**i:w for i,w in W.items()}


def run():
    # Earlier mixed-aspect witness plus a nontrivial ordinary convex spread
    # at slopes 3, 4 and 6. Powers of a common rational cannot include 2 and 3.
    A={F(1):16,F(4):8}
    B={F(1,2):8,F(2):12,F(3):2,F(6):1,F(8):1}
    mean=F(2);eps=F(1,10);q=F(5,4)
    B0={(1-eps)*x+eps*mean:w for x,w in B.items()}
    Ap=round_out(A,q);Bm=round_out(B0,q)
    assert screen(A,translate(Ap,q))>=0
    assert screen(translate(Bm,q),B)>=0
    X=Ap.keys()|Bm.keys();lo,hi=min(X),max(X)
    G={j:sum((Bm.get(i,0)-Ap.get(i,0))*max(F(0),q**i-q**j)for i in X)
       for j in range(lo,hi+1)}
    G={j:g for j,g in G.items()if g}
    assert min(G.values())<0
    N=128
    K={j:comb(N,j)for j in range(N+1)}
    mul=defaultdict(F)
    for i,j in ((i,j)for i in G for j in K):mul[i+j]+=G[i]*K[j]
    assert min(mul.values())>0
    # Check the final profile on the nongrid breakpoints directly, using
    # the exact shape catalyst weights before any common integer clearing.
    C={q**j:F(v)/q**j for j,v in K.items()}
    def convol(A,B):
        out=defaultdict(F)
        for x,w in A.items():
            for y,z in B.items():out[x*y]+=w*z
        return dict(out)
    SA=convol(A,C);TB=convol(B,C)
    minima=screen(SA,TB)
    assert minima==0
    return dict(nongrid_source={str(k):v for k,v in A.items()},
        nongrid_target={str(k):v for k,v in B.items()},contraction=str(eps),grid=str(q),
        source_after_spreading={i:str(w)for i,w in sorted(Ap.items())},
        target_after_contraction_and_spreading={i:str(w)for i,w in sorted(Bm.items())},
        binomial_exponent=N,positive_hinge_coefficients=len(mul),
        exact_nongrid_breakpoints_checked=len(SA.keys()|TB.keys()),
        minimum_full_hinge=str(minima))
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
