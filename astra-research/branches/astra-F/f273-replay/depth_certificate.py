#!/usr/bin/env python3
"""Exact finite lower certificates from F270/F272. No external dependencies."""
from collections import Counter
from fractions import Fraction as Q
from math import ceil, floor, isqrt
import argparse,itertools,json

def isprime(p):
    return p>=3 and all(p%d for d in range(2,isqrt(p)+1))
def hist(p,k,h,optimal=False):
    if not isprime(p) or k<1 or h<1: raise ValueError('odd prime p, k,h≥1 needed')
    ds=[(p-1)*p**i//2 for i in range(k)]
    D=ds[-1]
    # Store maximum level and e_k times sum reciprocal degrees.
    cur={(0,0):1}
    for _ in range(h):
        nxt=Counter()
        for (m,w),r in cur.items():
            for i,d in enumerate(ds):nxt[max(m,i),w+D//d]+=d*r
        cur=dict(nxt)
    G=Counter()
    for (m,w),weighted in cur.items():
        d=ds[m]
        assert weighted%d==0
        a=h*k-Q(w,D)-(m+1)+Q(1,p-1)+Q(1,2*d)
        G[max(0,ceil(a) if optimal else floor(a))]+=weighted//d
    return dict(G),sum(ds)**h

def cert(p,k,h,t):
    G,N=hist(p,k,h,t==0)
    s=sum(G.values())
    R=2*N-s
    consume=min(2*t,s)
    kept=Counter(G)
    for depth in sorted(kept,reverse=True):
        gone=min(consume,kept[depth])
        consume-=gone
        kept[depth]-=gone
    keep={depth:v for depth,v in sorted(kept.items(),reverse=True) if v}
    return dict(p=p,k=k,h=h,slack=t,dimension=N,base_exact_rational_rank=R,
                field_components=s,term_pole_hist_lower=keep,
                worst_term_depth_lower=max(keep,default=0),
                total_term_depth_lower=sum(d*c for d,c in keep.items()))

def independent_small():
    count=0
    for p,k in [(3,3),(5,3),(7,2),(11,4)]:
        ds=[(p-1)*p**i//2 for i in range(k)]
        for h in range(1,6):
            expected=Counter()
            for u in itertools.product(range(k),repeat=h):
                m=max(u);u0=ds[m]
                mult=1
                for j in u:mult*=ds[j]
                assert mult%u0==0
                a=sum(Q(k)-Q(1,ds[j]) for j in u)-m-1+Q(1,p-1)+Q(1,2*u0)
                expected[max(0,floor(a))]+=mult//u0
            actual,N=hist(p,k,h)
            assert dict(expected)==actual
            assert sum(ds)**h==N
            count+=k**h
    return count

def main():
    a=argparse.ArgumentParser()
    a.add_argument('--p',type=int,default=7);a.add_argument('--k',type=int,default=3)
    a.add_argument('--h',type=int,default=10);a.add_argument('--slack',type=int,default=0)
    a.add_argument('--replay',action='store_true')
    ns=a.parse_args()
    if ns.slack<0: raise ValueError('slack≥0 needed')
    if ns.replay:
        out=dict(status='PASS',independently_enumerated_words=independent_small(),
                 illustrations=[cert(p,k,h,t) for p,k,h,t in [
                     (7,1,6,0),(7,1,10,3**9//3),(7,2,10,24**10//100),
                     (7,3,10,171**10//500)]])
    else:out=cert(ns.p,ns.k,ns.h,ns.slack)
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
