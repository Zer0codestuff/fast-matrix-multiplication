#!/usr/bin/env python3
"""Exact variance-state and full moment replay for four fixed tie modes."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from random import Random
import json
from pathlib import Path


def baseline(h,x,v):
    return F(1,8)+(v-F(1,8))/2**h-x**4/2**(h+3)


def states(x,v):
    P={(x,v)}
    rows=[]
    for h in range(1,5):
        Q=set()
        for (u,a),(z,b) in combinations_with_replacement(tuple(P),2):
            for e in ((1,) if h==1 else (-1,1)):
                T=(1-e*u*z)/2
                Q.add((T,(a+b+T)/4))
                Q.add((F(0),(a+b+T*(1-T))/4))
        B=baseline(h,x,v)
        assert min(a for u,a in Q)==B
        assert all(a>=B+u*u/8 for u,a in Q)
        rows.append(dict(depth=h,state_count=len(Q),minimum=str(B)))
        P=Q
    return rows


def full_replay():
    rng=Random(513636)
    counter_checks=conditional_mean_checks=moments=0
    def simulate(k):
        nonlocal counter_checks,conditional_mean_checks,moments
        if k==0:
            return Counter({(0,0):5,(0,1):3}), F(3,8), F(0)
        A,a,x=simulate(k-1)
        B,b,y=simulate(k-1)
        mode=rng.randrange(4)
        sz=1<<k
        P=Counter()
        T=a*(1-b)+(1-a)*b
        for (u,p),i in A.items():
            for (v,q),j in B.items():
                if p==q:
                    P[(u+v,0)]+=i*j
                    P[(u+v,1)]+=i*j
                elif mode<=1:
                    P[(u+v-sz,mode)]+=i*j
                    P[(u+v+sz,mode)]+=i*j
                else:
                    z=u+v+(-1 if mode==2 else 1)*sz
                    P[(z,0)]+=i*j
                    P[(z,1)]+=i*j
                counter_checks+=1
        den=sum(P.values())
        scale=2*sz
        mu=F(sum(p*z for (z,i),p in P.items()),den)
        for t in (0,1):
            mass=sum(p for (z,i),p in P.items() if i==t)
            if mass:
                assert F(sum(z*p for (z,i),p in P.items() if i==t),mass)==mu
                conditional_mean_checks+=1
        q=F(sum(p for (z,i),p in P.items() if i==1),den)
        V=(F(sum(z*z*p for (z,i),p in P.items()),den)-mu*mu)/scale**2
        assert V==(x+y+(T if mode<=1 else T*(1-T)))/4
        assert abs(1-2*q)==(T if mode<=1 else 0)
        moments+=1
        return P,q,V
    for _ in range(128):
        simulate(5)
    return dict(local_state_products=counter_checks,conditional_means=conditional_mean_checks,moments=moments)


if __name__=='__main__':
    data=dict(states=[dict(x=str(x),v=str(v),rows=states(x,v)) for x,v in
                      ((F(0),F(0)),(F(1,8),F(1,12)),(F(5,8),F(1,5)),(F(1),F(2,7)))],
              full=full_replay())
    s=json.dumps(data,indent=2,sort_keys=True)+'\n'
    Path('PAIRWISE-NEAREST-FOUR-FIXED-TIE-POLICIES-OPTIMALITY-REPLAY.json').write_text(s)
    print(s,end='')
