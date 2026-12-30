#!/usr/bin/env python3
"""Exact finite controls for the multiscale OR-game proof."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
import json
from math import comb

checks=Counter()
def guard(ok, name):
    assert ok, name
    checks[name]+=1

# Product states, finite active contexts, and exclusion maps including inactive.
K=(3,4,5)
n=(1,2,1)
variables=[(j,i) for j in range(3) for i in range(n[j])]
contexts=list(product(*[tuple([-1]+list(range(z))) for z in n]))
outcomes=list(product(*[tuple([-1]+list(range(z))) for z in K]))
states=list(product(((0,), (1,), (0,1)),repeat=len(variables)))
for st in states:
    mapping=dict(zip(variables,st))
    for x in contexts:
        for y in outcomes:
            fiber=dict(mapping)
            empty=False
            for j,i in enumerate(x):
                e=y[j]
                if e<0: continue
                if i<0:
                    if e==0: empty=True
                elif e in fiber[(j,i)]:
                    a=tuple(z for z in fiber[(j,i)] if z!=e)
                    if not a: empty=True
                    else: fiber[(j,i)]=a
            for assignment in product(*st):
                h=dict(zip(variables,assignment))
                zero=all(e<0 or (0 if x[j]<0 else h[(j,x[j])])!=e
                         for j,e in enumerate(y))
                literal=(not empty and all(z in fiber[v] for v,z in h.items()))
                guard(zero==literal,"zero_slice_product")
            for b in (-1,0,1,2):
                correct=F(1); hit=False; fine=F(0)
                for j,i in enumerate(x):
                    e=y[j]
                    if e<0: continue
                    a=(0,) if i<0 else mapping[(j,i)]
                    if len(a)==2 and j>b:
                        p=F(1,K[j]); fine+=p
                    else:
                        p=F(e==a[0])
                        if len(a)==2 and j<=b and p: hit=True
                    correct*=1-p
                if not empty and not hit:
                    guard(1-correct<=fine,"fine_union")
                if not empty and 1-correct>fine:
                    coarse=sum(len(mapping[v])==2 for v in variables if v[0]<=b)
                    new=sum(len(fiber[v])==2 for v in variables if v[0]<=b)
                    guard(hit and new<coarse,"coarse_rank_drop")

# Count distribution moments by integer convolution.
for k in range(2,20):
    hist={0:1}
    for m in range(1,65):
        H=Counter()
        for d,c in hist.items():
            H[d+1]+=c
            H[d-1]+=c
            H[d]+=(k-2)*c
        hist=H
        den=k**m; mu=F(m,k)
        var=F(sum(d*d*c for d,c in hist.items()),den)
        fourth=F(sum(d**4*c for d,c in hist.items()),den)
        absmean=F(sum(abs(d)*c for d,c in hist.items()),den)
        guard(sum(hist.values())==den,"walk_mass")
        guard(var==2*mu and fourth==2*mu+F(12*m*(m-1),k*k),"walk_moments")
        guard(absmean*absmean*fourth>=var**3,"interpolation")
        guard(absmean**2>=F(4,7)*min(mu*mu,mu),"walk_gain")

# Exhaustive chosen-label exchangeability and actual simultaneous OR payoff.
for k in range(2,6):
    for m in range(1,6):
        totals=[0]*m; less=0; absdiff=0
        for seq in product(range(k),repeat=m):
            a=seq.count(0); b=seq.count(1); pick=int(b<a)
            less+=min(a,b); absdiff+=abs(a-b)
            for t,e in enumerate(seq): totals[t]+=e==pick
        den=k**m
        guard(all(F(v,den)==F(less,den*m) for v in totals),"exchangeable_visits")
        guard(F(less,den*m)==F(1,k)-F(absdiff,2*m*den),"single_bank_delta")
for banks in ((2,3),(3,4),(2,2,3)):
    for T in (1,2,3):
        per_round=list(product(*[range(k) for k in banks]))
        gain=0; base=F(T)
        for k in banks: base*=1-F(1,k)
        levels=[]
        for k in banks:
            local=sum(min(seq.count(0),seq.count(1))
                      for seq in product(range(k),repeat=T))
            levels.append(1-F(local,T*k**T))
        for tape in product(per_round,repeat=T):
            picks=[]
            for j,k in enumerate(banks):
                data=[r[j] for r in tape]
                picks.append(int(data.count(1)<data.count(0)))
            correct=sum(all(row[j]!=picks[j] for j in range(len(banks))) for row in tape)
            gain+=correct
        pred=F(T)
        for q in levels: pred*=q
        guard(F(gain,len(per_round)**T)==pred and pred>=base,"actual_OR_product")

# Profile/cutoff and exact dyadic cover ledger (no floats).
for T in range(1,2049):
    J=(T.bit_length()-1)//2
    for r in (0,1,T//4,T//2,T):
        # a = smallest j with s_j <= max(r,sqrt(T)), compared by squares.
        a=0
        while F(T,8*2**a)>r and F(T,8*2**a)**2>T: a+=1
        guard(a<=J,"cutoff_order")
        guard(F(T,8*2**J)**2<=F(T,16),"final_deficit")
        S2=max(r*r,T)
        guard((2**a)**2*S2<=T*T,"base_entropy")
        for j in range(a+1,J+1):
            guard(F(T,8*2**(j-1))*2**j==F(T,4),"level_cost")
    for j in range(0,13):
        g=F(1,2**j)
        guard(g/8<g,"fine_tail")

# Exact pair-max and far stopping ledger.
vals=[F(i,8) for i in range(9)]
for h,v,w in product(vals,repeat=3):
    f=max(v-h,0)+max(w-h,0)
    D=abs(v-w)
    guard(h>=F(v+w,2)+D/2-f,"pair_max")
    for b in vals:
        for ev,ew in ((b,b),(b,1),(1,b)):
            Zv=ev-v; Zw=ew-w
            guard(b-h<=F(Zv+Zw,2)-D/2+f,"pair_max_centered")
            if D>=4*f:
                guard(b-h<=Zv+(Zw-Zv-D/2)/2,"far_stop")
print(json.dumps(dict(sorted(checks.items())),indent=2,sort_keys=True))
