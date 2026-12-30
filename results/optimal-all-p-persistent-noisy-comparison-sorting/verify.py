#!/usr/bin/env python3
"""Exact finite controls for new deterministic ingredients. No timing/accuracy claim."""
from itertools import permutations, product, combinations
from fractions import Fraction as Q
from math import isqrt, comb
from bisect import bisect_left
from collections import Counter
import json
import random

C = Counter()
DIG = 0

def chk(x, category):
    assert x, category
    C[category] += 1

def mix(x):
    global DIG
    DIG = (DIG * 1000003 + int(x)) % (2**127 - 1)

def disl(order):
    r = {x:i+1 for i,x in enumerate(sorted(order))}
    return {x:abs(i+1-r[x]) for i,x in enumerate(order)}

def mass(bits, r):
    return sum(max(1,abs(i-r))**3 for i,y in enumerate(bits,1) if y != (i <= r))

def threshold(v):
    u = v * (1 + v.bit_length())  # 2 + floor log2(v)
    z = isqrt(u)
    return z + (z*z < u)

def lepski(Y, p, a=0, b=None, Kp=12):
    """Literal deterministic inner estimator. Y positions are 1-based via indexing."""
    if b is None: b=len(Y)
    prefix=[Q(0)]
    raw=[0]
    for y in Y[a:b]:
        prefix.append(prefix[-1]+(Q(y)-p)/(1-2*p))
        raw.append(raw[-1]+2*y-1)
    k=a+max(range(b-a+1),key=lambda j:(raw[j],-j))
    v=1; entries=[]
    while True:
        l=max(a,k-v); u=min(b,k+v)
        val=l+prefix[u-a]-prefix[l-a]
        entries.append((v,l,u,val))
        if v>=b-a+1: break
        v*=2
    idx=next(i for i,(_,_,_,val) in enumerate(entries)
             if all(abs(val-z)<=Kp*threshold(w) for w,_,_,z in entries[i:]))
    v,l,u,val=entries[idx]
    return min(b,max(a,(2*val.numerator+val.denominator)//(2*val.denominator))), k,idx,entries

# All small reference orders, literal mismatching cuts and incident inversions.
for n in range(1,8):
    for order in permutations(range(1,n+1)):
        ds=disl(order); msum=0
        pos={x:i for i,x in enumerate(order)}
        inc={x:sum((y<x and pos[y]>pos[x]) or (y>x and pos[y]<pos[x]) for y in order) for x in order}
        dmax=max(ds.values(),default=0)
        for x in order:
            c= sum(1 for y in order if ds[y]>0 and abs(x-y)<=2*ds[y])
            chk(inc[x]<=4*ds[x]+c and inc[x]<=4*dmax,"incident inversion bounds")
        for r in range(n+1):
            bits=tuple(int(x<=r) for x in order)
            M=mass(bits,r); msum+=M
            chk(sum(bits)==r,"true cut count")
            left=sum(not y for y in bits[:r]); right=sum(bits[r:])
            chk(left==right,"paired anomalies")
            chk(left**4<=16*(M+1),"anomaly count quartic")
        chk(msum<=sum(d**4 for d in ds.values()),"summed anomaly mass")
        for mask in range(1,1<<n):
            sub=[x for x in order if (mask>>(x-1))&1]
            sd=disl(sub)
            chk(all(sd[x]<=inc[x] for x in sub),"subsequence incident controls")
        mix(msum + sum(inc.values()))

# Exact row-centering expectations over all 2^n fault patterns.
for n in range(1,8):
    for y in product((0,1), repeat=n):
        r=sum(y)
        for p in (Q(0),Q(1,5),Q(2,5),Q(9,20)):
            denom=p.denominator
            qnum=p.numerator
            num=0; prob=0
            for faults in product((0,1),repeat=n):
                f=sum(faults)
                w=qnum**f * (denom-qnum)**(n-f)
                no=sum(a^b for a,b in zip(y,faults))
                num += w*(no*denom-n*qnum)
                prob += w
            chk(prob==denom**n,"exact row mass")
            chk(num==r*(denom-2*qnum)*prob,"exact full centered mean")
            mix(num)

# Exhaustive short tapes, clipped intervals, actual dyadic selection, deterministic implications.
for n in range(1,8):
    for Y in product((0,1),repeat=n):
        for p in (Q(0),Q(2,5),Q(9,20)):
            for a in range(n):
                for b in range(a+1,n+1):
                    est,k,idx,E=lepski(Y,p,a,b)
                    chk(a<=est<=b and a<=k<=b,"row clipped bounds")
                    chk(E[-1][1:3]==(a,b),"largest window exact")
                    expected=a+sum((Q(y)-p)/(1-2*p) for y in Y[a:b])
                    chk(E[-1][3]==expected,"literal full prefix score")
                    chk(all(abs(E[idx][3]-z)<=12*threshold(w) for w,l,u,z in E[idx:]),"lepski selected consistency")
                    chk(all(any(abs(z-z2)>12*threshold(w2) for w2,l2,u2,z2 in E[j:]) for j,(w,l,u,z) in enumerate(E[:idx])),"lepski literal minimality")
                    mix(est+17*k+31*idx)
# Long synthetic tapes and exact local sufficient conditions; not statistical trials.
rng=random.Random(22261)
nontrivial=0
for n in (33,71,128,255,511,1024,2048):
    for case in range(24):
        r=rng.randrange(n+1)
        bits=[int(i<r) for i in range(n)]
        # Paired remote anomalies, preserving actual count.
        q=min(r,n-r,rng.randrange(0,12))
        for i,j in zip(rng.sample(range(r),q),rng.sample(range(r,n),q)):
            bits[i],bits[j]=bits[j],bits[i]
        p=(Q(0),Q(2,5),Q(9,20))[case%3]
        Y=[bit^int(rng.randrange(p.denominator)<p.numerator) for bit in bits]
        if case%4==0:
            # One long correlated-looking fault run is an adversarial test tape only.
            z=rng.randrange(n)
            for i in range(z,min(n,z+n//4)): Y[i]^=1
        est,k,idx,E=lepski(Y,p)
        nontrivial+=idx>0
        M=mass(bits,r)
        for j,(w,l,u,val) in enumerate(E):
            # Literal noiseless count bias upper on every window whose center is close,
            # with exact residual in terms of actual positions.
            if 4*abs(k-r)<=w:
                chk(l<=r<=u,"local window includes cut")
                bias=abs(l+sum(bits[l:u])-r)
                chk(bias*(3*w)**3<=64*M,"far anomaly bias")
            # Direct deterministic Lepski implication if all later windows are accurate
            # with half the comparison threshold.
            if all(abs(z-r)<=6*threshold(v) for v,_,_,z in E[j:]):
                chk(idx<=j,"good radius upper")
                chk(abs(est-r)<=18*threshold(w)+1,"good radius count error")
        mix(1009*est+M)
for n in (257,513,1025):
    Y=[1]*n
    est,k,idx,E=lepski(Y,Q(49,100))
    chk(idx>0,"literal forced large radius")
    nontrivial+=idx>0
chk(nontrivial>0,"nontrivial radii exercised")

# Gap map/envelope finite literal controls. Check the maximal-function domination
# directly, rather than only testing the final L5 inequality with a huge constant.
def gaps(n,bank):
    G=tuple(sorted(bank))
    F=(0,)+G
    g=[F[i+1]-F[i]-1 for i in range(len(G))]+[n-F[-1]]
    return F,g

def zz(g,K):
    s=len(g)
    return [max(0,max(sum(g[max(0,j-l):min(s,j+l+1)])-K*(2*l+1)
                         for l in range(s))) for j in range(s)]

def hull(z,K):
    out=[z[0]]
    for x in z[1:]:out.append(min(x,out[-1]+K))
    return out

def maxavg(e,j):
    # centered intervals, zero outside finite domain
    prefix=[0]
    for v in e:prefix.append(prefix[-1]+v)
    num=0;den=1
    for l in range(len(e)+1):
        a=prefix[min(len(e),j+l+1)]-prefix[max(0,j-l)]
        b=2*l+1
        if a*den>num*b:num,den=a,b
    return Q(num,den)

for n in range(2,13):
    for s in range(1,n):
        for bank in combinations(range(1,n+1),s):
            F,g=gaps(n,bank);K=2;K0=7; Z=zz(g,K)
            for i in range(s+1):
                for j in range(s+1):
                    chk(abs(F[i]-F[j])<=K0*abs(i-j)+Z[j],"literal gap stretch")
            star=hull(F,K0)
            chk(all(0<=a-b<=z for a,b,z in zip(F,star,Z)),"gap hull error")
            labels=[0]+sorted(max(0,min(n+1,x+rng.randrange(-n,n+1))) for x in bank)
            h=hull(labels,2*K0)
            chk(all(0<=h[j+1]-h[j]<=2*K0 for j in range(s)),"coordinate slope")
            e=[max(0,a-b) for a,b in zip(star,labels)]
            for j in range(s+1):
                chk(max(0,star[j]-h[j])<=20*maxavg(e,j),"coordinate maximal domination")
            mix(sum(h))
# Long deterministic cases with binding slope and actual large underestimate spreading.
for n in (129,513,2049):
    F=(0,)+tuple(range(3,n+1,3))
    G=F[1:]; s=len(G)
    for cut in (1,max(1,s//4),max(1,s//2),s):
        z=[0]+[max(0,x-(n//3)) if j<=cut else x for j,x in enumerate(G,1)]
        chk(all(z[j]<=z[j+1] for j in range(s)),"monotone raw labels")
        h=hull(z,8);star=hull(F,4)
        e=[max(0,a-b) for a,b in zip(star,z)]
        for j in range(s+1):chk(max(0,star[j]-h[j])<=20*maxavg(e,j),"long envelope maximal")

# Actual small four-bank compiler, full-reference branch with persistent literal tape.
# Track reference dependencies separately from globally used errors.
def edge(x,y):return (min(x,y),max(x,y))
def compiler(ids,p,seed):
    rr=random.Random(seed)
    global_order=list(ids)
    rr.shuffle(global_order)
    fault={edge(x,y):int(rr.randrange(p.denominator)<p.numerator)
           for i,x in enumerate(ids) for y in ids[i+1:]}
    seen={}; calls=0
    def row(x,T,deps,bank):
        nonlocal calls
        physical={edge(y,z) for y in bank for z in T}
        chk(not physical.intersection(deps),"reference-bank dependency disjoint")
        Y=[]
        for z in T:
            e=edge(x,z)
            v=int(z<x)^fault[e]
            if e in seen:
                # stored orientation is comparison with larger identity as queried x
                chk(v==(seen[e] if x>z else 1-seen[e]),"literal persistent requery")
            else: seen[e]=v if x>z else 1-v
            calls+=1;Y.append(v)
        ans,k,idx,E=lepski(Y,p)
        chk(0<=ans<=len(T),"physical count range")
        return ans
    sizes=[len(ids)]
    while sizes[-1]>8:sizes.append((sizes[-1]+1)//2)
    sizes.reverse()
    old=global_order[:sizes[0]]
    olddeps=set()
    for m in sizes[1:]:
        Aset=list(old); B=global_order[len(old):m]
        rr.shuffle(Aset);rr.shuffle(B)
        A1set=set(Aset[:len(Aset)//2]); A2set=set(Aset)-A1set
        A1=[x for x in old if x in A1set]; A2=[x for x in old if x in A2set]
        B1=B[:len(B)//2];B2=B[len(B)//2:]
        banks=(A1,A2,B1,B2)
        chk(len(set().union(*map(set,banks)))==m,"literal four-bank partition")
        E1={x:row(x,A1,olddeps,B1) for x in B1}
        E2={x:row(x,A2,olddeps,B2) for x in B2}
        B1=sorted(B1,key=lambda x:(E1[x],x));B2=sorted(B2,key=lambda x:(E2[x],x))
        D1={edge(x,y) for x in B1 for y in A1}
        D2={edge(x,y) for x in B2 for y in A2}
        labels={}
        for i,(T,E,other,old_other,dep) in enumerate(((B1,E1,B2,A2,D2),(B2,E2,B1,A1,D1))):
            for j,x in enumerate(T,1):
                labels[x]=j+E[x]+row(x,old_other,olddeps,T)+row(x,other,dep,T)
                exact=j+E[x]
                chk(1<=labels[x]<=m,"literal new global label")
                true_rank=1+sum(y<x for y in old+B)
                true_parts=1+sum(y<x for y in T)+sum(y<x for y in A1+A2+other)
                chk(true_rank==true_parts,"exact global rank decomposition")
        F1=hull([0]+sorted(labels[x] for x in B1),14)
        F2=hull([0]+sorted(labels[x] for x in B2),14)
        for x in A1:labels[x]=F2[row(x,B2,D2,A1)]
        for x in A2:labels[x]=F1[row(x,B1,D1,A2)]
        sortednew=sorted(old+B,key=lambda x:(labels[x],x))
        true=sorted(old+B); pos={x:i+1 for i,x in enumerate(true)}
        err=[abs(labels[x]-pos[x]) for x in sortednew]
        d=disl(sortednew)
        for power in (4,5):
            # Exact sorted pairing then norm-factor guard.
            chk(sum(abs(labels[x]-(i+1))**power for i,x in enumerate(sortednew))<=sum(t**power for t in err),"physical score pairing")
            chk(sum(t**power for t in d.values())<=2**power*sum(t**power for t in err),"physical order norm bound")
        mix(sum(d.values())+sum(labels.values()))
        old=sortednew;olddeps={edge(x,y) for i,x in enumerate(old) for y in old[i+1:]}
    chk(sorted(old)==sorted(ids),"physical final permutation")
    return calls,len(seen),sum(disl(old).values())

runs=[]
for n in (17,31,64,101,197):
    for p in (Q(0),Q(1,5),Q(2,5),Q(9,20),Q(49,100)):
        for seed in range(3):
            runs.append(compiler(list(range(1,n+1)),p,1901+seed))
out={
 "scope":"Exact finite deterministic ingredient and persistent-tape controls only; no empirical probability, timing or asymptotic conclusion.",
 "checks":dict(sorted(C.items())),
 "total_exact_checks":sum(C.values()),
 "nontrivial_synthetic_selected_radii":nontrivial,
 "literal_small_four_bank_runs":len(runs),
 "physical_row_comparisons_including_repeats":sum(t[0] for t in runs),
 "physical_distinct_queried_pairs":sum(t[1] for t in runs),
 "fixture_trace_checksum_mod_2pow127_minus1":str(DIG),
}
print(json.dumps(out,sort_keys=True,indent=2))
