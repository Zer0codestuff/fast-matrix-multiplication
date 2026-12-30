#!/usr/bin/env python3
"""Exact finite controls for physical partitions and adaptive posterior proof."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
import json

C=Counter()
def ck(v,name):
    assert v,name
    C[name]+=1

# Test actual adaptive finite transcripts, including repeated calls and
# transcript-dependent stopping/choice of independent set.
def check_transcript(m,k,num,den,seed):
    tot=2*m
    data=list(product((0,1), repeat=m))
    prior=[k**sum(b)*(tot-k)**(m-sum(b)) for b in data]
    rootweight=sum(prior)
    ck(rootweight==tot**m,'bit_prior_mass')
    # IDs 0..m-1 test; m..m+k-1 chain.
    def key(v,b):
        if v<m:
            return (0 if b[v] else 2,v)
        return (1,v-m)
    def truth(u,v,b):return int(key(u,b)<key(v,b))
    def branch(hist,qs,weights,depth):
        if depth==6 or (depth>=2 and (sum(hist)+seed+depth)%5==0):
            C['adaptive_leaves']+=1
            degree=[0]*m; adj=[set() for _ in range(m)]
            for u,v in qs:
                if u<m:degree[u]+=1
                if v<m:degree[v]+=1
                if u<m and v<m:adj[u].add(v);adj[v].add(u)
            d=1+(4*len(qs))//m
            low=[i for i in range(m) if degree[i]<=d]
            ck(len(low)*2>=m,'transcript_low_degree')
            I=[]
            for i in low:
                if all(j not in adj[i] for j in I): I.append(i)
            ck(len(I)*2*(d+1)>=m,'transcript_independent_size')
            O=[v for v in range(m) if v not in I]
            ck(all(not (u in I and v in I) for u,v in qs),'no_hidden_pair')
            bank=defaultdict(list)
            for b,w in zip(data,weights):
                bank[tuple(b[i] for i in O)].append((tuple(b[i] for i in I),w,sum(b)))
            ratio=F(den-num,num);rho=2*F(k,tot)/ratio**d
            for outside,bs in bank.items():
                z=sum(w for b,w,s in bs)
                q=[F(sum(w for b,w,s in bs if b[j]), z) for j in range(len(I))]
                for v in q:
                    ck(rho/2<=v<=1-rho/2,'posterior_rare_probability')
                    if rho==1:
                        ck(v==F(1,2),'posterior_mix_full')
                    else:
                        rest=(v-rho/2)/(1-rho)
                        ck(0<=rest<=1 and rho/2+(1-rho)*rest==v,'posterior_fair_mix')
                actual=Counter()
                check=Counter()
                for b,w,s in bs:
                    val=F(1)
                    for a,p in zip(b,q):val*=p if a else 1-p
                    ck(val==F(w,z),'literal_posterior_factorization')
                    actual[s]+=F(w,z);check[sum(b)+sum(outside)]+=val
                ck(actual==check and sum(actual.values())==1,'posterior_count_law')
                # Every tested permitted interval mass from full count law
                # is exactly its independent posterior polynomial mass.
                for radius in (0,1,2):
                    for center in range(m+1):
                        l=max(0,center-radius);u=min(m,center+radius)
                        ck(sum(actual[j] for j in range(l,u+1))==sum(check[j] for j in range(l,u+1)),'literal_posterior_intervals')
            return F(sum(weights),rootweight*den**depth)
        # Choice depends on all earlier answers, repeats some previous comparisons.
        if depth and (sum(hist)+seed)%3==0:
            u,v=qs[(hist[-1]+depth+seed)%len(qs)]
        else:
            u=(depth+seed+sum(hist))%(m+k)
            v=(2*depth+seed+3*sum(hist)+1)%(m+k)
            if u==v:v=(v+1)%(m+k)
        assert u!=v
        ans=F(0)
        for out in (0,1):
            ww=[w*(den-num if truth(u,v,b)==out else num) for b,w in zip(data,weights)]
            ans+=branch(hist+[out],qs+[(u,v)],ww,depth+1)
        return ans
    ck(branch([],[],prior,0)==1,'complete_adaptive_transcript_mass')

for m,k in ((4,2),(5,3),(6,2),(7,4),(8,5)):
    for p,q in ((1,4),(1,3),(5,11)):
        for seed in range(3):check_transcript(m,k,p,q,seed)

# Exact binomial atom and all interval-miss lower via the actual paired tail bank.
for n in list(range(64,161))+[192,256,320,512,1024]:
    row=[comb(n,j) for j in range(n+1)];tot=2**n
    ck(sum(row)==tot,'binomial_exact_mass')
    c=n//2;b=isqrt(n)
    ck(16*n*row[c]**2>=tot**2,'central_atom_quarter_sqrt')
    pref=[0]
    for v in row:pref.append(pref[-1]+v)
    for r in range(0,n//16-1):
        ck(r+1+b<=n//4,'paired_tail_positions')
        forced=sum(min(row[c+j],row[c-j]) for j in range(r+2,r+2+b))
        # arbitrary interval: maximum consecutive mass (full actual row)
        for lo in range(n+1):
            hi=min(n,lo+2*r)
            miss=tot-pref[hi+1]+pref[lo]
            ck(miss>=forced,'exact_paired_forced_binomial_tail')

# Actual retained rank test.  Integer arithmetic for all prefix deviations.
# old is a sorted vector of original opaque rank labels, not available to the
# algorithm; it is used only by the verifier as a physical rank oracle.
def step(old,x,s,t,eta,phase=0,burst=False):
    m=len(old);a=s/1000;coarse=F(m,1000)
    assert s>1000 and s<F(m,100)
    u,v=eta.numerator,eta.denominator
    tight_tail=(x+s<=F(m,4))
    limit=min(m-1,(x+s).__ceil__()) if tight_tail else m-1
    low=[];high=[];z=0;ztrue=0;idx=0;mx=0;mxall=0
    for j in range(1,m+1):
        if j==t:continue
        side=int(j<t)
        off=j-1 if side else j-t-1
        # exact balanced flips on both sides; a separate burst challenges bad paths
        flip=((off+phase+1)*u//v != (off+phase)*u//v)
        if burst and j<m//4:flip=not flip
        obs=side^flip
        idx+=1;z+=obs;ztrue+=side
        dev=abs(z*v-(ztrue*(v-u)+(idx-ztrue)*u))
        mxall=max(mxall,dev)
        if idx<=limit:mx=max(mx,dev)
        (low if obs else high).append(j)
    C['physical_prefixes']+=m-1
    good=F(mx,v)<=a and (not tight_tail or F(mxall,v)<=coarse)
    th=1+(F(z)-eta*(m-1))/(1-2*eta)
    if not tight_tail and abs(th-x)<=F(98,100)*s:
        if good:ck(abs(t-x)<=s,'physical_pivot_return')
        C['pivot_return']+=1
        return None,good,'return'
    keep_low=tight_tail or th>x
    chosen=low if keep_low else high
    if not F(39,100)*m<=th<=F(61,100)*m or not 1<=len(chosen)<=F(67,100)*m:
        C['rejected_attempt']+=1
        return None,good,'reject'
    x0=(1-eta)*x if keep_low else eta*(th-1)+(1-eta)*(x-th)
    xp=max(F(1),min(F(len(chosen)),x0));sp=F(85,100)*s
    ck(xp<=x and len(chosen)<=F(67,100)*m,'physical_all_path_progress')
    C['retained_tail' if tight_tail else 'retained_low' if keep_low else 'retained_high']+=1
    if xp!=x0:C['clipped_center']+=1
    if good:
        C['good_retention']+=1
        g=(1-eta)*x if keep_low else eta*(t-1)+(1-eta)*(x-t)
        ck(abs(g-xp)<=5*a+1,'physical_center_bound')
        if tight_tail:ck(t>x+s,'physical_tail_pivot')
        else:ck(abs(t-x)>F(978,1000)*s,'physical_central_pivot')
        for j in range(max(1,(xp-sp).__ceil__()),min(len(chosen),(xp+sp).__floor__())+1):
            ck(abs(chosen[j-1]-x)<=s,'physical_all_candidate_invariant')
    else:C['bad_retention']+=1
    return ([old[j-1] for j in chosen],xp,sp),good,'retain'

m=260000;s=F(2300)
base=list(range(1,m+1))
for eta in (F(1,100),F(1,250),F(1,1000)):
    for x,t in ((F(1),m//2),(F(20001,3),m//2),(F(120009,2),m//2),
                (F(100001),m//2),(F(150007,2),m//2),
                (F(180001),m//2),(F(m//2),m//2+313),
                (F(170001),m//6),(F(m//2),m//3)):
        step(base,x,s,t,eta,phase=(t%17))
# Bad outcomes checked for actual physical progress/rejection (not success).
step(base,F(24000),s,m//2,F(1,100),burst=True)
step(base,F(190000),s,m//2,F(1,100),burst=True)
# Multi-stage path: actual transitive old-label implication, every final
# candidate checked against original rank instead of just against previous step.
for k,ss,pivots in ((140000,2500,(55,45,50,45)),(40000,2300,(50,55,45,50))):
    old=list(range(1,510000));x=F(k);s=F(ss)
    good_all=True
    for pct in pivots:
        if s<=1000 or s>=F(len(old),100):break
        state,good,kind=step(old,x,s,len(old)*pct//100,F(1,1000))
        if state is None:break
        old,x,s=state;good_all=good_all and good
        C['physical_recursive_steps']+=1
    if good_all:
        for j in range(max(1,(x-s).__ceil__()),min(len(old),(x+s).__floor__())+1):
            ck(abs(old[j-1]-k)<=ss,'physical_multistep_original_rank')
ck(C['retained_tail']>0 and C['retained_low']>0 and C['retained_high']>0 and C['pivot_return']>0 and C['rejected_attempt']>0,'all_partition_branches')
ck(C['good_retention']>=20 and C['physical_recursive_steps']>=4 and C['clipped_center']>0,'substantial_actual_partition_coverage')
print(json.dumps({'exact_controls':dict(sorted(C.items())), 'total_controls':sum(C.values())},sort_keys=True,indent=2))
