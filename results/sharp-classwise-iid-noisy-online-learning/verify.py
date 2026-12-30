#!/usr/bin/env python3
"""Exact finite checks for fixed IID noisy-online classwise frontier."""
from itertools import product, combinations
from functools import lru_cache
from fractions import Fraction as F
import json, random

counts={}
def check(k,b):
    if not b: raise AssertionError(k)
    counts[k]=counts.get(k,0)+1
rng=random.Random(92173)
dom=(0,1,2)
def bit(h,x):return (h>>x)&1
@lru_cache(None)
def rank(C):
    if not C:return -1
    best=0
    for x in dom:
        L=tuple(h for h in C if bit(h,x)==0);R=tuple(h for h in C if bit(h,x)==1)
        if L and R:best=max(best,1+min(rank(L),rank(R)))
    return best
@lru_cache(None)
def witness(C,r):
    if r==0:return (C[0],)
    for x in dom:
        L=tuple(h for h in C if bit(h,x)==0);R=tuple(h for h in C if bit(h,x)==1)
        if min(rank(L),rank(R))>=r-1:return witness(L,r-1)+witness(R,r-1)
    raise AssertionError('missing witness')
@lru_cache(None)
def soa(C,x):
    if not C:return 0
    L=tuple(h for h in C if bit(h,x)==0);R=tuple(h for h in C if bit(h,x)==1)
    return int(rank(R)>rank(L))
def D(C,x,y):return tuple(h for h in C if bit(h,x)==y)
families=[tuple(i for i in range(8) if mask>>i&1) for mask in range(1,256)]
def star(C):
    ans=0
    for n in range(1,4):
        for S in combinations(dom,n):
            for h in C:
                if all(any(all((bit(g,x)!=bit(h,x))==(x==z) for x in S)for g in C)for z in S):
                    ans=max(ans,n)
    return ans
for C in families:
    d=rank(C);s=star(C)
    check('credited_star_cardinality',len(C)<=sum(s**j for j in range(d+1)))
    W=witness(C,d)
    check('full_rank_witness',len(W)==2**d and rank(tuple(sorted(set(W))))==d)

def good_threshold(C,h,xs,ys):
    bad=0
    for t in range(1,len(xs)+1):
        for g in C:
            n=sum(bit(h,x)!=bit(g,x)for x in xs[:t])
            gap=sum((bit(g,x)!=y)-(bit(h,x)!=y)for x,y in zip(xs[:t],ys[:t]))
            if n and 4*gap<=n:bad=max(bad,n)
    return bad+1

def confidence(C,h,xs,ys,K,verify=False):
    V=C; history=[];preds=[]
    for t,(x,y) in enumerate(zip(xs,ys)):
        pred=soa(V,x);preds.append(pred);history.append((V,rank(V),x,pred))
        if verify:
            check('confidence_target_alive',h in V)
            check('confidence_survivors_close',all(sum(bit(h,z)!=bit(f,z)for z in xs[:t])<K for f in V))
        nxt=[]
        for f in V:
            defeated=False
            for g in C:
                n=sum(bit(f,z)!=bit(g,z)for z in xs[:t+1])
                gap=sum((bit(f,z)!=w)-(bit(g,z)!=w)for z,w in zip(xs[:t+1],ys[:t+1]))
                if n>=K and 4*gap>n:defeated=True;break
            if not defeated:nxt.append(f)
        V=tuple(nxt)
        check('confidence_monotonicity',set(V)<=set(history[-1][0]))
    errors=sum(p!=bit(h,x)for p,x in zip(preds,xs))
    if verify:
        # Verify the actual final rank witness on each rank interval.
        a=0
        while a<len(history):
            r=history[a][1];b=a
            while b+1<len(history) and history[b+1][1]==r:b+=1
            W=witness(history[b][0],r)
            charge={w:0 for w in W}
            for t in range(a,b):
                V,rt,x,pred=history[t]
                if pred==bit(h,x):continue
                wrong=[w for w in W if bit(w,x)!=bit(h,x)]
                check('confidence_actual_witness_charge',bool(wrong) and set(W)<=set(V))
                charge[wrong[0]]+=1
            check('confidence_interval_charge_budget',all(v<K for v in charge.values()))
            a=b+1
        d=rank(C)
        check('confidence_clean_error_bound',errors<=(2**(d+1)+d)*K)
    return preds,errors

# Full families on three coordinates, varied tapes and all four-bit IID outcomes
# (the mathematical certificate itself is sequencewise).
for C in families:
    for h in C:
        for xs in ((0,1,2,0),(2,1,2,0),(1,0,1,2)):
            for nu in product((0,1),repeat=4):
                ys=tuple(bit(h,x)^z for x,z in zip(xs,nu))
                kstar=good_threshold(C,h,xs,ys)
                K=1
                while K<kstar:K*=2
                P,M=confidence(C,h,xs,ys,K,True)
                check('dyadic_hindsight_good_threshold',kstar<=K<2*kstar or K==kstar==1)

# Exact fixed-IID martingale one-step factor and event exponent certificate.
for gamma in (F(1,10000),F(1,1024),F(1,128),F(1,16),F(1,8),F(1,4)):
    p=F(3,8);z=p*(1-gamma)/(gamma*(1-p));m=1-gamma+gamma*z
    check('bernoulli_ville_normalization',(1-gamma)/m+gamma*z/m==1 and z>1)
    base=z**3/m**8
    check('positive_deviation_exponent',base>1)
    for n in range(1,21):
        for b in range(n+1):
            if 8*b>=3*n:
                check('bad_prefix_exponential_certificate',(z**b/m**n)**8>=base**n)
    c=F(3,4)*(1-gamma)+F(4,3)*gamma
    check('master_uniform_decrement',c<=F(43,48))
    for j in range(17):
        q=F(j,16)
        check('master_relative_ratio',1-q+q*c<=1-F(5,48)*q)

# Exact finite truncations of the master, including adaptive-context tapes;
# final pathwise ratio dominates every selected expert's likelihood.
for trial in range(180):
    C=rng.choice(families);h=rng.choice(C);xs=tuple(rng.randrange(3)for _ in range(6))
    nu=tuple(rng.randrange(2)for _ in xs);ys=tuple(bit(h,x)^z for x,z in zip(xs,nu))
    kstar=good_threshold(C,h,xs,ys);J=4
    priors=[F(1,2**(j+1)) for j in range(J)]
    priors[-1]+=1-sum(priors)
    predictions=[];errors=[]
    for j in range(J):
        P,E=confidence(C,h,xs,ys,2**j,2**j>=kstar);predictions.append(P);errors.append(E)
    weights=priors.copy();true_obs=0
    for t,(x,y) in enumerate(zip(xs,ys)):
        W=sum(weights);p=sum(w for j,w in enumerate(weights)if predictions[j][t]!=bit(h,x))/W
        for gamma in (F(1,16),F(1,4)):
            actual=F()
            for nflip,pr in ((0,1-gamma),(1,gamma)):
                yy=bit(h,x)^nflip
                ratio=sum(w*F(3,4)**(int(predictions[j][t]!=yy)-nflip)for j,w in enumerate(weights))/W
                actual+=pr*ratio
            check('actual_master_conditional_ratio',actual<=1-F(5,48)*p)
        true_obs+=y!=bit(h,x)
        weights=[w*F(3,4)**int(predictions[j][t]!=y)for j,w in enumerate(weights)]
    phi=sum(weights)/F(3,4)**true_obs
    good=min(j for j in range(J) if 2**j>=kstar)
    check('master_hindsight_pathwise',phi>=priors[good]*F(3,4)**errors[good])

# Causal mask probabilities, contexts adapting to past mask and observed noise.
for C in families[::17]:
    d=rank(C)
    for h in C:
        for gamma in (F(1,4),F(3,8),F(7,16)):
            for p in (F(1,4),F(1,2)):
                exp_pre=F();exp_flips=F();exp_dis=F();signed=F()
                for mask in product((0,1),repeat=3):
                    pm=p**sum(mask)*(1-p)**(3-sum(mask))
                    for noise in product((0,1),repeat=3):
                        pn=gamma**sum(noise)*(1-gamma)**(3-sum(noise))
                        state=C;prev=1;pre=flips=dis=score=0;ord=0;I=[]
                        for t in range(3):
                            x=(prev+t+h)%3 # fixed before present mask/noise
                            g=soa(state,x);truth=bit(h,x);bad=(g!=truth);pre+=bad
                            if mask[t]:ord+=1
                            pred=g
                            if mask[t] and bad:
                                new=D(state,x,truth)
                                check('causal_tracking_rank_drop',h in new and rank(new)<rank(state))
                                state=new;flips+=1;I.append(ord);pred=truth
                            y=truth^noise[t]
                            dis+=pred!=truth;score+=int(pred!=y)-int(truth!=y)
                            prev=(prev+2*y+mask[t])%3 # next context can adapt to past actions/observations
                        check('causal_tracking_budget',flips<=d and dis==pre-flips)
                        pi=F(1,d+1)
                        for j in I:pi*=F(1,j*(j+1))
                        check('ordinal_prior_polynomial',pi>=F(1,(d+1)*(ord+1)**(2*d)))
                        w=pm*pn;exp_pre+=w*pre;exp_flips+=w*flips;exp_dis+=w*dis;signed+=w*score
                check('causal_mask_identity',p*exp_pre==exp_flips<=d)
                check('causal_disagreement_bound',exp_dis<=F(d)/p)
                check('iid_nominal_likelihood_identity',signed==(1-2*gamma)*exp_dis)

# Actual nominal mixture threshold and Bernoulli squared-error guards.
for gamma in (F(1,4),F(1,3),F(3,8),F(7,16),F(49,100)):
    Delta=1-2*gamma
    for j in range(101):
        weight=F(j,100);q=gamma+Delta*weight
        pred=int(q>F(1,2))
        check('nominal_mixture_range',gamma<=q<=1-gamma)
        for h in (0,1):
            true=gamma+Delta*h
            if pred!=h:check('nominal_wrong_threshold_gap',2*(q-true)**2>=Delta*Delta/2)

# Exact star posterior probabilities with actual independent feedback.
for M in (2,3,4,8):
    k=2
    for gamma in (F(1,8),F(1,4),F(3,8)):
        # enumerate actual feedback by block, all candidate target likelihoods
        for noise in product((0,1),repeat=min(M,4)*k):
            U=min(M,4); J=M//2
            weights=[F(1,M)]*M
            for i in range(U):
                if i<M//2:
                    post=weights[i]/sum(weights)
                    check('unseen_star_posterior',post<=F(1,M-i) and all(weights[z]==weights[i]for z in range(i,M)))
                for t in range(k):
                    true=int(i==J); y=true^noise[i*k+t]
                    old=weights[i]/(sum(weights)-weights[i])
                    for j in range(M):
                        weights[j]*=(1-gamma if y==int(i==j) else gamma)
                    odds=weights[i]/(sum(weights)-weights[i])
                    lr=(1-gamma)/gamma if y else gamma/(1-gamma)
                    check('star_actual_posterior_odds',odds==old*lr)

# Hindsight confidence budget and horizon packing arithmetic on a grid.
for T in (1,2,10,64,257,1000,65536,2**20):
    for A in (F(1,512),F(1,32),F(1,2),F(1),F(8)):
        a=min(F(1),A);A0=T*a
        # exact floor sqrt of a rational
        M=0
        while (M+1)**2<=A0:M+=1
        if M<64:continue
        # use log2 M lower converted to conservative log M/16 by 1/32
        k=(F(M.bit_length()-1,32)/A).__floor__()
        if k>=1:check('star_packed_horizon',M*k<=T)

out={'counts':dict(sorted(counts.items())),'total':sum(counts.values()),'seed':92173,'status':'all exact assertions passed'}
print(json.dumps(out,sort_keys=True,indent=2))
