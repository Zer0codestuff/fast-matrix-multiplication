#!/usr/bin/env python3
"""Exact finite checks for the comparative online martingale/physical-cover proof."""
from functools import lru_cache
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
import hashlib, json, random

counts={}
def check(k,test):
    if not test: raise AssertionError(k)
    counts[k]=counts.get(k,0)+1
rng=random.Random(38271)

def lab(h,x): return (h>>x)&1
@lru_cache(None)
def rank(C,dom):
    if not C: return -1
    best=0
    for x in dom:
        a=tuple(h for h in C if not lab(h,x))
        b=tuple(h for h in C if lab(h,x))
        if a and b:
            best=max(best,1+min(rank(a,dom),rank(b,dom)))
    return best
@lru_cache(None)
def witness(C,dom):
    r=rank(C,dom)
    if r==0: return (C[0],)
    for x in dom:
        a=tuple(h for h in C if not lab(h,x))
        b=tuple(h for h in C if lab(h,x))
        if min(rank(a,dom),rank(b,dom))>=r-1:
            return tuple(sorted(set(witness_level(a,dom,r-1)+witness_level(b,dom,r-1))))
    raise AssertionError('missing witness')
@lru_cache(None)
def witness_level(C,dom,r):
    if r==0: return (C[0],)
    for x in dom:
        a=tuple(h for h in C if not lab(h,x))
        b=tuple(h for h in C if lab(h,x))
        if min(rank(a,dom),rank(b,dom))>=r-1:
            return witness_level(a,dom,r-1)+witness_level(b,dom,r-1)
    raise AssertionError('missing witness level')
@lru_cache(None)
def physical_g(C,dom,x):
    W=witness(C,dom)
    bits={lab(h,x) for h in W}
    if len(bits)==1:return next(iter(bits))
    a=tuple(h for h in C if not lab(h,x))
    b=tuple(h for h in C if lab(h,x))
    return int(rank(b,dom)>rank(a,dom))
def ordinary_g(C,dom,x):
    a=tuple(h for h in C if not lab(h,x))
    b=tuple(h for h in C if lab(h,x))
    return int(rank(b,dom)>rank(a,dom))
def intersect(C,x,y): return tuple(h for h in C if lab(h,x)==y)
def masks(t): return product((0,1),repeat=t)

# All families of three binary coordinates, all 3-step input tapes and all masks.
dom=tuple(range(3)); families=[tuple(i for i in range(8) if mask>>i&1) for mask in range(1,256)]
for C in families:
    r=rank(C,dom); W=witness(C,dom)
    check('physical_witness',len(W)==2**r and rank(W,dom)==r and set(W)<=set(C))
    for x in dom:
        g=physical_g(C,dom,x)
        check('physical_label',any(lab(h,x)==g for h in W))
        opp=intersect(C,x,1-g)
        check('physical_drop',rank(opp,dom)<r)
    for b in C:
        for xs in product(dom,repeat=3):
            exp_pre=F();exp_flips=F();exp_out=F()
            for mask in masks(3):
                state=C; pre=flips=out=0
                for x,z in zip(xs,mask):
                    g=physical_g(state,dom,x); y=lab(b,x)
                    bad=(g!=y); pre+=bad
                    if bad and z:
                        new=intersect(state,x,y)
                        check('tracking_drop',b in new and rank(new,dom)<rank(state,dom))
                        state=new; flips+=1
                    else:out+=bad
                check('tracking_code_bound',flips<=r and out==pre-flips)
                if all(mask):check('tracking_full_mask_exact',out==0)
                probability=F(1,8)
                exp_pre+=probability*pre;exp_flips+=probability*flips;exp_out+=probability*out
            check('independent_mask_identity',exp_pre==2*exp_flips and exp_out<=2*r)

# Some non-half masks, four rounds.
for C in families[::17]:
    r=rank(C,dom)
    for b in C:
        for xs in ((0,1,2,0),(2,2,1,0),(1,0,1,2)):
            for q in (2,3,5):
                exp_pre=F();exp_flips=F();exp_out=F()
                for mask in masks(4):
                    state=C; pre=flips=out=0
                    for x,z in zip(xs,mask):
                        g=physical_g(state,dom,x);y=lab(b,x);bad=(g!=y);pre+=bad
                        if z and bad: state=intersect(state,x,y);flips+=1
                        else:out+=bad
                    probability=F(1,q)**sum(mask)*F(q-1,q)**(4-sum(mask))
                    exp_pre+=probability*pre;exp_flips+=probability*flips;exp_out+=probability*out
                check('nonhalf_mask_identity',exp_pre==q*exp_flips and exp_out<=q*r)

def run_code(C,xs,code,dom,ref):
    state=C;active=True
    ans=[]
    for t,x in enumerate(xs):
        W=witness(state,dom)
        g=physical_g(state,dom,x)
        forced=active and t in code
        if forced:
            pred=1-g; new=intersect(state,x,pred)
            if new:state=new
            else:state=(ref,);active=False
        else:pred=g
        ans.append((pred,W,forced))
    return ans
def diam(S,B,dom):
    return max(rank(S,tuple(x for x in dom if lab(a,x)!=lab(b,x))) for a in B for b in B)
for C in families[::9]:
    d=rank(C,dom);ref=C[0]
    for S in families[::11]:
        v=diam(S,C,dom)
        for xs in ((0,1,2,0),(2,0,1,2),(1,1,0,2)):
            for nflip in range(min(d,4)+1):
                for code in combinations(range(4),nflip):
                    outputs=run_code(C,xs,code,dom,ref)
                    for s in S:
                        last=None; learners={}; mistakes=0;intervals=0;forceds=0
                        for x,(pred,W,forced) in zip(xs,outputs):
                            if forced:
                                forceds+=1;mistakes+=int(pred!=lab(ref,x) and lab(s,x)==1)
                                last=None;learners={}
                                continue
                            if W!=last:
                                last=W;learners={};intervals+=1
                            check('code_actual_representative',any(lab(w,x)==pred for w in W))
                            if pred==lab(ref,x):continue
                            idx=next(i for i,w in enumerate(W) if lab(w,x)!=lab(ref,x))
                            D=tuple(z for z in dom if lab(W[idx],z)!=lab(ref,z))
                            check('repair_physical_region_rank',x in D and rank(S,D)<=v)
                            cur=learners.get(idx,S)
                            yh=ordinary_g(cur,D,x);y=lab(s,x)
                            mistakes+=yh!=y; learners[idx]=intersect(cur,x,y)
                            check('repair_source_retained',s in learners[idx])
                        check('repair_interval_budget',intervals<=d+1 and forceds<=d and mistakes<=(d+1)*(2**d+1)*v+d)

# Certified rational exponential bounds. Tail uses |z| <= 1 here.
def exp_bounds(z,n=24):
    z=F(z);term=F(1);s=term
    for i in range(1,n+1):
        term=term*z/i;s+=term
    t=abs(term*z/(n+1))
    ratio=abs(z)/(n+2)
    assert ratio<1
    rem=t/(1-ratio)
    return s-rem,s+rem
for i in range(1,513):
    lam=F(i,4096)
    for sig in (-1,1):
        a=2*sig*lam
        z=a-8*lam*lam
        _,u=exp_bounds(z)
        check('corrected_mgf_exponent',u<=1+a)
        for j in range(17):
            q=F(j,16)
            l2,_=exp_bounds(a*q)
            check('conditional_mgf_certificate',1-q+q*u<=l2 if q else (1-q+q*u==1))

# Actual Bayes conditional means, X-reference cancellation on finite path laws.
n=4; full=tuple(range(16));dom4=tuple(range(n));xs=(0,1,2,3)
for trial in range(160):
    S=tuple(sorted(rng.sample(full,rng.randint(2,16))))
    B=tuple(sorted(rng.sample(full,rng.randint(2,16))))
    weights={s:rng.randint(1,7) for s in S};total=sum(weights.values());ref=B[0]
    mass={}
    for s,w in weights.items():
        for t in range(n):
            key=(t,s&((1<<t)-1))
            old=mass.get(key,[0,0]);old[lab(s,t)]+=w;mass[key]=old
    regret=F();mxsum=F()
    for s,w in weights.items():
        ell=[sum(lab(b,x)!=lab(s,x) for x in xs) for b in B]
        bayes=0; X=[F() for _ in B]
        for t in range(n):
            a,c=mass[(t,s&((1<<t)-1))];p=F(c,a+c);y=lab(s,t)
            # actual deterministic Bayes decision, tie 0
            hy=int(p>F(1,2));bayes+=hy!=y
            pr0=p if not lab(ref,t) else 1-p
            lo=int(lab(ref,t)!=y)
            for i,b in enumerate(B):
                pi=p if not lab(b,t) else 1-p
                X[i]+=lo-int(lab(b,t)!=y)-(pr0-pi)
        regret+=F(w,total)*(bayes-min(ell));mxsum+=F(w,total)*max(X)
        bstar=B[ell.index(min(ell))]
        # full eligible tracking exactly reproduces conditional loss predictions.
        state=B; same=F()
        for t in range(n):
            g=physical_g(state,dom4,t);bval=lab(bstar,t)
            if g!=bval:state=intersect(state,t,bval);g=1-g
            a,c=mass[(t,s&((1<<t)-1))];p=F(c,a+c)
            check('full_cover_actual_prediction',g==bval)
            same+=(p if not g else 1-p)-(p if not bval else 1-p)
        check('full_cover_conditional_equality',same==0)
    check('bayes_reference_cancellation',regret<=mxsum)

# Physical binary tree and antichain source up to depth three.
for depth in (1,2,3):
    nodes=[p for l in range(1,depth+1) for p in product((0,1),repeat=l)]
    ind={p:i for i,p in enumerate(nodes)};nd=tuple(range(len(nodes)));allbits=(1<<len(nd))-1
    def anc(p,q):return len(p)<=len(q) and p==q[:len(p)]
    # enumerate actual antichains recursively instead of a potentially huge power set
    def ant(p):
        if len(p)==depth:return [(),(p,)]
        A=ant(p+(0,));B=ant(p+(1,))
        return [(p,)]+[a+b for a in A for b in B]
    ants=[a+b for a in ant((0,)) for b in ant((1,))]
    S=tuple(sorted(allbits^sum(1<<ind[p] for p in a) for a in ants))
    B=[];paths=list(product((0,1),repeat=depth))
    for p in paths:B.append(sum(1<<ind[p[:l]] for l in range(1,depth+1)))
    B=tuple(sorted(B))
    check('path_benchmark_rank',rank(B,nd)==depth)
    check('path_pair_diameter',diam(S,B,nd)==2)
    for p in paths:
        prefix=();qs=[];negative=[]
        for y in p:
            queried=prefix+(0,);qs.append(queried)
            if not y:negative.append(queried)
            prefix=prefix+((0 if y else 1),)
        hpath=sum(1<<ind[prefix[:l]] for l in range(1,depth+1))
        s=allbits^sum(1<<ind[q] for q in negative)
        check('path_actual_antichain',all(not anc(a,b) and not anc(b,a) for a,b in combinations(negative,2)))
        check('path_source_benchmark_witness',s in S and hpath in B and all(lab(s,ind[q])==y==lab(hpath,ind[q]) for q,y in zip(qs,p)))
    # Clear rank cache to avoid retaining large original families.
    rank.cache_clear();witness.cache_clear();witness_level.cache_clear();physical_g.cache_clear()

# v=1 cross-rectangle obstruction, three distinct right second coordinates.
pairs=list(product(range(3),repeat=2))
for a,b in combinations(pairs,2):
    if a[0]==b[0]:continue
    for right in combinations(pairs,3):
        if len({q[1] for q in right})<3:continue
        check('v1_cross_rectangle_obstruction',any(u[0]!=q[0] and u[1]!=q[1] for u in (a,b) for q in right))

# Exact decoy inequalities on generated fractional choices and long-horizon budgets.
for J in range(1,14):
    eps=F(1,2**(J+2))
    for trial in range(256):
        gain=F();trigger=False
        for t in range(J):
            # cover both gradual growth and arbitrary probabilities
            if trial%3==0:p=min(F(1),gain+eps)
            elif trial%3==1:p=min(F(1),gain+eps*F(rng.randint(0,8),8))
            else:p=F(rng.randint(0,16),16)
            if p>gain+eps:
                check('actual_decoy_positive_excess',p-gain>eps);trigger=True;break
            gain+=p
            check('decoy_safe_geometric',gain<=(2**(t+1)-1)*eps)
        if not trigger:check('actual_good_block_loss',J-gain>J-F(1,4))
for a in range(12,61):
    T=2**a;J=a//4;eps=F(1,2**(J+2))
    check('decoy_budget_guard',(T//J)*eps>=J and (2**J-1)*eps<F(1,4))

# Exact independent fair-walk maximum expectation; rational coarse bound.
for k in range(1,33):
    den=2**k
    for m in (1,2,3,5,9,16,32):
        ex=F()
        for a in range(1,k+1):
            # P(max >= a)
            cdf=sum(comb(k,j) for j in range(k+1) if 2*j-k<a)
            ex+=1-F(cdf,den)**m
        q=min(k*k,k*(1+m.bit_length()-1))
        check('fair_walk_maximum_lower',ex*ex>=F(q,256))
        check('fair_walk_maximum_upper',ex<=k)

# A certified summable geometric upper for dyadic chaining.
series=F()
for j in range(100):
    series+=(F(3,4)**j)*(j+2)
    check('dyadic_chain_series_guard',series<20)
check('dyadic_geometric_majorization',F(3,4)**2>=F(1,2))

out={'counts':dict(sorted(counts.items())),'total':sum(counts.values()),'seed':38271,
     'status':'all exact assertions passed'}
print(json.dumps(out,sort_keys=True,indent=2))
