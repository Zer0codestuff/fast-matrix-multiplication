#!/usr/bin/env python3
"""Finite exact controls for the abstract ordered-flag claims. No performance benchmark."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product, combinations
from random import Random
import json
from math import comb

stats=Counter()

def check(kind, cond=True):
    assert cond, kind
    stats[kind]+=1

def neighbors(base,word):
    masks=[0]*len(word)
    for i,(x,b) in enumerate(word):
        for j in range(i+1,len(word)):
            y,c=word[j]
            if x!=y and b!=c and (x,c) in base:
                masks[i]|=1<<j; masks[j]|=1<<i
    return masks

def independent(masks, chosen):
    v=sum(1<<j for j in chosen)
    return all(not (masks[j]&v) for j in chosen)

def triangle_free(masks):
    return all(not (masks[i]&masks[j]) for i in range(len(masks)) for j in range(i+1,len(masks)) if masks[i]>>j&1)

def alpha_exact(masks,weights):
    # Used only on short words.
    best=0
    for z in range(1<<len(masks)):
        val=sum(weights[i] for i in range(len(masks)) if z>>i&1)
        if val<=best: continue
        if all(not (masks[i]&z) for i in range(len(masks)) if z>>i&1): best=val
    return best

def low_setup(base,word,weights,D):
    byx=defaultdict(list); byb=defaultdict(list); w=Counter()
    for x,b in sorted(base): byx[x].append(b); byb[b].append(x)
    low={x for x in byx if len(byx[x])<=D}
    for i,(x,b) in enumerate(word):
        if x in low: w[x,b]+=weights[i]
    return byx,byb,low,w

def low_mask(base,word,low,chosen):
    return [i for i,(x,b) in enumerate(word) if x in low and b in chosen and sum(c in chosen for y,c in base if y==x)==1]

def low_ce(base,word,weights,D,physical=True):
    byx,byb,low,w=low_setup(base,word,weights,D)
    p=F(1,2*D); q=1-p; N=len(word)+len(base)+1
    B=2**20*N**6
    qfp=[B]
    for _ in range(D): qfp.append(qfp[-1]*q.numerator//q.denominator)
    for j in range(D+1): check('fixedpoint_low_power',abs(F(qfp[j],B)-q**j)<=F(8*D,B))
    state={x:[len(byx[x]),sum(w[x,b] for b in byx[x]),0,0] for x in low}
    bits={}
    def contribution(st,exact):
        r,S,c,T=st
        if c==0:
            if r==0:return F(0)
            return p*S*(q**(r-1) if exact else F(qfp[r-1],B))
        if c==1:return T*(q**r if exact else F(qfp[r],B))
        return F(0)
    def update(st,x,b,bit):
        r,S,c,T=st; r-=1; S-=w[x,b]
        if bit:
            if c==0: T=w[x,b]
            c=min(c+1,2)
        return [r,S,c,T]
    def exact_literal(assign):
        total=F(0)
        for i,(x,b) in enumerate(word):
            if x not in low:continue
            event={b:1}
            event.update((c,0) for c in byx[x] if c!=b)
            val=F(1)
            for k,bit in event.items():
                if k in assign:val*=int(assign[k]==bit)
                else:val*=p if bit else q
            total+=weights[i]*val
        return total
    init=exact_literal({}); prev=init
    for b in sorted(byb):
        rel=[x for x in byb[b] if x in low]
        candidates=[[update(state[x],x,b,bit) for x in rel] for bit in (0,1)]
        exact=[sum(contribution(st,True) for st in cs) for cs in candidates]
        appr=[sum(contribution(st,False) for st in cs) for cs in candidates]
        unchanged=sum(contribution(state[x],True) for x in state if x not in rel)
        for bit in (0,1):
            z=exact_literal(dict(bits,**{})|{b:bit})
            check('actual_low_conditional_states',z==exact[bit]+unchanged)
            check('fixedpoint_low_candidate',abs(appr[bit]-exact[bit])<=F(32*D*sum(weights),B))
        bit=int(appr[1]>appr[0]); bits[b]=bit
        for x,st in zip(rel,candidates[bit]):state[x]=st
        now=exact_literal(bits)
        check('low_monotone_approx',now>=prev-F(64*D*sum(weights),B)); prev=now
    chosen=low_mask(base,word,low,{b for b,v in bits.items() if v})
    value=sum(weights[i] for i in chosen)
    check('low_literal_value',value==prev and F(value)>=init-F(64*N*D*sum(weights),B))
    if physical:
        masks=neighbors(base,word);check('low_independent_exact',independent(masks,chosen))
    return chosen,init

def high_setup(base,word,weights,D):
    first={}; firstblock={}; byx=defaultdict(list); byb=defaultdict(list)
    for x,b in sorted(base):byx[x].append(b);byb[b].append(x)
    for i,(x,b) in enumerate(word):
        if x not in first:first[x]=i;firstblock[x]=b
    r=[]; counts=Counter();seen=set()
    for i,(x,b) in enumerate(word):
        if x not in seen:
            seen.add(x)
            for c in byx[x]: counts[c]+=1
        R={y for y in byb[b] if y!=x and y in first and first[y]<i}
        r.append(R)
        check('literal_blocker_count',len(R)==counts[b]-1)
    elig=[i for i in range(len(word)) if len(r[i])<=4*D]
    return first,firstblock,byx,byb,r,elig

def high_mask(word,R,eligible,chosen):
    return [i for i in eligible if word[i][0] in chosen and not (R[i]&chosen)]

def high_ce(base,word,weights,D):
    first,firstblock,byx,byb,R,eligible=high_setup(base,word,weights,D)
    p=F(1,8*D);q=1-p;N=len(word)+len(base)+1;B=2**20*N**6
    ufp=[B];lfp=[B]
    for _ in range(4*D):
        ufp.append(ufp[-1]*q.numerator//q.denominator)
        lfp.append(lfp[-1]*q.denominator//q.numerator)
    for k in range(4*D+1):
        check('fixedpoint_high_power',abs(F(ufp[k],B)-q**k)<=F(8*D,B) and abs(F(lfp[k],B)-q**(-k))<=F(8*D,B))
    ew={i:weights[i]*q**len(R[i]) for i in eligible}
    aw={i:weights[i]*F(ufp[len(R[i])],B) for i in eligible}
    lists=defaultdict(list); es=Counter();as_=Counter()
    for i in eligible:lists[word[i]].append(i);es[word[i]]+=ew[i];as_[word[i]]+=aw[i]
    # status None / first owner / resolved, rejected count, pending exact & approx sums,
    # pending pointer and settled weight.
    states={b:[None,0,sum(es[x,b] for x in byb[b]),sum(as_[x,b] for x in byb[b]),0,0] for b in byb}
    bits={}
    def literal(assign,b=None):
        out=F(0)
        for i in eligible:
            x,C=word[i]
            if b is not None and b!=C:continue
            event={x:1}|{y:0 for y in R[i]};v=F(1)
            for y,bit in event.items():
                if y in assign:v*=int(assign[y]==bit)
                else:v*=p if bit else q
            out+=weights[i]*v
        return out
    def powers(t,S,exact):
        if not S:return F(0)
        check('live_count_exponent',0<=t<=4*D)
        return S*(q**(-t) if exact else F(lfp[t],B))
    init=literal({});prev=init
    for x in sorted(first,key=first.get):
        candidat={}; exact=[F(0),F(0)]; appr=[F(0),F(0)]
        for b in byx[x]:
            st=states[b];z,t,S,A,pos,settled=st
            # Settle the selected owner's intervening copies.
            if z is not None and z!=-1:
                ids=lists[z,b]
                while pos<len(ids) and ids[pos]<first[x]:
                    i=ids[pos];S-=ew[i];A-=aw[i];settled+=weights[i];pos+=1
                    check('literal_settled_guard',all(bits.get(y)==0 for y in R[i]) and bits[z]==1)
                st[:]=[z,t,S,A,pos,settled]
            if z is None:
                ee=es[x,b];aa=as_[x,b]
                nxt0=[None,t+1,S-ee,A-aa,0,settled]
                nxt1=[x,t,ee,aa,0,settled]
                ex0=settled+p*powers(t+1,S-ee,True)
                ex1=settled+powers(t,ee,True)
                ap0=settled+p*powers(t+1,A-aa,False)
                ap1=settled+powers(t,aa,False)
            elif z==-1:
                nxt0=nxt1=st[:];ex0=ex1=ap0=ap1=F(settled)
            else:
                nxt0=[z,t+1,S,A,pos,settled]
                nxt1=[-1,t,0,0,0,settled]
                ex0=settled+powers(t+1,S,True);ex1=settled
                ap0=settled+powers(t+1,A,False);ap1=settled
            for bit,ex,ap in [(0,ex0,ap0),(1,ex1,ap1)]:
                check('actual_high_conditional_block',ex==literal(bits|{x:bit},b))
                exact[bit]+=ex;appr[bit]+=ap
            candidat[b]=[nxt0,nxt1]
        for bit in (0,1):check('fixedpoint_high_candidate',abs(exact[bit]-appr[bit])<=F(32*D*sum(weights),B))
        bit=int(appr[1]>appr[0]);bits[x]=bit
        for b,cs in candidat.items():states[b]=cs[bit]
        now=literal(bits)
        check('high_monotone_approx',now>=prev-F(64*D*sum(weights),B));prev=now
    chosen=high_mask(word,R,eligible,{x for x,bit in bits.items() if bit})
    val=sum(weights[i] for i in chosen)
    check('high_literal_value',val==prev and F(val)>=init-F(64*N*D*sum(weights),B))
    check('high_independent_exact',independent(neighbors(base,word),chosen))
    return chosen,init,R

def full(base,word,weights,small=False):
    if not word or not sum(weights):return
    stats['words']+=1
    n=len(word);m=len(base);W=sum(weights)
    D=1
    while D**3<m:D+=1
    masks=neighbors(base,word)
    tf=triangle_free(masks)
    low,le=low_ce(base,word,weights,D)
    high,he,R=high_ce(base,word,weights,D)
    # Directly enumerate the actual random choice events on small instances.
    xs=sorted(set(x for x,b in word));ys=sorted(set(b for x,b in base))
    byx,byb,lset,w=low_setup(base,word,weights,D)
    if small:
        pp=F(1,2*D);s=F(0)
        for bits in product((0,1),repeat=len(ys)):
            chosen={y for y,b in zip(ys,bits) if b};out=low_mask(base,word,lset,chosen)
            check('literal_low_masks',independent(masks,out))
            s+=sum(weights[i] for i in out)*pp**sum(bits)*(1-pp)**(len(bits)-sum(bits))
        check('literal_low_expectation',s==le)
        pp=F(1,8*D);s=F(0);eligible=[i for i in range(n) if len(R[i])<=4*D]
        for bits in product((0,1),repeat=len(xs)):
            chosen={x for x,b in zip(xs,bits) if b};out=high_mask(word,R,eligible,chosen)
            check('literal_high_masks',independent(masks,out))
            s+=sum(weights[i] for i in out)*pp**sum(bits)*(1-pp)**(len(bits)-sum(bits))
        check('literal_high_expectation',s==he)
    if not tf:return
    stats['triangle_free_words']+=1
    # Verify both sides of (1), and literal forward neighborhoods.
    first={}
    for i,(x,b) in enumerate(word):first.setdefault(x,i)
    bank=[];debit=0
    for x,i in first.items():
        b=word[i][1];out=[j for j in range(i+1,n) if masks[i]>>j&1]
        check('physical_earliest_neighbor_independent',independent(masks,out));bank.append(out)
        U=sum(weights[j] for j in out);V=sum(weights[j] for j in range(n) if word[j][1]==b);debit+=U+V
    check('weighted_blocker_debit',sum(weights[i]*len(R[i]) for i in range(n))<=debit)
    for side in (0,1):
        for v in set(f[side] for f in word):bank.append([i for i in range(n) if word[i][side]==v])
    largest=max(bank,key=lambda t:sum(weights[i] for i in t))
    if 4*D*sum(weights[i] for i in largest)>=W:
        out=largest;stats['endpoint_or_neighbor_branch']+=1
    elif 2*sum(weights[i] for i,(x,b) in enumerate(word) if x in lset)>=W:
        out=low;stats['low_branch']+=1
    else:
        ids=[i for i,(x,b) in enumerate(word) if x not in lset]
        rest=[word[i] for i in ids];ww=[weights[i] for i in ids]
        redbase={(x,b) for x,b in base if x not in lset}
        got,exp,RR=high_ce(redbase,rest,ww,D)
        check('high_expected_bound',exp>=F(W,64*D))
        out=[ids[i] for i in got];stats['high_branch']+=1
    check('literal_full_independent_bound',independent(masks,out) and 128*D*sum(weights[i] for i in out)>=W)
    if small:
        A=alpha_exact(masks,[1]*n)
        check('actual_small_alpha',128*D*A>=n)
        if len(set(word))==n==m:
            K=max(1,n//(16*A))
            xx=Counter(x for x,b in base);yy=Counter(b for x,b in base)
            tail={(x,b) for x,b in base if xx[x]>K and yy[b]>K}
            check('literal_trimming_debit',n-len(tail)<=8*K*A)
            check('literal_trimming_sizes',len(set(x for x,b in tail))*(K+1)<=n and len(set(b for x,b in tail))*(K+1)<=n)

rng=Random(20261230)
# All 2-by-3 bases, all complete orders, and selected partial/repeated words.
E=list(product(range(2),range(3)))
for bitmask in range(1,1<<len(E)):
    base={E[i] for i in range(len(E)) if bitmask>>i&1}
    fs=sorted(base)
    for word in permutations(fs):full(base,list(word),[1]*len(word),True)
    for z in range(8):
        word=[rng.choice(fs) for _ in range(rng.randint(1,8))]
        full(base,word,[rng.randint(0,7) for _ in word],True)
# Random explicit bases with arbitrary support; exact selector checks also on non-triangle-free words.
for _ in range(700):
    a=rng.randint(2,5);b=rng.randint(2,5)
    base={(x,y) for x in range(a) for y in range(b) if rng.random()<.45}
    if not base:continue
    fs=sorted(base);word=[rng.choice(fs) for i in range(rng.randint(1,11))]
    full(base,word,[rng.randint(0,16) for i in word],len(word)<=8)
# Explicit affine point-line sets at small primes, all choices of point order and some interleavings.
# Full and partial lifts are literal, not inferred from a missing cross edge.
for q in (2,3,5,7):
    base={(x*q+y,a*q+((y-a*x)%q)) for x in range(q) for y in range(q) for a in range(q)}
    fs=sorted(base)
    for mult in (1,2,3):
        word=[e for e in fs for k in range(mult)]
        # Avoid quadratic/exponential tests on large words, but preserve full actual base in samples.
        if len(word)>60:
            for _ in range(9):
                small=rng.sample(word, min(30,len(word)))
                full(base,small,[rng.randint(1,5) for _ in small])
        else:full(base,word,[1]*len(word))
# Force high-bank reasoning even when convenient heavy witnesses short-circuit the macro extractor.
for q in (2,3,5):
    base={(x*q+y,a*q+((y-a*x)%q)) for x in range(q) for y in range(q) for a in range(q)}
    word=sorted(base)
    if len(word)>80:word=rng.sample(word,80)
    D=1
    while D**3<len(base):D+=1
    high_ce(base,word,[1]*len(word),D)
    stats['forced_full_size_guard']+=1
# Nontrivial whole-compiler branch controls: separated components keep the actual
# endpoint and earliest-neighbor witnesses below the global cutoff. Each component
# with two points is complete bipartite on the two point bundles minus equal blocks.
for components,width,expect in [(15,3,'low_branch'),(30,16,'high_branch')]:
    base={(2*c+x,width*c+b) for c in range(components) for x in range(2) for b in range(width)}
    word=sorted(base)
    before=stats[expect]
    full(base,word,[1]*len(word))
    check('actual_nontrivial_macro_branch',stats[expect]==before+1)
# Actual incomplete word with hidden cross edges, in a large enough bank to force
# the high branch. Possible incidence and physical copy banks are distinct.
components,width=180,64
base={(x,width*x+b) for x in range(components) for b in range(width)}
word=[(x,width*x+x%width) for x in range(components)]
before=stats['high_branch'];full(base,word,[1]*len(word))
check('actual_nontrivial_partial_branch',stats['high_branch']==before+1)
print(json.dumps(dict(sorted(stats.items())),sort_keys=True,indent=2))
