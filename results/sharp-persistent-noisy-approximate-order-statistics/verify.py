#!/usr/bin/env python3
"""Exact controls for clean-bank persistent-filter and narrow-proxy rank transfer."""
from fractions import Fraction as F
from collections import Counter
from math import comb
import json

C=Counter()
def ck(v,name):
    assert v,name
    C[name]+=1

def error(p,d):
    assert d%2==1
    e=sum((F(comb(d,j))*p**j*(1-p)**(d-j) for j in range(d//2+1,d+1)),F(0))
    ck(e>0 and e<F(1,2),'exact_majority_probabilities')
    return e

def score_refs(sample,p,d):
    # All actual intra-bank edges once.  This deterministic tape is a possible
    # realization, not a random-performance claim.
    b=len(sample);cnt=[0]*b
    for i in range(b):
        for j in range(i+1,b):
            flip=((i*47+j*31+17)%p.denominator<p.numerator)
            cnt[i]+=int(flip);cnt[j]+=int(not flip)
            C['physical_sample_score_edges']+=1
    estimates=[1+(F(t)-p*(b-1))/(1-2*p) for t in cnt]
    order=sorted(range(b),key=lambda j:(abs(estimates[j]-F(b+1,2)),j))
    return sorted(sample[j] for j in order[:d])

def physical_cross(m,sample,proxies,t,eta,phase=0,burst=False):
    """Return actual and hypothetical majority labels. Every physical pair is
    one query; actual and ideal use exactly the same reversal vector.
    Ranks here are verifier truth, unavailable to the algorithm."""
    P=set(sample);R=set(proxies)
    assert len(P)==len(sample) and len(R)==len(proxies) and R<=P
    d=len(proxies);num,den=eta.numerator,eta.denominator
    ck(d%2==1 and den>num>0,'physical_proxy_bank')
    labels=[];idx=0;least=min(proxies);great=max(proxies)
    for j in range(1,m+1):
        if j in P:continue
        # The flip vector's majority-error indicator is exactly balanced;
        # individual comparison errors are literal distinct edge bits.
        err=((idx+phase+1)*num//den!=(idx+phase)*num//den)
        if burst and j<m//4:err=not err
        cnt=d//2+1 if err else max(0,d//2-1)
        yes=0;ideal=0
        for h,v in enumerate(proxies):
            flip=((h+idx)%d)<cnt
            yes+=int((j<v)^flip)
            ideal+=int((j<t)^flip)
            C['physical_fresh_cross_edges']+=1
        obs=int(yes>d//2);idb=int(ideal>d//2)
        ck(idb==int((j<t)^err),'literal_same_bits_ideal_majority')
        if j<least or j>great:
            ck(obs==idb,'physical_outside_span_exact_coupling')
        labels.append((j,obs,idb))
        idx+=1
    ck(len(labels)==m-len(P),'physical_complement_length')
    ck(len({v for v,_,_ in labels})*d==(m-len(P))*d,'physical_distinct_cross_pairs_by_row')
    ck(not (P&{v for v,_,_ in labels}),'physical_reference_discard_disjoint')
    return labels

# Verify exact sequential tail accounting with actual samples, reference-score
# selection, changing rank population, and literal original prefix counts.
def tail_case(n,k,r,p,B,pivot_stride):
    old=list(range(1,n+1));alpha=F(1);i=0
    bounds=(k-r,k+r)
    Dsum={u:F(0) for u in bounds};Esum={u:F(0) for u in bounds}
    discarded=set()
    while len(old)>8*k:
        m=len(old);d=7+2*i;eta=error(p,d)
        # Uniform-spaced deterministic sample; select references from actual
        # faulty score outcomes rather than grant true central ranks.
        sample=[1+(q*m)//B for q in range(B)]
        proxy=score_refs(sample,p,d)
        ck(min(proxy)>=F(30,100)*m and max(proxy)<=F(70,100)*m,'tail_actual_central_references')
        t=proxy[len(proxy)//2]
        ck(not (discarded&set(old)),'tail_previous_sample_edges_excluded')
        labels=physical_cross(m,sample,proxy,t,eta,phase=i*pivot_stride)
        kept=[old[j-1] for j,v,_ in labels if v]
        gone={old[j-1] for j in sample}
        ck(not gone.intersection(kept),'tail_all_reference_members_removed')
        discarded.update(gone)
        ck(F(20,100)*m<=len(kept)<=F(80,100)*m,'tail_actual_size_guard')
        alphap=alpha*(1-eta)
        for u in bounds:
            y=sum(v<=u for v in old);dropped=sum(v<=u for v in gone)
            ynew=sum(v<=u for v in kept)
            e=F(ynew)-(1-eta)*(y-dropped)
            Dsum[u]+=F(dropped)/alpha;Esum[u]+=e/alphap
            ck(F(ynew)/alphap==F(u)-Dsum[u]+Esum[u],'tail_exact_telescoping_prefix_survival')
            ck(F(ynew)/alphap==F(y)/alpha-F(dropped)/alpha+e/alphap,'tail_exact_increment')
            ck(all(j<min(proxy) for j,_,_ in labels if old[j-1]<=u),'tail_prefix_true_below_all_proxies')
        alpha=alphap;old=kept;i+=1
        C['tail_actual_steps']+=1
    x=alpha*k;s=F(r,2)
    if alpha>=F(99,100) and all(abs(F(sum(v<=u for v in old))/alpha-u)<=F(r,50) for u in bounds):
        C['tail_good_actual_exit']+=1
        for j in range(max(1,(x-s).__ceil__()),min(len(old),(x+s).__floor__())+1):
            ck(abs(old[j-1]-k)<=r,'tail_all_final_candidate_original_ranks')
    # Also direct identity remains regardless of the analytical event.
    for u in bounds:
        ck(F(sum(v<=u for v in old))/alpha==u-Dsum[u]+Esum[u],'tail_final_identity')
    ck(not discarded.intersection(old),'tail_clean_final_bank')
    return old,x,s

for n,k,r,B in ((220000,8000,900,127),(180000,6500,750,101),
                (300000,10000,1200,151),(90000,3500,420,61)):
    tail_case(n,k,r,F(1,10),B,11)

# Narrow proxy sample with a local contiguous cluster near its median,
# compensating by removing equally many ordinary sampled positions nearby.
def narrow_sample(m,t,d,stride):
    plain=set(range(stride,m+1,stride))
    prox=set(range(t-d//2,t+d//2+1))
    add=prox-plain
    rem=sorted(plain-prox,key=lambda j:(abs(j-t),j))[:len(add)]
    return sorted((plain-set(rem))|prox),sorted(prox)

def narrow_step(old,x,s,t,d,p,stride,phase=0,burst=False):
    m=len(old);a=s/1000;eta=error(p,d)
    sample,proxy=narrow_sample(m,t,d,stride)
    b=len(sample);f=F(b,m);P=set(sample)
    assert f<=F(1,100) and eta<=F(1,100)
    ck(max(proxy)-min(proxy)<=a,'narrow_actual_proxy_span')
    ck(min(proxy)>=F(30,100)*m and max(proxy)<=F(70,100)*m,'narrow_actual_central_proxy')
    labels=physical_cross(m,sample,proxy,t,eta,phase,burst)
    lows=[j for j,obs,idb in labels if obs]
    highs=[j for j,obs,idb in labels if not obs]
    actual_z=len(lows);ideal_z=sum(idb for _,_,idb in labels)
    th=1+(F(actual_z)-eta*(m-b))/((1-2*eta)*(1-f))
    Q=eta.denominator;e=eta.numerator
    low=high=ideal_low=below=above=sample_count=0;ii=0
    mxdel=mxideal=mxproxy=0
    # Measure all prefix deviations literally in rank order, integer-scaled.
    for u in range(1,m+1):
        if u in P:sample_count+=1
        else:
            j,ob,ib=labels[ii];ii+=1;assert j==u
            low+=ob;high+=1-ob;ideal_low+=ib
            if u<t:below+=1
            else:above+=1
        mxdel=max(mxdel,abs(sample_count*m-b*u))
        mxideal=max(mxideal,abs(ideal_low*Q-((Q-e)*below+e*above)))
        mxproxy=max(mxproxy,abs(low-ideal_low))
        C['narrow_literal_rank_prefixes']+=1
    good=F(mxdel,m)<=a and F(mxideal,Q)<=a and mxproxy<=a
    ck(mxproxy<=max(proxy)-min(proxy)+1,'narrow_literal_ambiguity_control')
    if good:
        ck(abs(th-t)<=4*a,'narrow_exact_debiased_rank')
    if abs(th-x)<=F(98,100)*s:
        if good:ck(abs(t-x)<=s,'narrow_actual_pivot_return')
        C['narrow_pivot_returns']+=1
        return None,good,'return'
    keep_low=th>x
    keep=lows if keep_low else highs
    if not F(29,100)*m<=th<=F(71,100)*m or not F(20,100)*m<=len(keep)<=F(80,100)*m:
        C['narrow_guard_abort']+=1
        return None,good,'reject'
    x0=(1-eta)*(1-f)*x if keep_low else (1-f)*(eta*(th-1)+(1-eta)*(x-th))
    xp=max(F(1),min(F(len(keep)),x0));sp=F(85,100)*s
    if x0!=xp:C['narrow_clipped_centers']+=1
    C['narrow_low_retained' if keep_low else 'narrow_high_retained']+=1
    if good:
        gt=(1-eta)*(1-f)*x if keep_low else (1-f)*(eta*(t-1)+(1-eta)*(x-t))
        ck(abs(xp-gt)<=13*a+1,'narrow_exact_clipped_center')
        # all required prefixes on the kept true side; denominator Q*m.
        j=0
        for u in range(1,m+1):
            if j<len(keep) and keep[j]==u:j+=1
            if (keep_low and u<t) or ((not keep_low) and u>=t):
                expected_num=((Q-e)*(m-b)*u if keep_low else
                    (m-b)*(e*(t-1)+(Q-e)*(u-t)))
                ck(abs(j*Q*m-expected_num)<=5*a*Q*m,'narrow_exact_affine_kept_prefix')
        for j in range(max(1,(xp-sp).__ceil__()),min(len(keep),(xp+sp).__floor__())+1):
            ck(abs(keep[j-1]-x)<=s,'narrow_all_retained_candidate_invariant')
        C['narrow_good_continuation']+=1
    if not good:C['narrow_bad_continuation']+=1
    chosen=[old[j-1] for j in keep]
    ck(not set(old[j-1] for j in sample).intersection(chosen),'narrow_discard_entire_sample')
    return (chosen,xp,sp),good,'retain'

m=260000;base=list(range(1,m+1));s=F(20000)
for d,p in ((7,F(1,10)),(9,F(1,12))):
    for x,t in ((F(1),m//2),(F(50001),m//2),(F(100003,1),m//2),
                (F(150001),m//2),(F(170003),m//2),
                (F(240000),m//2),(F(m),m//2),
                (F(m//2),m//2+11),(F(100001),int(m*.65))):
        narrow_step(base,x,s,t,d,p,200,t%13)
# Bad noise can alter labels; actual guards and cleanup still hold.
narrow_step(base,F(24000),s,m//2,7,F(1,10),200,burst=True)
narrow_step(base,F(240000),s,m//2,7,F(1,10),200,burst=True)
# Multi-step narrow phase: all final candidate ranks checked against ORIGINAL.
for kk,ss,ps in ((135000,22000,(55,45,53)),(36000,19000,(50,50,45))):
    old=list(range(1,360001));x=F(kk);s=F(ss);goodall=True
    for pct in ps:
        t=len(old)*pct//100
        state,good,kind=narrow_step(old,x,s,t,7,F(1,10),200)
        if state is None:break
        old,x,s=state
        goodall=goodall and good
        C['narrow_physical_recursive_steps']+=1
    if goodall:
        for j in range(max(1,(x-s).__ceil__()),min(len(old),(x+s).__floor__())+1):
            ck(abs(old[j-1]-kk)<=ss,'narrow_transitive_original_ranks')

# Sampling without replacement mgf bound: exact finite comparison using
# product (1 + p(z-1))^b versus actual hypergeometric polynomial.
for m in range(2,35):
    for u in range(1,m):
        for b in (1,max(1,m//3),m//2,m-1):
            for z in (F(2),F(3,2)):
                actual=sum((F(comb(u,j)*comb(m-u,b-j),comb(m,b))*z**j
                    for j in range(max(0,b-m+u),min(u,b)+1)),F(0))
                ck(actual<=(1+F(u,m)*(z-1))**b,'hypergeometric_mgf_exact')
ck(C['tail_actual_steps']>=8 and C['tail_good_actual_exit']>=2,'substantial_actual_tail_coverage')
ck(C['narrow_good_continuation']>=12 and C['narrow_pivot_returns']>0 and C['narrow_clipped_centers']>0 and C['narrow_physical_recursive_steps']>=3,'substantial_actual_narrow_coverage')
# Literal move-to-outside rank-window feasibility. Verify complete
# tournament likelihood lower for actual permutations and true edge changes.
from itertools import permutations
def truthmask(order,edges):
    rank={v:i for i,v in enumerate(order)}
    return sum(int(rank[u]<rank[v])<<j for j,(u,v) in enumerate(edges))
for n in range(3,8):
    orders=list(permutations(range(n)))
    edges=[(u,v) for u in range(n) for v in range(u+1,n)]
    truth={o:truthmask(o,edges) for o in orders}
    for lo in range(1,n):
        for hi in range(lo,n):
            w=hi-lo+1;pre=Counter()
            for order in orders:
                for j in range(lo,hi+1):
                    v=order[j-1];tmp=list(order);tmp.pop(j-1);tmp.insert(hi,v);moved=tuple(tmp)
                    ck(moved[hi]==v,'literal_moved_element_outside_window')
                    changes=(truth[order]^truth[moved]).bit_count()
                    ck(changes==hi+1-j and changes<=w,'literal_only_crossed_pair_truths_change')
                    pre[(moved,v)]+=1
                    if n<=5:
                        for obs in range(1<<len(edges)):
                            a=(truth[order]^obs).bit_count()
                            b=(truth[moved]^obs).bit_count()
                            # p=1/3, unnormalized masses 2^(correct count).
                            ck(2**(len(edges)-b+w)>=2**(len(edges)-a),'literal_full_tournament_likelihood')
            ck(len(pre)==len(orders),'literal_outside_image_order_count')
            for val in pre.values():
                ck(val==w,'literal_exact_move_preimages')
print(json.dumps({'exact_controls':dict(sorted(C.items())), 'total_controls':sum(C.values())},sort_keys=True,indent=2))
