#!/usr/bin/env python3
"""Finite exact guards for fresh discarded-core and local confidence-sweep mechanisms."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import isqrt, ceil
import random, json
rng=random.Random(6061627)
checks=Counter()
def ck(name, test):
    assert test, name
    checks[name]+=1
def maxdis(a):
    rank={x:j for j,x in enumerate(sorted(a),1)}
    return max((abs(i-rank[x]) for i,x in enumerate(a,1)),default=0)
def blocks(n,q):
    b=n//q
    if not b: return [(0,n)]
    return [(j*q,(j+1)*q if j+1<b else n) for j in range(b)]
def local_exact(keys,P):
    n=len(keys); out=[]; B=max(1,P)
    for i in range(0,n,B):
        j=min(n,i+B); l=max(0,i-2*P); h=min(n,j+2*P)
        z=sorted(range(l,h),key=lambda a:(keys[a],a))
        out.extend(z[i-l:j-l])
    return out
# Literal score sorting/extraction including ties; no sorting assumption.
for n in range(1,8):
    for P in [0,1,2]:
        for ds in product(range(-P,P+1),repeat=n):
            keys=[i+x for i,x in enumerate(ds)]
            expected=sorted(range(n),key=lambda a:(keys[a],a))
            actual=local_exact(keys,P)
            ck('local_exact_extraction',actual==expected)
            ck('local_position_radius',all(abs(i-z)<=2*P for i,z in enumerate(actual)))
# Exact independent conditional sample deletion mgf (u=2,3) on arbitrary blocks.
for n in range(2,9):
    for q in range(1,n+1):
        bs=blocks(n,q)
        choices=list(product(*[range(l,h) for l,h in bs]))
        for mask in range(1<<n):
            t=mask.bit_count()
            for u in (2,3):
                got=F(sum(u**sum((mask>>i)&1 for i in ch) for ch in choices),len(choices))
                rhs=F(1);mu=F(0)
                for l,h in bs:
                    a=sum((mask>>i)&1 for i in range(l,h))
                    rhs*=1+F((u-1)*a,h-l);mu+=F(a,h-l)
                ck('adaptive_deletion_conditional_mgf',got==rhs)
                ck('adaptive_deletion_mean_bound',mu<=F(t,q))
# Centered count exact expectation and signed drift for every short truth tape.
for n in range(1,7):
    p=F(1,5); gamma=1-2*p
    weights=[p**e.bit_count()*(1-p)**(n-e.bit_count()) for e in range(1<<n)]
    for t in range(1<<n):
        expect=sum(w*F((t^e).bit_count()-p*n,gamma) for e,w in enumerate(weights))
        ck('centered_sample_count_exact_mean',expect==t.bit_count())
        for r in range(n+1):
            anomalies=(t^((1<<r)-1)).bit_count()
            for k in range(n+1):
                sg=1 if k>=r else -1; l=min(r,k);h=max(r,k)
                c=((t>>l)&((1<<(h-l))-1)).bit_count()
                drift=sg*gamma*(2*c-(h-l))
                ck('fallback_fixed_interval_signed_drift',drift<=-gamma*(h-l)+2*gamma*anomalies)
# Sampled restriction bound / literal centered rank calculation at p=0; clipped windows.
for n in range(2,8):
    for perm in permutations(range(n)):
        d=maxdis(perm)
        for q in (2,3):
            bs=blocks(n,q)
            for ch in product(*[range(l,h) for l,h in bs]):
                J=[perm[i] for i in ch]
                X=set(J); survivors=[x for x in perm if x not in X]
                sr={x:j for j,x in enumerate(sorted(J),1)}
                W=ceil(2*d/q)+3
                ck('sample_restriction_radius',maxdis(J)<=W)
                for j,x in enumerate(J,1):
                    l=max(1,j-W);h=min(len(J),j+W)
                    z=l+sum(y<x for y in J[l-1:h])
                    ck('actual_sample_window_true_rank',z==sr[x])
                origblock={perm[i]:j for j,(l,h) in enumerate(bs,1) for i in range(l,h)}
                for x in survivors:
                    r=sum(y<x for y in J)
                    ck('survivor_initial_count_bracket',abs(r-origblock[x])<=W)
                # Literal survivor compaction and exact rank-count flatten, arbitrary tie by ID.
                direct=[perm[i] for j,(l,h) in enumerate(bs) for i in range(l,h) if i!=ch[j]]
                ck('deterministic_block_compaction',direct==survivors)
                rkeys={x:sum(y<x for y in J) for x in survivors}
                actual=sorted(survivors,key=lambda x:(rkeys[x],-x))
                # An inverted pair shares count, hence contains no intermediate anchor.
                for i,x in enumerate(actual):
                    for y in actual[i+1:]:
                        if x>y:
                            ck('survivor_count_inversion_guard',not any(y<z<x for z in J))
# Literal pure/ambiguous chunk bank and multi-way transition search.
def grid(n,D,lam):
    P=2*D+lam+2
    return P,[(i,min(n,i+lam)) for i in range(0,n-lam+1,P)]
def multiway(labels,fan):
    l=-1; h=len(labels)
    while h-l>1:
        # Interior equally spaced indices; include all if short.
        z=h-l-1
        if z<=fan: piv=list(range(l+1,h))
        else: piv=sorted(set(l+(h-l)*j//(fan+1) for j in range(1,fan+1)))
        assert piv and l<piv[0]<=piv[-1]<h
        ss=[l]+piv+[h]; below=[l]+[i for i in piv if labels[i]]
        newl=max(below);newh=ss[ss.index(newl)+1]
        ck('actual_multiway_shrink',newh-newl<h-l)
        l,h=newl,newh
    return h
for rep in range(600):
    n=rng.randrange(2,150); width=rng.randrange(1,9)
    a=list(range(n))
    for l in range(0,n,width):
        z=a[l:l+width];rng.shuffle(z);a[l:l+width]=z
    D=maxdis(a); lam=rng.randrange(1,9);P,ps=grid(n,D,lam)
    for r in {0,n,rng.randrange(n+1),rng.randrange(n+1),rng.randrange(n+1)}:
        # True cut r = #elements below inserted object; labels below=1.
        true=[int(x<r) for x in a]
        bad=[];fixed=[]
        for j,(l,h) in enumerate(ps):
            # Declare ambiguous by positional certificate, not actual observed signs.
            if h<=r-D:
                ck('true_pure_left',all(true[l:h])); fixed.append(1)
            elif l>=r+D:
                ck('true_pure_right',not any(true[l:h]));fixed.append(0)
            else: bad.append(j);fixed.append(None)
        ck('at_most_one_ambiguous_grid_chunk',len(bad)<=1)
        for vals in product((0,1),repeat=len(bad)):
            labels=fixed[:]
            for j,u in zip(bad,vals):labels[j]=u
            ck('monotone_grid_despite_ambiguous',all(x>=y for x,y in zip(labels,labels[1:])))
            h=multiway(labels,max(2,lam))
            answer=ps[h][0] if h<len(ps) else n
            ck('sample_count_error_from_grid',abs(answer-r)<=4*P+2*lam)
# Validation: all possibilities on impure chunks, both endpoint sentinel extensions.
for rep in range(400):
    n=rng.randrange(4,110);w=rng.randrange(1,8);a=list(range(n))
    for l in range(0,n,w):
        z=a[l:l+w];rng.shuffle(z);a[l:l+w]=z
    D=max(1,maxdis(a)); lam=rng.randrange(1,D+1); A=2
    for r in {0,n,rng.randrange(n+1)}:
        def truth(i):
            if i<1:return 1
            if i>n:return 0
            return int(a[i-1]<r)
        for c in range(n+1):
            left=[truth(i) for i in range(c-(A+4)*D,c-(A+4)*D+lam)]
            right=[truth(i) for i in range(c+(A+4)*D,c+(A+4)*D+lam)]
            ls=[left[0]] if len(set(left))==1 else [0,1]
            rs=[right[0]] if len(set(right))==1 else [0,1]
            for u,v in product(ls,rs):
                accept=u==1 and v==0
                ck('validation_accept_good_coarse',abs(c-r)>A*D or accept)
                ck('validation_reject_far_coarse',abs(c-r)<=(A+7)*D+3 or not accept)
                if accept:
                    lo=max(0,c-(A+10)*D-5);hi=min(n,c+(A+10)*D+5)
                    ck('valid_interval_contains_true_cut',lo<=r<=hi)
                    ck('valid_interval_contains_all_anomalies',all(lo<i<=hi for i in range(1,n+1) if truth(i)!=int(i<=r)))
# Global shadow-block offset, overlap, deterministic rank-error transfer.
for n in range(1,9):
    for a in permutations(range(n)):
        d=maxdis(a)
        for l,h in blocks(n,3):
            b=max(0,l-2*d-2);e=min(n,h+2*d+2)
            ss=a[b:e];rank={x:j for j,x in enumerate(sorted(ss),1)}
            for x in a[l:h]:
                ck('shadow_global_offset_exact',b+rank[x]==x+1)
# Two core rank-map and backbone insertion for arbitrary approximate labels; verify direct norm transfer.
for rep in range(1000):
    n=rng.randrange(8,100); ids=list(range(n));rng.shuffle(ids)
    H=[set(ids[:n//2]),set(ids[n//2:])]
    C=[sorted(rng.sample(sorted(h),rng.randrange(max(1,len(h)//2),len(h)+1))) for h in H]
    cr=[x for x in C[0]+C[1]];cc=sorted(cr)
    order=cc[:];d=rng.randrange(1,7)
    for l in range(0,len(order),d):
        z=order[l:l+d];rng.shuffle(z);order[l:l+d]=z
    d=maxdis(order)
    cp={x:j for j,x in enumerate(order,1)};tr={x:j for j,x in enumerate(cc,1)}
    for i in (0,1):
        ref=C[1-i];hats=[0]+sorted(cp[x] for x in ref);f=[0]+[tr[x] for x in ref]
        for j in range(len(f)):
            ck('combined_core_sorted_position_map',abs(hats[j]-f[j])<=d)
        G=max((f[j+1]-f[j] for j in range(len(f)-1)),default=0)
        G=max(G,len(cc)-f[-1]+1)
        for x in H[i]-set(C[i]):
            r=sum(y<x for y in ref); rb=sum(y<x for y in cc)
            for est in range(max(0,r-2),min(len(ref),r+2)+1):
                ck('combined_core_external_count_transfer',abs(hats[est]-rb)<=d+G*(abs(est-r)+1))
# Large symbolic-size deterministic geometric schedule, integer roots.
def ceilpow78(d):
    a=d**7;lo=1;hi=d
    while lo<hi:
        m=(lo+hi)//2
        if m**8>=a:hi=m
        else:lo=m+1
    return lo
for exponent in [8,16,32,64,96,128,192,256,512,1024,1536,2048]:
    N=1<<exponent; L=exponent+1; d=N; m=N; sums=0;qs=F(0);count=0
    while d>=L**8:
        q=isqrt(d);q+=q*q<d
        ck('large_schedule_has_two_blocks',m>=2*q)
        qs+=F(1,q);m-=m//q;sums+=d.bit_length();count+=1
        new=ceilpow78(d)
        ck('exact_power_progress_ceiling',(new-1)**8<d**7<=new**8)
        ck('large_schedule_strict_progress',new<d)
        d=new
    ck('large_schedule_dense_survivors',m*2>=N)
    ck('large_schedule_reciprocal_small',qs<F(1,100))
    ck('large_schedule_sum_width_logs',sums<=10*(exponent+1))
    ck('large_schedule_num_rounds',count<=12*(exponent.bit_length()+1))
result={'scope':'Finite exact controls, no hardware timing or asymptotic probability simulation.', 'checks':dict(sorted(checks.items())), 'exact_total':sum(checks.values()),'seed':6061627}
print(json.dumps(result,sort_keys=True,indent=2))
