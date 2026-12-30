#!/usr/bin/env python3
"""Exact physical/combinatorial tests for localization, padding, disjoint
sampling and fresh candidate verification; not tests of asymptotic claims."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, combinations, product
from math import comb
from random import Random
import json

C=Counter()
def ck(v,name):
    assert v,name
    C[name]+=1

def components(sig,L):
    n=len(sig);inv=[0]*n
    for i,j in enumerate(sig):inv[j]=i
    jumps=[(min(i,j),max(i,j),i,j) for i,j in enumerate(sig) if abs(i-j)>=L]
    ordered=sorted(jumps);groups=[]
    for a,b,i,j in ordered:
        if not groups or a>groups[-1][1]+1:groups.append([a,b,[(a,b,i,j)]])
        else:groups[-1][1]=max(groups[-1][1],b);groups[-1][2].append((a,b,i,j))
    for a,b,jj in groups:
        t=b-a+1
        # Boundary cleanliness: no long jump crosses either cut.
        ck(all(not (u<a<=v or u<=b<v) for u,v,_,_ in jumps),'component_no_long_boundary_cross')
        S=sorted(inv[a:b+1]);Dphys=sum(abs(sig[u]-u) for u in S)
        Dind=sum(abs(sig[u]-(a+j)) for j,u in enumerate(S))
        chosen=[]
        for u,v,i,j in sorted(jj,key=lambda z:(-(z[1]-z[0]),z[0],z[1])):
            if all(v<uu or u>vv for uu,vv,_,_ in chosen):chosen.append((u,v,i,j))
        ck(t<=6*sum(v-u for u,v,_,_ in chosen),'literal_disjoint_vitali_cover')
        covered=set()
        for u,v,i,j in chosen:
            d=v-u
            cross=range(i,j) if i<j else range(j+1,i+1)
            cross=set(cross)
            ck(len(cross)==d and not covered.intersection(cross),'literal_disjoint_crossed_positions')
            covered|=cross
            # gamma=2/5, l=floor(gamma*d/8)=floor(d/20)
            ell=d//20
            outside=[inv[z] for z in cross if inv[z]<u-ell or inv[z]>v+ell]
            if len(outside)>ell:
                ck(sum(abs(sig[q]-q) for q in outside)>=(ell+1)**2,'literal_nonrare_mass')
        if t>=2*L+1:
            ck(all(a-L<=u<=b+L for u in S),'component_extended_membership')
            ck(set(range(a+L,b-L+1))<=set(S),'component_core_membership')
            for j,u in enumerate(S):
                ck(abs(u-(a+j))<=L,'component_boundary_position_limit')
                if a+L<=a+j<=b-L:
                    ck(u==a+j,'component_exact_balanced_core_alignment')
            ck(sum(abs(u-(a+j)) for j,u in enumerate(S))<=2*L*L,'component_boundary_mismatch_sum')
            ck(Dphys<=Dind+2*L*L,'component_physical_induced_displacement')
        for u,v,i,j in jj:
            ck(a<=i<=b and a<=j<=b,'component_jump_belongs')

for n in range(2,9):
    for sig in permutations(range(n)):
        for L in range(1,n):components(sig,L)
# Actual longer jumps with nonzero l and controlled boundary strips.
rng=Random(1701)
for n in (31,64,127,256):
    perms=[list(range(n-1,-1,-1))]
    for shift in (1,n//4,n//2,n-1):perms.append([(i+shift)%n for i in range(n)])
    for _ in range(20):
        q=list(range(n));rng.shuffle(q);perms.append(q)
    for sig in perms:
        for L in (1,2,5,10,20,max(1,n//4),max(1,n//3)):components(sig,L)

# Local rare-event implication from actual noisy orientation signs of a
# moved vertex. Use all sign vectors on small permutations.
for n in range(2,7):
    for sig in permutations(range(n)):
        inv=[0]*n
        for i,j in enumerate(sig):inv[j]=i
        for i,j in enumerate(sig):
            if i==j:continue
            d=abs(i-j);u,v=sorted((i,j));ell=d//20
            pos=range(i,j) if i<j else range(j+1,i+1)
            B=[inv[z] for z in pos]
            outside=sum(q<u-ell or q>v+ell for q in B)
            other=[q for q in range(n) if q!=i]
            for bits in product((0,1),repeat=n-1):
                # bits=1 when the noise oracle says i precedes q.
                ob=dict(zip(other,bits))
                favor=sum((1-ob[q]) if i<j else ob[q] for q in B)
                if 2*favor>=d and outside<=ell:
                    wrong=sum((1-ob[q]) for q in range(i+1,min(n,j+ell+1))) if i<j else sum(ob[q] for q in range(max(0,j-ell),i))
                    ck(2*wrong>=d-4*ell,'rare_jump_literal_wrong_edge_implication')

# Verify averaging identity and valid real-window padding combinatorially.
for m in range(2,5):
    N=2*m
    for sig in permutations(range(N)):
        dis=[abs(j-i) for i,j in enumerate(sig)]
        inv=[0]*N
        for i,j in enumerate(sig):inv[j]=i
        for k in range(m):
            for R in range(1,N):
                count=sum(abs(inv[k+s]-(k+s))>=R for s in range(m+1))
                ck(count<=sum(v>=R for v in dis),'padding_target_window_average_bound')
                if R<=k and k+R<m:
                    for s in range(m+1):
                        z=inv[k+s]
                        if abs(z-(k+s))<=R:
                            ck(s<=z<s+m and abs(z-s-k)<=R,'padding_literal_real_output_rank')
for m in range(1,4):
    all_labels=list(permutations(range(2*m)))
    for offset in range(m+1):
        # The real labels are 0..m-1, dummies m..2m-1.
        order=list(range(m,m+offset))+list(range(m))+list(range(m+offset,2*m))
        bank={tuple(lab[p] for p in order) for lab in all_labels}
        ck(len(bank)==len(all_labels),'padding_uniform_relabeling_every_true_order')
for m in range(5,51):
    for t in range(1,m//2):
        for x2 in range(2,2*m+1):
            x=F(x2,2);j=max(t+1,min(m-t,int(x+F(1,2))))
            ck(abs(j-x)<=t+1 and j-t>=1 and j+t<=m,'padding_clip_inside_real_interval')

# Deterministic path accounting for a generalized stop threshold:
# every accepted retention size is <=.8 preceding size.
for n in (1000,10000,100000):
    for k in (15,70,315):
        for r in (1,2,5):
            B=17;M=max(8*k,F(50*k*B,r))
            sizes=[];m=n
            while m>M:
                sizes.append(m);m=(3*m)//4
            if sizes:
                z=sum((F(B*(k+r),s) for s in sizes),F(0))
                ck(z<=F(5*B*(k+r),M),'tail_stop_cumulative_deletion_mean_bound')

# Exact disjoint-group union distribution: enumerate uniform permutation
# allocation, choose arbitrary group indices, verify union is uniform.
n=8;b=2;G=4
sets=[(0,),(1,3),(0,2,3)];bank=[Counter() for _ in sets]
for o in permutations(range(n)):
    gs=[o[j*b:(j+1)*b] for j in range(G)]
    kk=4;rr=1;K=1;R=0
    lower=kk-rr-1;upper=kk+rr
    badl=[];badu=[]
    for j,g in enumerate(gs):
        sl=sum(v+1<=lower for v in g);su=sum(v+1<=upper for v in g)
        if sl>=K-R:badl.append(j)
        if su<K+R:badu.append(j)
        if sl<K-R and su>=K+R:
            for rank in range(K-R,K+R+1):
                ck(kk-rr<=sorted(g)[rank-1]+1<=kk+rr,'group_literal_good_rank_window')
    for bad,cut,is_low in ((badl,lower,True),(badu,upper,False)):
        U=[v for j in bad for v in gs[j]]
        count=sum(v+1<=cut for v in U)
        ck(count==sum(sum(v+1<=cut for v in gs[j]) for j in bad),'group_literal_union_bad_count')
        if is_low:ck(count>=len(bad)*(K-R),'group_same_side_lower_sum')
        else:ck(count<len(bad)*(K+R) or not bad,'group_same_side_upper_sum')
    for z,js in enumerate(sets):bank[z][tuple(sorted(v for j in js for v in gs[j]))]+=1
for js,counts in zip(sets,bank):
    ck(len(counts)==comb(n,len(js)*b) and len(set(counts.values()))==1,'group_union_uniform_without_replacement')

# Local target/radius rounding and mean-deviation margins, using a feasible
# large fixed scale but no floating point.
scale=2000
for n in (10**5,10**7,10**10):
    for k in (100,1000,10000,n//4,n//2):
        if k>n//2:continue
        for r in (1,max(1,k//100),max(1,k//16),k//8):
            m=(scale*n*k+r*r-1)//(r*r)
            if m>n:continue
            K=m*k//n;R=m*r//(4*n)
            ck(1<=R<=K//8 and K<=m//2,'group_rounded_local_rank_radius')
            ck(F(R)>=F(scale*k,8*r),'group_radius_scale')
            low_mean=F(m*(k-r-1),n);upper_mean=F(m*(k+r),n)
            ck(K-R-low_mean>=F(m*r,2*n),'group_lower_count_gap_after_rounding')
            ck(upper_mean-(K+R)>=F(m*r,2*n),'group_upper_count_gap_after_rounding')
            ck(F(K,R*R)>=F(1,scale*4) and F(K,R*R)<=F(128,scale),'group_constant_dense_A0')

# Actual distinct fresh comparisons across a fixed reference/trial split;
# balanced reversal tape gives exact expected-score checks at extremes.
p=F(1,5)
for G in (100,160,250):
    refs=list(range(0,G,2));trials=list(range(1,G,2));b=len(refs)
    # TRUE relevant band contiguous, at least 90% of all candidates.
    a=G//25;z=G-a-1
    ck(sum(a<=v<=z for v in refs)*5>=4*b,'verify_reference_relevant_majority')
    edges=set()
    accept=set()
    for x in trials:
        score=0;truth_count=0
        for i,v in enumerate(refs):
            pair=(min(x,v),max(x,v))
            ck(pair not in edges,'verify_literal_distinct_cross_edge');edges.add(pair)
            true=int(x>v);truth_count+=true
            flip=(i%5==0);score+=true^flip
        q=F(truth_count,b);mean=p+(1-2*p)*q;actual=F(score,b)
        ck(abs(actual-mean)<=F(2,b),'verify_balanced_edge_score')
        yes=p+(1-2*p)/4<=actual<=p+3*(1-2*p)/4
        if yes:accept.add(x)
        if x<a or x>z:
            ck(q<=F(1,5) or q>=F(4,5),'verify_bad_rank_reference_quantile')
            ck(not yes,'verify_actual_outer_rejection')
        if F(4,10)*G<=x<=F(6,10)*G:
            ck(F(3,10)<=q<=F(7,10) and yes,'verify_actual_middle_acceptance')
    ck(len(accept)>0 and all(a<=v<=z for v in accept),'verify_all_accepted_are_relevant')
# Exact negative hypergeometric mean first accepting position under random
# order: uniform acceptance positions, independent of hypothetical score tape.
for T in range(2,15):
    for A in range(1,T+1):
        vals=[min(q)+1 for q in combinations(range(T),A)]
        ck(F(sum(vals),len(vals))==F(T+1,A+1),'verify_exact_random_first_accept_mean')

ck(C['component_exact_balanced_core_alignment']>10000 and C['rare_jump_literal_wrong_edge_implication']>10000,'structural_coverage')
ck(C['group_rounded_local_rank_radius']>0 and C['verify_literal_distinct_cross_edge']>10000,'amplification_coverage')
print(json.dumps({'exact_controls':dict(sorted(C.items())), 'total_controls':sum(C.values())},sort_keys=True,indent=2))
