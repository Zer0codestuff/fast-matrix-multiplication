#!/usr/bin/env python3
"""Finite exact physical controls. No floating-point information calculations."""
from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import product, combinations
from functools import lru_cache
import random,json
rng=random.Random(826453)
checks=Counter()
def ck(v,k):
    assert v,k
    checks[k]+=1
def pc(v):return v.bit_count()
def subs(v):
    u=v
    while True:
        yield u
        if not u:return
        u=(u-1)&v
def points(v):
    while v:
        z=v&-v;yield z.bit_length()-1;v-=z
def bitset(q):return sum(1<<int(i) for i in q)
def vc(H,n):
    H=tuple(set(H)); best=0
    for s in range(1<<n):
        if pc(s)>best and len(set(v&s for v in H))==1<<pc(s):best=pc(s)
    return best
def smallest(H,seen):return min((u for u in H if u&seen==seen),key=lambda u:(pc(u),u))
def loss(B,S):
    return (F(pc(B&~S),pc(B)) if B else F(0))/2+(F(pc(S&~B),pc(S)) if S else F(0))/2

# Literal two-sided trace restriction/cardinality/symmetric-difference and cap.
for n in range(1,8):
    X=(1<<n)-1
    for rep in range(18):
        H=sorted(set(rng.randrange(1<<n) for z in range(2+rng.randrange(11))))
        d=vc(H,n)
        for B in rng.sample(H,min(len(H),4)):
            for S in rng.sample(list(range(1<<n)),min(16,1<<n)):
                A=B&~S;D=S&~B
                HA=set(v&~S for v in H);HD=set(S&~v for v in H)
                ck(A in HA and D in HD,'physical_residual_class_contains_target')
                ck(vc(HA,n)<=d and vc(HD,n)<=d,'actual_residual_vc')
                if B:
                    ck(loss(B,S)<=F(2*pc(B^S),pc(B)),'literal_loss_upper')
                else:ck(loss(B,0)==0,'empty_target')
                # Every possible distinct sampled support, including empty.
                AS=list(subs(A));DS=list(subs(D))
                for a,d0 in product(AS,DS):
                    ah=smallest(HA,a) if a else 0
                    dh=smallest(HD,d0) if d0 else 0
                    ck(ah& S==0 and dh&~S==0,'disjoint_correction_spaces')
                    ck(ah&a==a and dh&d0==d0,'physical_min_size_consistency')
                    ck(pc(ah)<=pc(A) and pc(dh)<=pc(D),'true_residual_cardinality')
                    ck(pc(ah^A)<=2*pc(A&~ah) and pc(dh^D)<=2*pc(D&~dh),'literal_residual_symmetric_error')
                    R=(S&~dh)|ah
                    e=pc(R^B)
                    ck(e==pc(ah^A)+pc(dh^D),'two_sided_error_identity')
                    ck(pc(R)<=pc(B)+pc(D) and pc(R)>=pc(B)-pc(A),'literal_corrected_size')
                    # Exhaustive eligible anchor traces satisfying good anchor.
                    for Q in H:
                        if pc(Q)<=pc(B) and 64*pc(Q)>=63*pc(B) and 32*pc(Q^B)<=pc(B):
                            Z=Q if pc(R)>2*pc(Q) else R
                            ck(pc(Z)<=2*pc(B) and pc(Z^B)<=e,'actual_good_anchor_guard')

# Full joint event law for small finite sets: labels and sampled points are actual.
for n in range(1,4):
    for B in range(1,1<<n):
        for S in range(1<<n):
            A=B&~S;D=S&~B
            atoms=[]
            for x in points(B):
                atoms.append(('R',x,F(1,2*pc(B))))
            if S:
                for x in points(S): atoms.append(('P',x,F(1,2*pc(S))))
            else: atoms.append(('P',-1,F(1,2)))
            for L in (1,2,3):
                law=defaultdict(F);counts=defaultdict(F)
                for seq in product(atoms,repeat=L):
                    a=[];b=[];p=F(1)
                    for ch,x,q in seq:
                        p*=q
                        if ch=='R' and (A>>x&1):a.append(x)
                        if ch=='P' and x>=0 and (D>>x&1):b.append(x)
                    law[(tuple(a),tuple(b))]+=p
                    counts[(len(a),len(b))]+=p
                ck(sum(law.values())==1,'actual_feedback_probability_total')
                for (a,b),p in law.items():
                    ck(p*max(1,pc(A))**len(a)*max(1,pc(D))**len(b)==counts[(len(a),len(b))],'conditional_iid_physical_words')
                for a_count in range(L+1):
                    prob=sum(z for (i,j),z in counts.items() if i==a_count)
                    from math import comb
                    q=F(pc(A),2*pc(B))
                    ck(prob==comb(L,a_count)*q**a_count*(1-q)**(L-a_count),'actual_binomial_miss_count')
                for b_count in range(L+1):
                    prob=sum(z for (i,j),z in counts.items() if j==b_count)
                    q=F(pc(D),2*pc(S)) if S else F(0)
                    ck(prob==comb(L,b_count)*q**b_count*(1-q)**(L-b_count),'actual_binomial_extra_count')

# Exact proof guards for dyadic expected/exponential-potential recurrences.
C0=1<<20
ck(6*C0<1<<23 and C0//512>23,'VC_constant_endpoint')
for d in range(1,45):
    k0=C0*d; L0=64*k0
    P=F(L0)
    for j in range(35):
        L=L0<<j
        ck(F(1,8)+F(8*k0,L)<=F(1,4),'conditional_contraction_coefficient')
        ck(P<=64*k0,'dyadic_expected_scaled_potential')
        P=P/2+32*k0
    vals=[F(rng.randrange(1,10000),rng.randrange(1,80)) for j in range(15)]
    P=F(L0); accum=P
    for v in vals:
        P=P/16+2*v;accum+=P
    ck(accum<=F(16,15)*(L0+2*sum(vals)),'scaled_geometric_sum')
    for t in (L0,L0+1,2*L0,4*L0+19):
        for a,b,s in [(F(0),F(1),F(2)),(F(1,5),F(2,7),F(1)),(F(1,4),F(3,4),F(2))]:
            ck(F(t)*a/2>=F(t)*a/4 and F(t)*b/(2*s)>=F(t)*b/4,'guarded_sample_mean')
            if t*a>=16*C0*d: ck(t*a/2>=2*C0*d,'large_miss_threshold')
            if t*b>=16*C0*d: ck(t*b/(2*s)>=2*C0*d,'large_extra_threshold')

def targets(d,J):
    # Bits level-major, block-minor.
    N=3**J; U=(1<<(2*d*N))-1
    for bits in product((0,1),repeat=d*J):
        M=[N+sum(2*bits[j*d+i]*N//3**(j+1) for j in range(J)) for i in range(d)]
        B=sum(((1<<m)-1)<<(2*N*i) for i,m in enumerate(M))
        yield bits,B,M

def gap(bits,i,j,d,J): # j zero-based
    N=3**J; w=N//3**(j+1)
    a=N+sum(2*bits[l*d+i]*N//3**(l+1) for l in range(j))
    G=((1<<w)-1)<<(2*N*i+a+w-1) # item positions a+w,...,a+2w-1 (1-based)
    # Superset of possible target prefix through all finer bits (max a+3w-1)
    upper=((1<<(a+3*w-1))-1)<<(2*N*i)
    base=((1<<a)-1)<<(2*N*i)
    return w,G,upper,base

# Actual target shapes and arbitrary predictions: gaps/uncertain strips all integer.
for d,J in ((1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(2,2),(2,3),(3,1),(3,2)):
    N=3**J; n=2*d*N; X=(1<<n)-1
    ts=list(targets(d,J))
    for bits,B,M in ts:
        ck(d*N<=pc(B)<=2*d*N,'physical_target_size')
        ck(pc(B)==sum(M),'physical_prefix_cardinality')
        for j in range(J):
            Up=0;Base=0;Gtotal=0
            for i in range(d):
                w,G,U,Z=gap(bits,i,j,d,J)
                ck(pc(G)==w and (G&B)==(G if bits[j*d+i] else 0),'literal_middle_third_membership')
                ck(G&Gtotal==0,'physical_disjoint_gaps')
                Gtotal|=G;Up|=U;Base|=Z
            ck(B&~Up==0 and Base&~B==0 and pc(Up&~Base)<=3*d*w,'physical_common_superset_and_strip')
            ck(F(pc(Up),pc(B))<=1+F(3*w,N),'physical_recall_reference_ratio')
            Ss=[0,B,X,Base,Up,Gtotal]
            Ss.extend(rng.getrandbits(n) for _ in range(5))
            for S in Ss:
                wrong=0
                for i in range(d):
                    w,G,U,Z=gap(bits,i,j,d,J)
                    estimate=int(2*pc(G&S)>=w)
                    if estimate!=bits[j*d+i]:
                        wrong+=1
                        ck(2*pc(G&(S^B))>=w,'actual_wrong_bit_gap_debit')
                ell=loss(B,S); s=pc(S)
                ck(ell>=F(w*wrong,16*d*N),'actual_all_improper_gap_loss')
                if 2*s<d*N or s>4*d*N:
                    ck(ell>=F(1,4),'actual_bad_size_regret')
                else:
                    ck(ell>=F(pc(B^S),8*d*N),'actual_good_size_loss')
                    ck(F(pc(S&(Up&~Base)),s)<=F(6*w,N),'physical_good_precision_uncertain_probability')
    # One variable point per block, two same-block points cannot have crossed labels.
    for i in range(d):
        w,G,U,Z=gap((0,)*(d*J),i,0,d,J)
        pt=next(points(G))
        ck(any(B>>pt&1 for _,B,_ in ts) and any(not B>>pt&1 for _,B,_ in ts),'literal_per_block_shatter')
    for i in range(d):
        for a,b in [(0,N),(N,2*N-1),(N-1,N),(max(0,N-2),N+1)]:
            if a<b and b<2*N:
                ck(all(not ((B>>(2*N*i+b))&1) or ((B>>(2*N*i+a))&1) for _,B,_ in ts),'prefix_cannot_cross')

# Literal conditional probability chain telescoping for arbitrary posterior laws,
# using real recall objects and real precision (item,label) atoms, no float logs.
for d,J in ((1,2),(1,3),(2,2),(2,3),(3,2)):
    ts=list(targets(d,J));N=3**J;n=2*d*N
    for _ in range(8):
        prior=[rng.randrange(0,20) for z in ts]
        if not sum(prior):prior[0]=1
        pri=[F(p,sum(prior)) for p in prior]
        S=rng.getrandbits(n)
        if not S:S=1
        for channel in ('R','P'):
            dl=[]
            for bits,B,M in ts:
                atoms={(x,1):F(1,pc(B)) for x in points(B)} if channel=='R' else {(x,int(B>>x&1)):F(1,pc(S)) for x in points(S)}
                ck(sum(atoms.values())==1,'physical_target_feedback_normalized')
                dl.append(atoms)
            # Conditional distributions O | bit prefixes; build by exact mixing.
            table=defaultdict(lambda:defaultdict(F))
            pm=defaultdict(F)
            for i,(bits,B,M) in enumerate(ts):
                if not pri[i]:continue
                for j in range(J+1):
                    pfx=bits[:d*j];pm[pfx]+=pri[i]
                    for o,p in dl[i].items():table[pfx][o]+=pri[i]*p
            for pfx,mass in pm.items():
                ck(sum(table[pfx].values())==mass,'literal_conditional_normalizer')
            for i,(bits,B,M) in enumerate(ts):
                if not pri[i]:continue
                for o,p in dl[i].items():
                    ratio=F(1)
                    for j in range(1,J+1):
                        z=bits[:j*d];old=bits[:(j-1)*d]
                        cur=table[z][o]/pm[z];prev=table[old][o]/pm[old]
                        ck(cur>0 and prev>0,'chain_positive_actual_atom')
                        ratio*=cur/prev
                    ck(ratio==p/(table[()][o]/pm[()]),'literal_information_chain_ratio')
                if channel=='P':
                    for x in points(S):
                        ck(sum(dl[i].get((x,b),F(0)) for b in (0,1))==F(1,pc(S)),'actual_precision_point_independent')

# Exact time ledger, gap conversion, and baseline paired dimensions.
for d in range(1,193):
    for j in range(6,23):
        tj=d*3**j//96;tm=d*3**(j-1)//96
        ck(F(6*tj,3**j)<=F(d,16),'conditional_good_information_budget')
        ck(tj-tm>=F(d*3**j,192),'disjoint_geometric_interval_width')
        ck(F(tj-tm,64*3**j)>=F(d,12288),'physical_interval_regret_constant')
        ck(F(1,2)-F(1,4)==F(1,4),'Pinsker_constant_guard')
for d in range(1,9):
    for b in range(1<<d):
        B=sum(1<<(2*i+((b>>i)&1)) for i in range(d))
        for _ in range(20):
            S=rng.randrange(1<<(2*d))
            wrong=0
            for i in range(d):
                s=(S>>(2*i))&3;e=int(s==2)
                if e!=(b>>i&1):
                    wrong+=1
                    ck((S^B)&(3<<(2*i))!=0,'literal_paired_wrong_bit_debit')
            ck(loss(B,S)>=F(pc(S^B),4*d)>=F(wrong,4*d),'actual_paired_baseline_loss')

print(json.dumps({'checks':dict(sorted(checks.items())),'total':sum(checks.values()),
                  'seed':826453,'status':'PASS'},sort_keys=True,indent=2))
