#!/usr/bin/env python3
"""Finite exact combinatorial controls; no numerical approximations or data."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb, isqrt
import json
import random

C=Counter()
def ck(key, yes):
    assert yes, key
    C[key]+=1

def reduce_word(w):
    out=[]
    for x in w:
        if not out or out[-1]!=x:
            out.append(x)
    return out

def projected(w,a,b):
    return reduce_word(x for x in w if x==a or x==b)

def check_word(w,m,all_proj=True):
    assert w and all(x!=y for x,y in zip(w,w[1:]))
    rank=[]; seen=[]; trans=Counter(); actual=Counter()
    for i,x in enumerate(w):
        if x in seen:
            r=seen.index(x)
        else:
            r=len(seen)
        rank.append(r)
        for y in seen[:r]:
            trans[tuple(sorted((x,y)))]+=1
        if i:
            actual[tuple(sorted((w[i-1],x)))]+=1
        seen=[x]+[y for y in seen if y!=x]
        ck('physical_rank_range',0<=r<=m-1 and (r>=1)==(i>=1))
    M=len(actual)
    D=sum(rank)-(len(w)-1)
    ck('rank_transition_sum',sum(rank)==sum(trans.values()))
    ck('all_adjacent_occurrences',sum(actual.values())==len(w)-1)
    for pair,n in actual.items():
        ck('actual_adjacent_le_projection',n<=trans[pair])
    if all_proj:
        for a,b in combinations(range(m),2):
            p=projected(w,a,b)
            ck('actual_pair_projection_identity',max(0,len(p)-1)==trans[a,b])
    total=0
    for k in range(2,m):
        Ak=sum(r>=k for r in rank)
        total+=Ak
        # Independently follow the last-distinct set and its co-presence bank.
        last=[]; pairs=set(); previous=set(); misses=0
        for x in w:
            cap=last[:k]
            new=([x]+[y for y in last if y!=x])[:k]
            ns=set(new)
            if len(cap)==k and x not in cap:
                misses+=1
            newpairs={tuple(sorted(p)) for p in combinations(new,2)}
            gained=newpairs-pairs
            if len(cap)==k and ns!=previous:
                ck('actual_entering_letter_pairs',len(gained)<=k-1 and all(x in p for p in gained))
            if len(cap)==k and ns==previous:
                ck('actual_no_change_pairs',not gained)
            pairs|=newpairs
            previous=ns;last=new
        ck('actual_miss_count',misses==Ak)
        ck('all_adjacent_pairs_co_present',set(actual)<=pairs)
        ck('physical_pair_bound',len(pairs)<=comb(k,2)+(k-1)*Ak)
        ck('overhead_lemma',M<=comb(k,2)+(k-1)*Ak)
    ck('overhead_layer_census',total==D)
    if M>=16:
        g=isqrt(M)
        harmonic=sum((F(1,i) for i in range(1,g)),F(0))
        ck('harmonic_exact',D>=F(M,2)*harmonic)
    return trans

def enum_reduced(m,n):
    def rec(w,left):
        if not left:
            yield w;return
        for x in range(m):
            if not w or x!=w[-1]:
                yield from rec(w+(x,),left-1)
    yield from rec((),n)

for m,nmax in ((2,9),(3,8),(4,7),(5,6),(6,5)):
    for n in range(1,nmax+1):
        for w in enum_reduced(m,n):
            C['physical_words']+=1
            check_word(w,m)

# Exact balanced halves: every unordered fixed pair has same-sided
# collision probability (q/2-1)/(q-1). Verify all pairs independently.
for q in range(2,13,2):
    parts=list(combinations(range(q),q//2))
    counts=Counter()
    for A in parts:
        A=set(A)
        for x,y in combinations(range(q),2):
            if (x in A)==(y in A): counts[x,y]+=1
            C['literal_balanced_split_pair_tests']+=1
    for x,y in combinations(range(q),2):
        p=F(counts[x,y],len(parts))
        ck('exact_balanced_collision',p==F(q//2-1,q-1) and p<=F(1,2))

# Node representation solely for finite combinatorial proof checks.
# kind, side1, side2, children. Empty singleton triangle has no leaves.
def make_tree(n,rng):
    def rectangle(B,D):
        B=tuple(B);D=tuple(D)
        assert len(B)==len(D)
        if len(B)==1:
            return ('R',frozenset(B),frozenset(D),())
        a=list(B);b=list(D);rng.shuffle(a);rng.shuffle(b)
        h=len(a)//2
        B0,B1=a[:h],a[h:];D0,D1=b[:h],b[h:]
        return ('R',frozenset(B),frozenset(D),tuple(rectangle(z,t) for z in (B0,B1) for t in (D0,D1)))
    def triangle(A):
        A=tuple(A)
        if len(A)<2:
            return ('T',frozenset(),frozenset(),())
        h=len(A)//2
        return ('T',frozenset(A),frozenset(),(triangle(A[:h]),triangle(A[h:]),rectangle(A[:h],A[h:])))
    return triangle(tuple(range(n)))

def leaves_and_support(t):
    kind,B,D,kids=t
    if not kids:
        if kind=='T':return [],set()
        p=tuple(sorted((next(iter(B)),next(iter(D)))))
        return [p],set(p)
    full=[];u=set()
    for ch in kids:
        p,s=leaves_and_support(ch)
        # Distinct unordered leaf sets, not necessarily distinct supports.
        ck('literal_child_pair_disjoint',not set(full).intersection(p))
        full.extend(p);u.update(s)
    ck('literal_node_support',u==set(B|D))
    if kind=='T':
        expected=set(combinations(sorted(B),2))
    else:
        expected={tuple(sorted((a,b))) for a in B for b in D}
    ck('literal_node_pair_partition',set(full)==expected and len(full)==len(expected))
    return full,u

def live_counts(t,a,b):
    kind,B,D,kids=t
    if not {a,b}<=B|D:return (0,0,0,0)
    if kind=='T':
        tri,same,cross,internal=1,0,0,1
    elif (a in B)==(b in B):
        tri,same,cross,internal=0,1,0,bool(kids)
    else:
        tri,same,cross,internal=0,0,1,bool(kids)
    active=[ch for ch in kids if {a,b}<=ch[1]|ch[2]]
    if kind=='R' and kids:
        if (a in B)==(b in B):
            ck('actual_same_side_branching',len(active) in (0,2))
            if active:
                ck('actual_same_side_children',all((a in ch[1])==(b in ch[1]) for ch in active))
        else:
            ck('actual_cross_side_chain',len(active)==1 and (a in active[0][1])!=(b in active[0][1]))
    for ch in active:
        x,y,z,q=live_counts(ch,a,b)
        tri+=x;same+=y;cross+=z;internal+=q
    return tri,same,cross,internal

def pruned(t,a,b):
    kind,B,D,kids=t
    if not {a,b}<=B|D:
        return (int(bool({a,b}&(B|D))),0,0)
    if not kids:
        ck('unique_actual_two_letter_leaf',kind=='R' and B|D=={a,b})
        return 0,1,0
    nonlive=real=0;internal=1
    for ch in kids:
        x,y,z=pruned(ch,a,b)
        nonlive+=x;real+=y;internal+=z
    return nonlive,real,internal

for L,ns in ((1,6),(2,12),(3,20),(4,22),(5,16),(6,8),(7,4)):
    Q=2**L
    for seed in range(ns):
        t=make_tree(Q,random.Random(421071+100003*L+seed))
        order,_=leaves_and_support(t)
        ck('actual_complete_pair_order',len(order)==comb(Q,2) and set(order)==set(combinations(range(Q),2)))
        C['physical_recursive_trees']+=1
        # Non-power-of-two padding and deletion of complete dummy pair words.
        m=Q if seed%3==0 else max(2,Q-1-(seed%(max(1,Q//3))))
        short=[p for p in order if p[1]<m]
        ck('actual_dummy_pair_deletion',len(short)==comb(m,2) and set(short)==set(combinations(range(m),2)))
        for h in (2,3,7):
            raw=[p[i%2] for p in short for i in range(h)]
            w=reduce_word(raw)
            ck('actual_word_block_boundary_loss',len(w)>=len(short)*(h-1)+1)
            # Exact physical per-pair projections, independent of the tree tally.
            wp={}
            prev={};last=[]
            for i,x in enumerate(w):
                if x in last:r=last.index(x)
                else:r=len(last)
                for y in last[:r]:
                    key=tuple(sorted((x,y)));wp[key]=wp.get(key,0)+1
                last=[x]+[y for y in last if y!=x]
            for a,b in combinations(range(m),2):
                nlive,actual,nint=pruned(t,a,b)
                ck('actual_one_pair_leaf',actual==1)
                ck('actual_pruned_leaf_account',nlive<=4*nint)
                x,y,z,q=live_counts(t,a,b)
                ck('actual_live_decomposition',q==nint and x<=L and z<=L+1 and y+x+z>=q)
                ck('literal_successful_tree_bound',y<32*L**3 and q<=35*L**3)
                # Exact reduced projection length; all tested pairs are present.
                run=wp.get((a,b),0)+1
                ck('actual_constructed_pair_bound',run<=h+nlive and run<=h+4*nint)
                if Q<=16:
                    ck('independent_materialized_word_projection',len(projected(w,a,b))==run)
            C['physical_alternating_block_words']+=1

# Exact total progeny laws through depth 6; normalized convolution.
dist={1:F(1)}
for j in range(7):
    ck('critical_total_law_normalized',sum(dist.values(),F(0))==1)
    ck('critical_total_mean',sum((v*p for v,p in dist.items()),F(0))==j+1)
    for L in range(max(1,j),13):
        lam=F(1,8*L*L);z=1+lam
        g=sum((p*z**v for v,p in dist.items()),F(0))
        ck('rational_moment_dominated',g<=1+4*lam*(j+1))
    if j<6:
        nd={1:F(1,2)}
        for a,p in dist.items():
            for b,q in dist.items():
                key=1+a+b;nd[key]=nd.get(key,F(0))+p*q/2
                C['exact_branch_convolution_products']+=1
        dist=nd

# Integer finite-word parameter identities, including the group regime.
for m in list(range(2,257))+[2**q-1 for q in range(9,65,4)]+[2**q+1 for q in range(9,65,4)]:
    L=(m-1).bit_length();N=comb(m,2)
    for slack in (1,2,17,140*L**3,2**80+3):
        s=140*L**3+slack;h=s+1-140*L**3
        ck('finite_parameter_exact',h>=2 and h+140*L**3==s+1 and h*N-(N-1)==1+N*(s-140*L**3))
    for s in (1,279,280,280*L**3,280*L**3+1,2**72):
        if s<280:continue
        j=0
        while 280*(j+1)**3<=s and j<m.bit_length()-1:j+=1
        g=2**j;k=m//g
        ck('group_integer_packing',1<=j and 2<=g<=m and 140*j**3*2<=s and 2*k*g>=m)
        ck('group_quadratic_ledger',k*comb(g,2)*F(s,2)>=F(m*s*g,16))

print(json.dumps({'arithmetic':'exact finite words, partitions, integer ranks, rational branching laws','checks':dict(sorted(C.items())),'total':sum(C.values())},indent=2,sort_keys=True))
