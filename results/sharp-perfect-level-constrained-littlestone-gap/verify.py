#!/usr/bin/env python3
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import factorial
import json
counts=Counter()
def ck(v,t):
    assert v,t
    counts[t]+=1
@lru_cache(None)
def trees(A):
    if not A: return ((),)
    out=[]
    for x in A:
        for a,b in product(trees(tuple(y for y in A if y!=x)),repeat=2):
            out.append((x,a,b))
    return tuple(out)
def heap(T):
    D={}
    def rec(U,i):
        if U:
            x,a,b=U; D[i]=x; rec(a,2*i); rec(b,2*i+1)
    rec(T,1)
    return tuple(D[i] for i in range(1,len(D)+1))
def path(d,a):
    i=1; P=[]
    for j in range(d):
        P.append(i); i=2*i+((a>>(d-1-j))&1)
    return tuple(P)
def hyp(H,d,a):
    P=path(d,a); out=[None]*d
    for j,u in enumerate(P):
        out[H[u-1]]=2*u+((a>>(d-1-j))&1)
    return tuple(out)
def Fwords(T):
    if not T: return {()}
    x,a,b=T; L=Fwords(a); R=Fwords(b); ext={(x,)+w for w in L&R}
    ck(not ext&(L|R),'extract_disjoint')
    W=L|R|ext
    ck(len(W)==len(L)+len(R),'extract_exact_count')
    return W
def wit(rows,w,A):
    if not w: return (A[0],) if A else None
    if len(A)<2**len(w): return None
    groups=defaultdict(list)
    for a in A: groups[rows[a][w[0]]].append(a)
    out=[]
    for g in groups.values():
        u=wit(rows,w[1:],g)
        if u is not None: out.append(u)
        if len(out)==2: return out[0]+out[1]
    return None
def shared_tails(d,leaves):
    P=[path(d,a) for a in leaves]
    C=Counter(u for p in P for u in p)
    shared={u for u,c in C.items() if c>=2}
    tails=[tuple(u for u in p if u not in shared) for p in P]
    return shared,tails
def bad(H,d,leaves,v):
    shared,tails=shared_tails(d,leaves)
    V=set(v)
    return all(H[u-1] not in V for u in shared) and all(tuple(H[u-1] for u in p if H[u-1] in V)==v for p in tails)
def cond(part,d,leaves,v):
    shared,tails=shared_tails(d,leaves)
    V=set(v); s=len(v); prob=F(1)
    for u in shared:
        j=u.bit_length()-1
        if u<=len(part):
            if part[u-1] in V: return F(0)
        else:
            if d-j<=s: return F(0)
            prob*=F(d-j-s,d-j)
    for P in tails:
        seen=tuple(part[u-1] for u in P if u<=len(part) and part[u-1] in V)
        if seen!=v[:len(seen)]: return F(0)
        prob/=factorial(s-len(seen))
    return prob
dims={}
for d in range(1,5):
    ws=[w for r in range(d+1) for w in permutations(range(d),r)]
    Ds=Counter()
    for T in trees(tuple(range(d))):
        H=heap(T); rows=[hyp(H,d,a) for a in range(2**d)]
        ck(len(set(rows))==2**d,'literal_distinct_hypotheses')
        for a,row in enumerate(rows):
            P=path(d,a)
            ck(set(H[u-1] for u in P)==set(range(d)),'literal_perm_path')
            for j,u in enumerate(P): ck(row[H[u-1]]==2*u+((a>>(d-1-j))&1),'literal_edge_label')
        W=Fwords(T)
        ck(len(W)==2**d,'extract_root_count')
        ell=0
        for w in ws:
            Q=wit(rows,w,tuple(range(2**d)))
            if w in W: ck(Q is not None,'extract_actual_shattering')
            if Q is None: continue
            r=len(w); ell=max(ell,r)
            ck(len(set(Q))==2**r,'actual_shattering_leaf_count')
            for a in Q:
                perm=tuple(H[u-1] for u in path(d,a))
                ix=tuple(perm.index(x) for x in w)
                ck(all(ix[i]<ix[i+1] for i in range(len(ix)-1)),'literal_chronology')
            for t in range(1,r):
                K=tuple(Q[i*2**(r-t)] for i in range(2**t))
                ck(len({tuple(rows[a][x] for x in w[:t]) for a in K})==2**t,'distinct_first_t_labels')
                ck(bad(H,d,K,w[t:]),'actual_many_leaf_suffix_obstruction')
        ck(d**ell*2>=2**d,'universal_dimension_integer_bound')
        Ds[ell]+=1
    dims[str(d)]=dict(sorted(Ds.items()))
# Independent random completion enumeration: all small prefix-closed assignments.
for d in (2,3):
    allH=[heap(T) for T in trees(tuple(range(d)))]
    prefixes=defaultdict(list)
    for H in allH:
        for j in range(len(H)+1): prefixes[H[:j]].append(H)
    for part,completions in prefixes.items():
        for k in (2,4):
            if k>2**d: continue
            for leaves in combinations(range(2**d),k):
                for s in range(d+1):
                    for v in permutations(range(d),s):
                        exact=F(sum(bad(H,d,leaves,v) for H in completions),len(completions))
                        formula=cond(part,d,leaves,v)
                        ck(formula==exact,'conditional_probability_literal_completions')
                        ck((factorial(d)**(2*k)*formula).denominator==1,'conditional_common_denominator')
# Larger small fixtures exercise tails from different divergence depths.
d=4; allH=[heap(T) for T in trees(tuple(range(d)))]
for H0 in (allH[0],allH[103],allH[-1]):
    for j in (0,1,3,6,10,14,15):
        part=H0[:j]; completions=[H for H in allH if H[:j]==part]
        for leaves in [(0,1),(0,15),(3,7),(0,2,6,15),(2,3,4,5),(0,1,14,15),(0,4,8,12),(1,3,5,7,9,11,13,15)]:
            for v in [(),(0,),(3,),(0,2),(2,0),(1,3,2),(3,2,1,0)]:
                exact=F(sum(bad(H,d,leaves,v) for H in completions),len(completions))
                ck(cond(part,d,leaves,v)==exact,'deeper_conditional_probability')
# Run actual conditional expectation greedily, even at small sizes where the
# asymptotic initial union-bound criterion need not hold.
derand=[]
for d,k,s in [(3,2,2),(4,2,3),(4,4,2)]:
    bank=list(product(combinations(range(2**d),k),permutations(range(d),s)))
    def potential(part):
        return sum((cond(part,d,leaves,v) for leaves,v in bank),F(0))
    P=(); initial=potential(P)
    for u in range(1,2**d):
        anc=[]; a=u//2
        while a: anc.append(P[a-1]); a//=2
        opts=[(potential(P+(x,)),x) for x in range(d) if x not in anc]
        ck(sum((z for z,x in opts),F(0))/len(opts)==potential(P),'conditional_expectation_average')
        val,x=min(opts); ck(val<=potential(P),'conditional_expectation_monotone')
        P+=(x,)
    actual=sum(bad(P,d,leaves,v) for leaves,v in bank)
    ck(F(actual)==potential(P),'conditional_expectation_terminal_integer')
    derand.append([d,k,s,str(initial),actual,list(P)])
# Strict integer union-bound certificates at selected larger dimensions.
bounds=[]
for d,k in [(128,2),(256,4),(1024,4),(4096,8),(16384,8),(65536,8)]:
    t=k.bit_length()-1
    # The ratio (s!)^k / d^s increases once s^k>=d.
    lo=1
    while lo**k<d: lo+=1
    hi=d-t
    if (factorial(hi)**k <= (1<<(d*k))*d**hi): continue
    while lo<hi:
        m=(lo+hi)//2
        if factorial(m)**k>(1<<(d*k))*d**m: hi=m
        else: lo=m+1
    s=lo
    ck(factorial(s)**k>(1<<(d*k))*d**s,'strict_integer_union_bound')
    if s>1: ck(factorial(s-1)**k<=(1<<(d*k))*d**(s-1),'integer_minimum_certificate')
    ck(s+t<=d,'integer_constructible_word_length')
    bounds.append([d,k,s+t])
print(json.dumps({'actual_exact_assertions':sum(counts.values()),'checks':dict(sorted(counts.items())),'all_small_literal_dimension_histograms':dims,'small_derandomization_initial_expectation_final_count_tree':derand,'strict_integer_bounds_d_k_r':bounds},sort_keys=True,indent=2))
