#!/usr/bin/env python3
"""Independent finite incidence and exact rational-arithmetic checks."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod, factorial
import json

counts = Counter()
def check(name, condition):
    assert condition, name
    counts[name] += 1

def sets(xs, n):
    return [frozenset(y) for y in combinations(xs, n)]

# Fixed finite local pattern check for the support proof.
for pairs in product(sets(range(4), 2), repeat=3):
    if not all(x & y for x,y in combinations(pairs,2)):
        continue
    S = frozenset().union(*pairs)
    allowed = [(i,x) for i in range(3)
               for x in sorted(pairs[(i+1)%3] & pairs[(i+2)%3])]
    witnesses = [(a,b) for a,b in combinations(allowed,2)
                 if a[0]!=b[0] and a[1]!=b[1]]
    # Each prospective additional point carries two such pairs. Between
    # distinct additional points, every pair of triples must intersect
    # through their first or second coordinates.
    for w in product(witnesses, repeat=5-len(S)):
        compatible = all(
            a[0]==b[0] or a[1]==b[1]
            for u,v in combinations(w,2) for a in u for b in v)
        check('support_forbidden_extra_point_bundles', not compatible)
    check('support_anchor_patterns', 2 <= len(S) <= 4)

V=frozenset(range(7))
triples=sets(range(7),3)
for E,G in combinations(triples,2):
    if len(E&G)!=2: continue
    P=E&G
    Q=E^G
    R=V-(E|G)
    check('overlap_two_labels', len(P)==len(Q)==2 and len(R)==3)
    for sz in (1,2,3):
        for S in sets(sorted(R),sz):
            avoid={Q|{r} for r in S}
            allowed=[]
            for T in triples:
                if not (T&E and T&G): continue
                if any(not T&U for U in avoid): continue
                if not T&P and T not in avoid: continue
                allowed.append(T)
                if not T&P:
                    check('avoid_P_type', T in avoid)
                if len(T&R)>=2:
                    check('double_R_contains_S',len(T&P)==1 and
                          len(T&R)==2 and S<=T)
                if sz==1 and T&(R-S):
                    check('one_S_residual_degree', len(T&(R-S))==1 and bool(T&P))
                if sz==2 and T&(R-S):
                    check('two_S_z_type', len(T&R)==len(T&P)==len(T&Q)==1)
            check('all_avoid_present', avoid<=set(allowed))
            if sz==3:
                check('three_S_no_double_R', all(len(T&R)<2 for T in allowed))
            if sz==2:
                for T in allowed:
                    if len(T&R)!=2: continue
                    for U in allowed:
                        if not U&(R-S): continue
                        check('two_S_z_cross_incidence', bool(T&U)==bool(T&U&P))

# All labeled configurations of triples meeting pairwise in exactly one point.
hist=Counter()
systems=[]
def visit(chosen, start):
    hist[len(chosen)] += 1
    check('single_intersection_partial',len(chosen)<=7)
    if len(chosen)==7:
        systems.append(tuple(chosen))
        return
    for i in range(start,len(triples)):
        ok=True
        for T in chosen:
            counts['configuration_intersection_visits'] += 1
            if len(T&triples[i])!=1: ok=False; break
        if ok: visit(chosen+[triples[i]],i+1)
visit([],0)
check('labeled_complete_system_count',len(systems)==30)
for lines in systems:
    for pair in sets(range(7),2):
        check('unique_pair_owner',sum(pair<=L for L in lines)==1)
    for x in V:
        check('line_point_degree',sum(x in L for L in lines)==3)
    for T in triples:
        if T not in lines:
            check('nonline_triple_misses_line',any(not T&L for L in lines))
    for j in (0,1,2):
        for T in sets(range(7),j):
            check('small_trace_misses_line',any(not T&L for L in lines))
    for weights in product((1,2,3), repeat=7):
        W=sum(weights)
        d=[sum(w for L,w in zip(lines,weights) if x in L) for x in range(7)]
        check('weighted_degree_sum',sum(d)==3*W)
        for L,w in zip(lines,weights):
            check('line_weight_identity',sum(d[x] for x in L)==W+2*w)
        minimum=max(0,(7*max(d)+2)//3-W)
        if minimum==0:
            check('equal_degree_exact_weights',len(set(weights))==1)
        for exc in (minimum,minimum+1,minimum+7):
            m=W+exc
            check('ledger_feasibility',7*max(d)<=3*m)
            for w in weights:
                check('ledger_upper',14*w<=2*m+7*exc)
                check('ledger_lower',7*w>=m-28*exc)

# log(7/6) = 2 atanh(1/13), with positive geometric remainder bound.
x=F(1,13)
loglo=2*sum(x**(2*j+1)/(2*j+1) for j in range(12))
loghi=loglo+2*x**25/(25*(1-x*x))
clo=F(6487159194630882,10**15)
chi=F(6487159194630883,10**15)
check('rational_log_bracket',clo<1/loghi<1/loglo<chi)

def bc(n,k):
    return comb(n,k) if 0<=k<=n else 0
def exp_bounds(y):
    # y>=0 and y<=1; alternating Taylor series for exp(-y).
    assert 0<=y<=1
    terms=[(-y)**i/factorial(i) for i in range(14)]
    return sum(terms),sum(terms[:-1])

def arithmetic(n,k):
    M=bc(n-3,k-3)
    U=bc(n-7,k-3)
    Q=U-bc(n-7-k,k-3)
    B=bc(n-8,k-4); B2=bc(n-8-k,k-4)
    q=F(k-3,n-3)
    check('residual_binomial_ratio',F(bc(n-4,k-4),M)==q)
    check('lower_binomial_factor',F(U,M)==F(prod(n-k-j for j in range(4)),prod(n-3-j for j in range(4))))
    check('lower_binomial_factor_bound',0<=1-F(U,M)<=8*F(k,n))
    for a in (3,7):
        p=1-F(bc(n-a-k,k-3),bc(n-a,k-3))
        check('intersection_capacity_product',1-p==
              F(prod(n-a-j-k for j in range(k-3)),prod(n-a-j for j in range(k-3))))
        y=F(k*k,n)
        lo,hi=exp_bounds(y)
        error=F(3*k,n)+F(2*k*k*(a+k)+4*k**3,n*n)
        check('uniform_capacity_lower',p-(1-hi)<=error)
        check('uniform_capacity_upper',(1-lo)-p<=error)
    m=7*Q+1
    check('outside_degree_sum',21*Q+k*(7*B+1)+(n-7-k)*7*(B-B2)==k*m)
    check('outside_degree_binomial_upper',F(B,M)<=q)
    return M,Q,B,m

for k in list(range(10,121))+[128,256,512,1000,1024,1536,2048]:
    for c in (F(5), F(6),clo,F(7),F(9),F(20),F(100)):
        n=(c*k*k).__floor__()
        arithmetic(n,k)

# Literal small families and all pairwise intersections.
lines=tuple(frozenset(int(x)-1 for x in s) for s in
            ('123','145','167','246','257','356','347'))
check('literal_line_system_present',frozenset(lines) in {frozenset(ss) for ss in systems})
literal_cases=[]
for k in (4,5,6):
    for n in range(k+7,k+11):
        A=frozenset(range(7,7+k))
        outside=range(7,n)
        members=[A]+[L|R for L in lines for R in sets(outside,k-3) if R&A]
        check('literal_distinct_members',len(set(members))==len(members))
        check('literal_member_sizes',all(len(T)==k for T in members))
        for U,W in combinations(members,2):
            check('literal_pair_intersection',bool(U&W))
        Q=bc(n-7,k-3)-bc(n-7-k,k-3)
        B=bc(n-8,k-4); B2=bc(n-8-k,k-4)
        check('literal_total',len(members)==7*Q+1)
        for i in range(n):
            di=sum(i in s for s in members)
            want=(3*Q if i<7 else 7*B+1 if i in A else 7*(B-B2))
            check('literal_point_degree',di==want)
        literal_cases.append([k,n,len(members)])

large=[]
for k in (128,256,512,1000,1024,1536,2048,3072):
    n=(clo*k*k).__floor__()-100*k
    M,Q,B,m=arithmetic(n,k)
    check('near_threshold_actual_size_strict',m>M)
    check('near_threshold_actual_core_max',3*Q>=7*B+1)
    check('near_threshold_actual_ratio_strict',7*(3*Q)<3*m)
    large.append({'k':k,'n':n,'linear_offset':100,
                  'floor_size_ratio_times_million':(m*10**6)//M,
                  'floor_outside_to_core_times_million':((7*B+1)*10**6)//(3*Q)})

print(json.dumps({
    'schema':1, 'checks':dict(sorted(counts.items())),
    'total_controls':sum(counts.values()),'histogram':dict(sorted(hist.items())),
    'leading_constant_rational_bracket':['6487159194630882/10^15','6487159194630883/10^15'],
    'literal_cases':literal_cases,'large_strict_counterexamples':large,
},sort_keys=True,indent=2))
