#!/usr/bin/env python3
"""Exact finite controls for the order-universal hyperedge theorem."""
from itertools import permutations, combinations, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import comb, factorial
import json

C=Counter()
def guard(name, predicate, n=1):
    assert predicate, name
    C[name]+=n

def affine(q,L):
    edges=[]
    for a,b in product(range(q),repeat=2):
        E=tuple(i*q+(a+i*b)%q for i in range(L))
        edges.append(E)
    guard("distinct_affine_edges",len(set(edges))==q*q)
    for E,F in combinations(edges,2):
        guard("literal_pair_intersections",len(set(E)&set(F))<=1)
    return edges

# Actual sets, with a different threshold ordering in every edge.
def prefixes(edges):
    H={frozenset()}
    for E in edges:
        for i in range(len(E)+1):
            H.add(frozenset(E[:i]))
    return H

def adaptive(S,target,edges,P):
    """Literal phases; returns one concrete prediction per supplied point."""
    A=set(S)-set(P)
    seen=set(); err=0; positives=[]
    def visit(x,guess):
        nonlocal err
        assert x in S and x not in seen
        seen.add(x)
        actual=int(x in target)
        err+=(guess!=actual)
        if actual: positives.append(x)
        C["actual_adaptive_predictions"]+=1
        return actual
    first=None
    for x in sorted(A):
        if visit(x,0):
            first=x;break
    if first is not None:
        candidates=[E for E in edges if first in E]
        covered=set()
        found=None
        for E in candidates:
            ep=set(E)-{first}
            guard("disjoint_after_first_positive",not(ep&covered))
            covered|=ep
            for y in reversed(E):
                if y in A-seen and visit(y,0):
                    found=(E,y)
                    break
            if found: break
        if found:
            E,y=found
            guard("unique_pair_edge",sum(first in F and y in F for F in edges)==1)
            lower=set(E[:E.index(y)])
            for z in sorted(A-seen):
                guess=int(z in lower)
                guard("after_pair_prediction_exact",guess==int(z in target))
                visit(z,guess)
        else:
            for z in sorted(A-seen):
                guard("uncovered_zero",z not in target);visit(z,0)
    for z in sorted(set(S)&set(P)):
        visit(z,0)
    guard("all_points_once",seen==set(S))
    guard("two_mistake_bound",err<=2)

for q,L in [(2,2),(3,2),(3,3),(5,3),(5,4),(7,4)]:
    E=affine(q,L)
    ordered=[]
    for j,e in enumerate(E):
        k=j%L
        e=e[k:]+e[:k]
        if (j//L)%2:e=e[::-1]
        ordered.append(e)
    P=(q*L,q*L+1)
    targets=prefixes(ordered)|{frozenset(P[i] for i in range(2) if z>>i&1) for z in range(4)}
    # All pools for small grounds, large fixed arithmetic samples thereafter.
    N=q*L+2
    if N<=11:
        masks=range(1<<N)
    else:
        mod=(1<<N)-1
        masks=sorted({0,mod}|{(i*0x9E3779B97F4A7C15 ^ (i*i*73))&mod for i in range(210)})
    for mask in masks:
        S={i for i in range(N) if mask>>i&1}
        for target in targets:
            adaptive(S,target,ordered,P)

# Literal small universal obstruction: q=L=3, designate each edge's middle
# by i=b. Every physical point is the middle of exactly one edge.
q=L=3
E=affine(q,L)
ordered=[(e[(b+1)%3],e[b],e[(b+2)%3]) for e,(_,b) in zip(E,product(range(q),repeat=2))]
guard("unique_middle_bank",set(e[1] for e in ordered)==set(range(9)))
for sigma in permutations(range(9)):
    rank={x:j for j,x in enumerate(sigma)}
    # The globally first query is the middle of one edge: the 4 prefix
    # targets form a full depth-2 query tree on that edge.
    e=next(e for e in ordered if e[1]==sigma[0])
    guard("every_literal_global_order_has_rank_two",rank[e[1]]<min(rank[e[0]],rank[e[2]]))

# Actual query tree from prefix-target response tapes, with fixed order.
# Independent Cartesian tree construction from key priority minima.
def physical_tree(order, ts):
    if len(ts)==1:return None
    for j in order:
        A=tuple(t for t in ts if t<=j)
        B=tuple(t for t in ts if t>j)
        if A and B:return (physical_tree(order,A),physical_tree(order,B))
    raise AssertionError("unresolved")
def cartesian(p,l,h):
    if l>=h:return None
    j=min(range(l,h),key=lambda j:p[j])
    return cartesian(p,l,j),cartesian(p,j+1,h)
def height(T):
    if T is None:return 0
    return 1+max(map(height,T))
def rank(T):
    if T is None:return 0
    a,b=map(rank,T)
    return max(a,b)+(a==b)
def records(v):
    c=0;s=10**100
    for z in v:
        if z<s:c+=1;s=z
    return c

@lru_cache(None)
def all_masks(T):
    if T is None:return (((),),)
    # Each tuple is the exact mismatch-tape multiset for a deterministic
    # node-prediction rule.
    ans=[]
    for a,b in product(all_masks(T[0]),all_masks(T[1])):
        for z in (0,1):
            ans.append(tuple((z,)+w for w in a)+tuple((1-z,)+w for w in b))
    return tuple(ans)
def one_policy(T,z):
    if T is None:return [()]
    a,b=(one_policy(T[i],z) for i in range(2))
    return [(z,)+w for w in a]+[(1-z,)+w for w in b]

for L in range(1,9):
    rec_mgf=[0]*L
    rec_mgf_right=[0]*L
    for o in permutations(range(L)):
        p=[0]*L
        for z,j in enumerate(o):p[j]=z
        T=cartesian(p,0,L)
        guard("physical_vs_cartesian",T==physical_tree(o,tuple(range(L+1))))
        h=height(T);rk=rank(T)
        guard("leaf_rank",L+1<=sum(comb(h,i) for i in range(rk+1)))
        a=[records(p[:j+1][::-1]) for j in range(L)]
        b=[records(p[j:]) for j in range(L)]
        guard("actual_ancestor_height",h==max(x+y-1 for x,y in zip(a,b)))
        for j in range(L):
            rec_mgf[j]+=2**a[j];rec_mgf_right[j]+=2**b[j]
        masks=all_masks(T) if L<=5 else (one_policy(T,0),one_policy(T,1))
        for words in masks:
            padded=[w+(0,)*(h-len(w)) for w in words]
            guard("actual_leaf_tape_injection",len(padded)==len(set(padded))==L+1)
            for r in range(h+1):
                guard("actual_low_mistake_leaf_count",sum(sum(w)<=r for w in words)<=sum(comb(h,j) for j in range(r+1)))
    for j in range(L):
        guard("exact_left_record_mgf",rec_mgf[j]==factorial(L)*(j+2))
        guard("exact_right_record_mgf",rec_mgf_right[j]==factorial(L)*(L-j+1))
    # Every individual scan's actual mgf also follows from insertion ranks.
    z=Fraction(1)
    for i in range(1,L+1):z*=1+Fraction(1,i)
    guard("insertion_rank_product",z==L+1)

# Exact integer inequalities used on the asymptotic construction; the actual
# enormous bank is existential, not asserted to have been materialized.
for r in range(1,65):
    m=16*r;L=1<<m;B=4*m+4;H=2*B
    guard("record_union_bound",8*L*(L+1)<=1<<B)
    guard("actual_binomial_guard",2*sum(comb(H,j) for j in range(r+1))<L+1)
    guard("analytic_binomial_guard",3*H<=408*r and 408**r<1<<(9*r))
    low=128*L*(m+1);high=2*low
    for q in (low,high,low+1,(low+high)//2):
        N=L*q
        log_bound=N.bit_length()
        guard("union_ledger_log_bound",log_bound<=3*m+9)
        guard("union_ledger_exponent",q*q>8*N*log_bound)
        guard("size_ledger",128*(1<<(32*r))*(16*r+1)+2<=N+2<=256*(1<<(32*r))*(16*r+1)+2)
    guard("sparse_size_growth", (256*(1<<(32*(r+1)))*(16*(r+1)+1)+2).bit_length()<=70*(r+1))

# Actual private-pair products: every designated assignment in every block
# extends and independent fixed-fair targets charge half a mistake per bit.
for d in range(2,13):
    K=d//2
    H=list(product(range(4),repeat=K))
    for z in range(1<<(d%2)):
        words={tuple((a>>j)&1 for a in b for j in (0,1))+((z,) if d%2 else ()) for b in H}
        guard("literal_product_private_shattering",len(words)==1<<(2*K))
    guard("product_dimension_additive",2*K+d%2==d)
    guard("product_factor_budget",K>=d//3)
print(json.dumps({"checks":dict(sorted(C.items())),"total":sum(C.values()),"status":"PASS"},sort_keys=True,indent=2))
