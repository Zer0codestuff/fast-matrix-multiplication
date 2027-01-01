#!/usr/bin/env python3
"""Literal finite arithmetic and subgraph-incidence proof controls."""
import itertools as it
import json
from collections import Counter

count=Counter()
examples={}
# Scalar inequality (9), and explicit stability identity with integer normalization.
for x in range(81):
    for y in range(81):
        for z in range(min(x,y)+1):
            v=z*(x-z)*(y-z)
            assert 27*v<=2*x*y*(x+y)
            assert 4*v<=x*x*y
            s=x+y
            # 1/54 - t(1/2 - t)^2 = (t-1/6)^2(2/3-t)
            assert 2*s**3-27*z*(s-2*z)**2 == (6*z-s)**2*(2*s-3*z)
            count["scalar_integer_controls"]+=1

# Exact g(m), nearest-integer rule, and rounding bounds.
for m in range(1,3001):
    values=[y*((m-2*y)**2//4) for y in range(m//2+1)]
    g=max(values)
    q,r=divmod(m,6)
    if m>=6:
        pred={q} if r<=2 else {q,q+1} if r==3 else {q+1}
        assert {j for j,v in enumerate(values) if v==g}==pred
    assert 0<=m**3-54*g<=54*m
    count["integer_optimizer_candidates"]+=len(values)
    count["integer_edge_budgets"]+=1

# Probability-mass moment inequality, exhaustive small integer compositions.
def compositions(total,k):
    if k==1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in compositions(total-i,k-1):
                yield (i,)+rest
for m in range(1,17):
    for k in range(1,7):
        for P in compositions(m,k):
            assert 4*sum(p*p*(m-p) for p in P)<=m**3
            assert sum(x*y*(x+y) for x,y in it.combinations(P,2))==sum(x*x*(m-x) for x in P)
            count["degree_moment_compositions"]+=1

# All counts below are exact finite incidence patterns, not graph queries.
def phi2(A,w,l):
    F=0
    by_anchor=Counter()
    for a in it.permutations(range(A),l):
        S=frozenset(a)
        trace=Counter()
        for T,v in w.items():
            trace[T&S]+=v
        prod=trace[frozenset((a[0],))]*trace[frozenset((a[-1],))]
        for i in range(l-1):
            prod*=trace[frozenset(a[i:i+2])]
        F+=prod
        for i in a:
            by_anchor[i]+=prod
    assert F%2==0 and all(v%2==0 for v in by_anchor.values())
    return F//2,{i:v//2 for i,v in by_anchor.items()}

def prune_controls(A,w,l):
    m=sum(len(T)*x for T,x in w.items())
    if not m:
        return
    F,participation=phi2(A,w,l)
    for i in range(A):
        d=sum(x for T,x in w.items() if i in T)
        W=Counter()
        for T,x in w.items():
            U=T-{i}
            if U:
                W[U]+=x
        assert sum(len(T)*x for T,x in W.items())==m-d
        Fnew,_=phi2(A,W,l)
        inc=participation.get(i,0)
        assert inc<=l*d*d*m**(l-1)
        assert F-Fnew==inc
        if d and 2*l*d*m**l<F:
            assert Fnew*m**(l+1)>F*(m-d)**(l+1)
            count["strict_prune_rescale_controls"]+=1
        count["type_prune_controls"]+=1

# Every binary choice of neighborhood types on 3 anchors, and exact small
# families on 4 anchors. No search for optimal graphs is performed.
for A in (3,4):
    T=[frozenset(s) for i in range(1,A+1) for s in it.combinations(range(A),i)]
    masks=range(1<<len(T)) if A==3 else range(0,1<<len(T),37)
    for mask in masks:
        w={t:1+(i%3) for i,t in enumerate(T) if mask>>i&1}
        for l in range(2,A+1):
            prune_controls(A,w,l)

# Targeted strict pruning control: add one light singleton type to a large
# explicit 5-vertex-path pattern on two other anchors.
w={frozenset((0,)):200, frozenset((1,)):200,
   frozenset((0,1)):100, frozenset((2,)):1}
prune_controls(3,w,2)
assert count["strict_prune_rescale_controls"]>0

# Literal path characterization for the tiny supplied oracle examples:
# all pairs among a chosen list checked against precisely the path pattern.
def is_path_order(order,edges):
    return all(((min(a,b),max(a,b)) in edges)==(j==i+1)
               for i,a in enumerate(order) for j,b in enumerate(order) if i<j)

def literal_bipartite_incidence(A,w,l):
    B=[]
    edges=set()
    for T,v in sorted(w.items(),key=lambda z:tuple(sorted(z[0]))):
        for _ in range(v):
            b=A+len(B)
            B.append(b)
            for a in T:
                edges.add((a,b))
    # Enumerate literal patterns in a bounded example, without using any
    # graph algorithm; every edge and nonedge in each assignment is tested.
    count_paths=0
    if len(B)>=l+1:
        for even in it.permutations(range(A),l):
            for odd in it.permutations(B,l+1):
                seq=[]
                for i in range(l):
                    seq.extend((odd[i],even[i]))
                seq.append(odd[-1])
                count_paths+=int(is_path_order(seq,edges))
                count["literal_bipartite_pattern_controls"]+=1
    assert count_paths==2*phi2(A,w,l)[0]

for A,types in [(2,[(0,),(1,),(0,1)]),(3,[(0,),(1,),(2,),(0,1),(1,2),(0,2),(0,1,2)]),
                (4,[(0,1),(1,2),(2,3),(0,3)])]:
    w={frozenset(t):1 for t in types}
    for l in range(2,A+1):
        literal_bipartite_incidence(A,w,l)

# Finite checks of the odd-cycle-delete lower construction. Use a single
# named choice of each clone and verify all omission patterns.
for l in range(4,17):
    A=l+1
    E={tuple(sorted((i,A+j))) for j in range(A) for i in (j,(j+1)%A)}
    for omit in range(A):
        odd=[A+(omit+j)%A for j in range(A)]
        even=[(omit+j+1)%A for j in range(A-1)]
        seq=[]
        for j in range(A-1):
            seq.extend((odd[j],even[j]))
        seq.append(odd[-1])
        assert is_path_order(seq,E)
        count["literal_cycle_omission_patterns"]+=1
    for u in (1,2,3,5,10):
        m=2*A*u
        lower=A*u**A
        assert lower>4*u**A
        count["unbounded_refutation_exact_comparisons"]+=1
    examples[f"P{2*l+1}"]={"cycle_singletons":A,"clone_class_count":A,
                            "factor_numerator":A,"factor_denominator":4}

# Tiny full five-vertex patterns in all labelled graphs on five vertices.
all_pairs=list(it.combinations(range(5),2))
for mask in range(1<<len(all_pairs)):
    E={e for j,e in enumerate(all_pairs) if mask>>j&1}
    found=sum(is_path_order(o,E) for o in it.permutations(range(5)))
    assert found in (0,2)
    if found:
        for o in it.permutations(range(5)):
            if not is_path_order(o,E):
                continue
            a,b=o[1],o[3]
            Na={j for j in range(5) if tuple(sorted((a,j))) in E}
            Nb={j for j in range(5) if tuple(sorted((b,j))) in E}
            assert o[2] in Na&Nb and o[0] in Na-Nb and o[4] in Nb-Na
            count["literal_p5_anchor_witnesses"]+=1
    count["literal_five_vertex_graph_masks"]+=1

print(json.dumps({"checks":dict(sorted(count.items())),"examples":examples},
                 indent=2,sort_keys=True))
