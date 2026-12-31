#!/usr/bin/env python3
"""Exact finite controls for the branch-antichain induced-forest proof.
No random graph generation; all finite fixtures are literal deterministic
instances or exhaustive small finite choices. Pure Python standard library.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product, islice
from math import comb
import json

checks = Counter()
stats = Counter()

def guard(name, predicate):
    assert predicate, name
    checks[name] += 1

def subsets(N):
    return [frozenset(c) for k in range(N+1) for c in combinations(range(N), k)]

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def f(k, p):
    if k <= 1:
        return Q(0)
    return 1-(1-p)**k-k*p*(1-p)**(k-1)

# Exact coefficientwise integration: f_k(p)=sum_{j>=2}
# (-1)^j(j-1) choose(k,j) p^j.  Divide by p^2 and integrate.
for k in range(129):
    integral=sum((Q((-1)**j*(j-1)*comb(k,j),j-1)
                  for j in range(2,k+1)), Q(0))
    guard("collision_integral", integral == max(0,k-1))
    for p in (Q(1,2),Q(1,3),Q(2,3),Q(3,4),Q(1)):
        direct=sum((comb(k,j)*p**j*(1-p)**(k-j) for j in range(2,k+1)),Q(0))
        guard("literal_binomial", f(k,p)==direct)
        guard("collision_pair_bound", 0<=direct<=choose(k,2)*p*p)
    partial=Q(0)
    for j in range(1,65):
        p=Q(1,2**j)
        partial+=f(k,p)/p
        guard("dyadic_collision_debit",partial<=2*integral)
    stats["degree_values"]+=1

# Every edge and every retained subset are physical sets of vertices.
def check_lower(a,b,flags):
    edge={(i,j) for (i,j), present in zip(product(range(a),range(b)),flags)
          if present}
    neigh=[frozenset(j for j in range(b) if (i,j) in edge) for i in range(a)]
    d=Q(2*len(edge),a+b)
    cap=max(Q(1),d)
    J=(8*cap.numerator+cap.denominator-1)//cap.denominator
    old=[]
    for T in subsets(b):
        removed={i for i in range(a) if len(neigh[i]&T)>=2}
        A=set(range(a))-removed
        phys={(i,j) for i,j in edge if i in A and j in T}
        adeg=[sum(i==u for u,v in phys) for i in A]
        guard("physical_star_degrees",all(x<=1 for x in adeg))
        guard("physical_deletion",len(A)+len(removed)==a and
              len(A)+len(T)==a+len(T)-len(removed))
        old.append((len(T),len(A)+len(T),len(removed)))
    mx=max(size for k,size,loss in old)
    guard("star_excess", Q(mx)>=Q(a+b,2)+Q(a+b,8*2**J))
    for num,den in ((1,2),(1,4),(3,4),(1,3)):
        exp_total=sum(size*num**k*(den-num)**(b-k) for k,size,loss in old)
        exp_loss=sum(loss*num**k*(den-num)**(b-k) for k,size,loss in old)
        p=Q(num,den)
        expected_loss=sum((f(len(Nv),p) for Nv in neigh),Q(0))
        guard("literal_collision_expectation",Q(exp_loss,den**b)==expected_loss)
        guard("literal_retained_expectation",Q(exp_total,den**b)==a+b*p-expected_loss)
        guard("expectation_maximum",Q(exp_total,den**b)<=mx)
    if 4*b>=a+b:
        vals=[sum((f(len(Nv),Q(1,2**j)) for Nv in neigh),Q(0))*2**j
              for j in range(1,J+1)]
        guard("degree_sum_dyadic",sum(vals,Q(0))<=2*len(edge))
        guard("good_dyadic_scale",min(vals)<=Q(a+b,8))
    stats["actual_lower_graphs"]+=1
    stats["actual_star_sets"]+=len(old)

for a in range(1,5):
    for b in range(1,min(a,3)+1):
        for flags in product((False,True),repeat=a*b):
            check_lower(a,b,flags)
# Additional explicit 4x4 controls, with deterministic edge patterns
# rather than packed integer encodings.
for z in range(240):
    flags=tuple(((i+1)*(j+3)+z*(i+j+1)+z//7)%17 < (z%17)
                for i,j in product(range(4),repeat=2))
    check_lower(4,4,flags)

def tree_nodes(N,L):
    B=2**L
    assert N%B==0
    return tuple((start,start+width) for width in (2**j for j in range(1,L+1))
                 for start in range(0,N,width))

def branch(nodes,T):
    return [i for i,(l,r) in enumerate(nodes)
            if any(l<=t<(l+r)//2 for t in T)
            and any((l+r)//2<=t<r for t in T)]

def comparable(u,v):
    a,b=u;c,d=v
    return (a<=c and d<=b) or (c<=a and b<=d)

def C4(edge_rows,T,kept):
    # Literal finite 4-edge witness check, not a graph-optimization routine.
    return any(len(edge_rows[u]&edge_rows[v]&T)>=2
               for u,v in combinations(sorted(kept),2))

def build_rows(N,nodes,inj):
    assert len(set(inj))==len(nodes)==N-N//(max(r-l for l,r in nodes))
    rows=[set() for _ in range(N)]
    for (l,r),a in zip(nodes,inj):
        rows[a].update(range(l,r))
    return tuple(frozenset(r) for r in rows)

def check_branch_banks(N,L,full):
    nodes=tree_nodes(N,L)
    M=N//2**L
    inj=tuple(reversed(range(N)))[:len(nodes)]
    rows=build_rows(N,nodes,inj)
    guard("actual_layer_edge_count",sum(map(len,rows))==N*L)
    for y in range(N):
        guard("actual_leaf_ancestor_count",sum(y in r for r in rows)==L)
    if full:
        Ts=subsets(N)
        Rs=subsets(N)
    else:
        Ts=[frozenset(c) for k in range(5) for c in combinations(range(N),k)]
        Ts += [frozenset(i for i in range(N) if ((i+1)*(z+3)+i*i)%19<z%19)
               for z in range(160)]
        Rs=[]
    for T in Ts:
        ids=branch(nodes,T)
        nblocks=sum(any(l<=t<l+2**L for t in T)
                    for l in range(0,N,2**L))
        guard("literal_branch_count",len(ids)==len(T)-nblocks)
        guard("literal_branch_size",len(T)-M<=len(ids)<=len(T))
        for i,j in combinations(ids,2):
            if comparable(nodes[i],nodes[j]):
                common=rows[inj[i]]&rows[inj[j]]&T
                guard("physical_four_cycle",len(common)>=2 and inj[i]!=inj[j])
                u,v=sorted(common)[:2]
                guard("four_distinct_edges",
                      len({(inj[i],u),(inj[i],v),(inj[j],u),(inj[j],v)})==4)
        # Exact maximal antichain among these branching nodes via tree
        # disjointness: all bottom branching nodes are pairwise disjoint.
        bottom=[i for i in ids if not any(j!=i and nodes[i][0]<=nodes[j][0]
                                         and nodes[j][1]<=nodes[i][1]
                                         for j in ids)]
        for i,j in combinations(bottom,2):
            guard("bottom_disjoint",not(rows[inj[i]]&rows[inj[j]]))
        guard("bottom_two_leaves",2*len(bottom)<=len(T))
        if full:
            Aall=frozenset(range(N))
            for R in Rs:
                kept=Aall-R
                selected=[i for i in ids if inj[i] in kept]
                if any(comparable(nodes[i],nodes[j]) for i,j in combinations(selected,2)):
                    guard("physical_retained_cycle",C4(rows,T,kept))
                if not C4(rows,T,kept):
                    guard("acyclic_necessary_antichain",all(not comparable(nodes[i],nodes[j])
                                      for i,j in combinations(selected,2)))
                    guard("retained_branch_half",2*len(selected)<=len(T))
                    guard("deleted_branch_debit",2*len(set(inj[i] for i in ids)&R)
                          >=len(T)-2*M)
                stats["physical_ancestor_retained_pairs"]+=1
        stats["actual_leaf_sets"]+=1
    stats["actual_ancestor_layers"]+=1

for N,L in ((2,1),(4,1),(4,2),(6,1),(8,1),(8,2),(8,3),(16,2),(16,3),(16,4)):
    check_branch_banks(N,L,N<=8)

# Independent enumerations of injections, with actual distinct images.
for N in range(2,7):
    for b in range(1,min(N,4)+1):
        maps=list(permutations(range(N),b))
        for R in subsets(N):
            r=len(R)
            counts=Counter(sum(v in R for v in m) for m in maps)
            for h in range(1,b+1):
                literal=Q(sum(v for k,v in counts.items() if k>=h),len(maps))
                formula=Q(sum(choose(r,k)*choose(N-r,b-k)
                              for k in range(h,b+1)),comb(N,b))
                guard("literal_injection_hypergeometric",literal==formula)
                guard("injection_union_bound",literal<=comb(b,h)*Q(r,N)**h)
            stats["literal_injections"]+=len(maps)

# Exact general numerical tail bound, including b<h and r<h.
for N in range(2,37):
    for s in range(1,N+1):
        h=(s+3)//4
        for b in range(s+1):
            for r in (0,s//3,s//2,s):
                literal=Q(sum(choose(r,k)*choose(N-r,b-k)
                              for k in range(h,b+1)),comb(N,b))
                guard("full_branch_tail_union",literal<=choose(b,h)*Q(r,N)**h)
                guard("quarter_power_tail",literal**4 <= 2**(4*s)*Q(s,N)**s)
                stats["hypergeometric_rows"]+=1

# Physically superpose layers in both orientations. Check the branch debit
# from each actual constituent whenever the union has no 4-cycle.
for N,L in ((4,2),(6,1),(8,2),(8,3)):
    nodes=tree_nodes(N,L)
    raw=[tuple((i+shift)%N for i in (range(N) if z%2==0 else reversed(range(N))))
         for z,shift in enumerate((0,1,3,2))]
    layers=[]
    union=[set() for _ in range(N)]
    for j,perm in enumerate(raw):
        inj=perm[:len(nodes)]
        rows=build_rows(N,nodes,inj)
        if j<2:
            phys={(i,k) for i,row in enumerate(rows) for k in row}
        else:
            phys={(k,i) for i,row in enumerate(rows) for k in row}
        guard("oriented_layer_edge_count",len(phys)==N*L)
        for i,k in phys:union[i].add(k)
        layers.append((j<2,inj,rows))
    union=tuple(frozenset(r) for r in union)
    guard("superposition_budget",sum(map(len,union))<=4*N*L)
    Aall=frozenset(range(N)); SS=subsets(N)
    for X in SS:
        for Y in SS:
            if not C4(union,Y,X):
                for forward,inj,rows in layers:
                    T,K=(Y,X) if forward else (X,Y)
                    ids=branch(nodes,T)
                    guard("superposition_cycle_persistence",not C4(rows,T,K))
                    hits=sum(inj[i] not in K for i in ids)
                    guard("superposition_branch_debit",2*hits>=len(T)-2*N//2**L)
            stats["actual_union_retained_pairs"]+=1

# Probability and edge-count arithmetic constants, exactly rational.
gamma=Q(1,2**12); r=16; D0=128/gamma
guard("D0_integer",D0==2**19)
guard("small_pair_constant",9*2**16*gamma**2==Q(9,256)<Q(1,16))
geo=(1-Q(1,16))**-2-1
guard("geometric_total",geo==Q(31,225))
guard("positive_good_probability",2*geo+Q(1,32)+Q(1,4)<1)
for s in range(1,41):
    for mult in (1,2,3):
        N=4096*s*mult
        Tcount=comb(N,s)
        Rcount=sum(comb(N,j) for j in range(s+1))
        guard("actual_count_union_guard",Q(Tcount*Rcount*2**(r*s))*Q(s,N)**(4*s)
              <= (s+1)*Q(1,16)**s)
for N in range(1,100):
    guard("large_pair_constant",2*Q(1,64)**N<=Q(1,32))
for j in range(1,97):
    d=8*int(D0)+128+j*32
    L=(d-4*int(D0))//32
    guard("average_degree_budget",32*L+4*D0<=d)
    guard("exponent_floor",64*L>=d)
    # 3*2^-L <= 2^(-d/128): integer guard using exponent differences.
    guard("final_excess_exponent",128*L-d>=256)
# Literal large two-side density fixtures of ordinary complete bipartite
# graphs with some diagonal edges absent; show the immediate edge-count
# forest exclusion whenever the two sides are at least half the part.
for N in (9,10,11,12):
    rows=[frozenset(j for j in range(N) if N<=10 or j!=i) for i in range(N)]
    half=(N+1)//2
    SS=[frozenset(c) for k in range(half,N+1)
        for c in islice(combinations(range(N),k),80)]
    for X in SS:
        for Y in SS:
            edges=sum(len(rows[i]&Y) for i in X)
            guard("physical_large_pair_edges",edges>2*N)
            stats["actual_large_pair_sets"]+=1

out={"result":"PASS","checks":dict(sorted(checks.items())),
     "total_exact_checks":sum(checks.values()),
     "stats":dict(sorted(stats.items()))}
print(json.dumps(out,indent=2,sort_keys=True))
