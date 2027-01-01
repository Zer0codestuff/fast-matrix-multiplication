#!/usr/bin/env python3
"""Finite combinatorial-incidence controls for the edge-order theorem."""
import itertools as it
import json
from collections import Counter

count = Counter()
examples = {}
def pair(a,b):
    return (a,b) if a<b else (b,a)

def cycle_sets(n, length):
    result = []
    for S in it.combinations(range(n), length):
        for rest in it.permutations(S[1:]):
            if rest[0] > rest[-1]:
                continue
            seq=(S[0],)+rest
            result.append(tuple(pair(seq[i],seq[(i+1)%length]) for i in range(length)))
    return result

def peak6(order, six):
    p = {e:i for i,e in enumerate(order)}
    for seq in six:
        if not all(e in p for e in seq):
            continue
        for offset in (0,1):
            if all(p[seq[i]]>p[seq[(i-1)%6]] and p[seq[i]]>p[seq[(i+1)%6]]
                   for i in range(offset,6,2)):
                return True
    return False

def run(h, order, check_facets=False, detail=False):
    # F contains only complement edges. Original s_i=2*i and p_i=2*i+1.
    N = [{i^1} for i in range(2*h)]
    support = [frozenset((i//2,)) for i in range(2*h)]
    P = set()
    bad = False
    if check_facets:
        facets = {frozenset(f) for f in it.product(*( (2*i,2*i+1) for i in range(h)))}
    for a,b in order:
        u,v,x=2*a,2*b,len(N)
        assert v not in N[u] and u not in N[v]
        new_neighbors = N[u] | N[v]
        if not bad:
            # The exact criterion local to the operation, not a graph search.
            bad = bool(N[u]&N[v] or any(N[y]&new_neighbors for y in new_neighbors))
        N[u].add(v); N[v].add(u)
        N.append(set(new_neighbors))
        support.append(frozenset((a,b)))
        P.add((a,b))
        for y in new_neighbors:
            N[y].add(x)
        count["subdivision_steps"]+=1
        # Both endpoints of each *added* edge satisfy the support invariant.
        for y in N[x]:
            A,B=support[x],support[y]
            assert A&B or any(pair(i,j) in P for i in A for j in B)
            count["support_new_aux_edge_checks"]+=1
        assert support[u].isdisjoint(support[v]) and pair(a,b) in P
        if check_facets:
            replacement=set()
            hit=0
            for f in facets:
                if u in f and v in f:
                    hit+=1
                    replacement.add(frozenset((f-{u})|{x}))
                    replacement.add(frozenset((f-{v})|{x}))
                else:
                    replacement.add(f)
            assert hit and len(replacement)==len(facets)+hit
            facets=replacement
            literal=set()
            for f in facets:
                assert len(f)==h
                count["facet_visits"]+=1
                literal.update(it.combinations(sorted(f),2))
            for i,j in it.combinations(range(x+1),2):
                assert ((i,j) in literal) == (j not in N[i])
                count["literal_facet_pair_checks"]+=1
    # All triangles independently tested via common-neighbor incidence per edge.
    literal_bad=False
    for i, neigh in enumerate(N):
        assert i not in neigh
        for j in neigh:
            assert i in N[j]
            if j>i:
                literal_bad |= bool(neigh & N[j])
                count["final_edge_triangle_checks"]+=1
    assert literal_bad==bad
    assert all(2*i+1 in N[2*i] for i in range(h))
    assert all((2*j in N[2*i]) == ((i,j) in P) for i,j in it.combinations(range(h),2))
    count["graph_order_trials"]+=1
    if detail:
        return bad, {"dimension_parameter":h, "subdivisions":len(order), "vertices":len(N),
                     "complement_edges":sum(map(len,N))//2,
                     "facets":len(facets) if check_facets else None,
                     "triangle_free_complement":not bad,
                     "conjectured_minimum":(len(N)+h-3+2*(h-1)-1)//(2*(h-1)) if h>=2 else None,
                     "maximum_independent_set_size_of_sphere_graph":2 if not bad else None}
    return bad

# Complete small-girth input census (h=2,...,6).
for h in range(2,7):
    universe=list(it.combinations(range(h),2))
    index={e:i for i,e in enumerate(universe)}
    forbidden=[sum(1<<index[e] for e in c)
               for k in range(3,min(5,h)+1) for c in cycle_sets(h,k)]
    six=cycle_sets(h,6)
    for mask in range(1<<len(universe)):
        count["small_input_masks"]+=1
        if any((mask & f)==f for f in forbidden):
            continue
        E=[e for i,e in enumerate(universe) if mask>>i&1]
        assert not run(h,E)
        count["small_girth_at_least_six"]+=1
        if h<=4:
            for order in it.permutations(E):
                assert not run(h,order)
                count["small_forest_all_orders"]+=1

# Every order of a labelled six-cycle; exact independent peak condition.
for cycle in cycle_sets(6,6):
    for order in it.permutations(sorted(cycle)):
        expected=peak6(order,[cycle])
        assert run(6,order)==expected
        count["six_cycle_all_orders"]+=1
        count["six_cycle_peak_orders"]+=int(expected)

# All 3+3 bipartite graphs, with six possible relative row orders.
universe=list(it.product(range(3),range(3,6)))
rectangles=[frozenset(it.product(A,B)) for A in it.combinations(range(3),2)
            for B in it.combinations(range(3,6),2)]
for mask in range(1<<9):
    E=[e for i,e in enumerate(universe) if mask>>i&1]
    if any(R<=set(E) for R in rectangles):
        continue
    for row_order in it.permutations(range(3)):
        for reverse_tie in (False,True):
            rank={v:i for i,v in enumerate(row_order)}
            order=sorted(E,key=lambda e:(rank[e[0]],-e[1] if reverse_tie else e[1]))
            assert not run(6,order)
            count["bipartite_row_order_checks"]+=1

# Literal facet controls and the finite eight-dimensional parameter witness.
theta=[(0,4),(0,5),(0,6),(1,4),(1,7),(2,5),(2,7),(3,6),(3,7)]
assert len(theta)==9 and not any(set(c)<=set(theta) for k in (3,4,5) for c in cycle_sets(8,k))
bad,ex=run(8,theta,True,True)
assert not bad and ex["vertices"]==25 and ex["conjectured_minimum"]==3
examples["theta_3_3_3"] = ex
cycle6=[(0,1),(0,5),(1,2),(2,3),(3,4),(4,5)]
bad,ex=run(6,cycle6,True,True)
assert not bad and ex["vertices"]==18 and ex["conjectured_minimum"]==3
examples["cycle6"] = ex
for h,E in [(2,[]),(3,[(0,1),(1,2)]),(4,[(0,1),(0,2),(0,3)]),(6,[(0,1),(0,5),(1,2),(2,3),(3,4),(4,5)])]:
    assert not run(h,E,True)
    count["small_literal_facet_instances"]+=1
# Ordinary finite incidence of 2-subsets (no designs, fields, or data structures).
for k in range(3,20):
    E=[]
    for j,(a,b) in enumerate(it.combinations(range(k),2),k):
        E.extend(((a,j),(b,j)))
    h=k+k*(k-1)//2
    bad,ex=run(h,sorted(E),False,True)
    assert not bad
    examples[f"subdivided_complete_graph_{k}"]=ex

# Literal capped-prism facet and pair incidence checks.
def base_facets(h, order):
    facets={frozenset(f) for f in it.product(*((2*i,2*i+1) for i in range(h)))}
    for i,(a,b) in enumerate(order,2*h):
        u,v=2*a,2*b
        updated=set()
        for f in facets:
            if u in f and v in f:
                updated.add(frozenset((f-{u})|{i}))
                updated.add(frozenset((f-{v})|{i}))
            else:
                updated.add(f)
        facets=updated
    return facets

def capped_prism(h, order, t, exhaustive_flag=False):
    K=base_facets(h,order)
    N=2*h+len(order)
    base_edges=set()
    for f in K:
        base_edges.update(it.combinations(sorted(f),2))
    facets=set()
    for f in K:
        v=sorted(f)
        for i in range(t-1):
            for j in range(len(v)):
                facets.add(frozenset([i*N+x for x in v[:j+1]]+
                                     [(i+1)*N+x for x in v[j:]]))
        facets.add(f|{t*N})
        facets.add(frozenset((t-1)*N+x for x in f)|{t*N+1})
    n=t*N+2
    assert len(facets)==len(K)*((t-1)*h+2)
    literal=set()
    ridges=Counter()
    for f in facets:
        assert len(f)==h+1
        literal.update(it.combinations(sorted(f),2))
        for x in f:
            ridges[f-{x}]+=1
            count["prism_ridge_incidence_visits"]+=1
    assert all(v==2 for v in ridges.values())
    def expected(x,y):
        if y>=t*N:
            if x>=t*N:
                return False
            return x//N == (0 if y==t*N else t-1)
        i,u=divmod(x,N); j,v=divmod(y,N)
        if i==j:
            return pair(u,v) in base_edges
        return j==i+1 and u<=v and (u==v or pair(u,v) in base_edges)
    for x,y in it.combinations(range(n),2):
        assert ((x,y) in literal)==expected(x,y)
        count["prism_literal_pair_checks"]+=1
    if exhaustive_flag:
        faces=set()
        for f in facets:
            for k in range(len(f)+1):
                faces.update(frozenset(s) for s in it.combinations(f,k))
        for k in range(n+1):
            for s in it.combinations(range(n),k):
                clique=all(e in literal for e in it.combinations(s,2))
                assert clique==(frozenset(s) in faces)
                count["prism_all_subset_flag_checks"]+=1
    return {"base_vertices":N,"layers":t,"vertices":n,
            "facet_count":len(facets),"ridge_count":len(ridges),
            "independence_upper_bound":2*t,
            "dimension_parameter":h+1}
for t in (2,3):
    examples[f"capped_square_{t}"]=capped_prism(2,[],t,True)
for t in (2,3,4,5):
    examples[f"capped_cycle6_sphere_{t}"]=capped_prism(6,cycle6,t)
    examples[f"capped_theta_sphere_{t}"]=capped_prism(8,theta,t)

print(json.dumps({"checks":dict(sorted(count.items())),"examples":examples},
                 indent=2,sort_keys=True))
