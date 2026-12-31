#!/usr/bin/env python3
"""Finite literal checks, not an algorithm for enumerating MIS in general."""
from itertools import combinations as C, product
from collections import Counter, defaultdict
from math import comb, prod
import json
cnt = Counter()
summary = Counter()

def check(x, label):
    assert x, label
    cnt[label] += 1

def adj_from_edges(n,edges):
    adj=[0]*n
    for a,b in edges:
        assert 0<=a<b<n
        adj[a]|=1<<b
        adj[b]|=1<<a
    return adj

def mask(s):
    return sum(1<<v for v in s)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def edge_list(adj):
    return [(v,w) for v,b in enumerate(adj) for w in bits(b) if v<w]

def is_ind(adj,T):
    m=mask(T)
    return not any(adj[v]&m for v in T)

def is_mis(adj,T):
    if not is_ind(adj,T): return False
    m=mask(T)
    covered=m
    for v in T: covered|=adj[v]
    return covered == (1<<len(adj))-1

def facets(T):
    return [T[:i]+T[i+1:] for i in range(len(T))]

def simplex_fixture(adj,k,chosen,parts):
    # Parts are physical labels; -1 is excluded.
    n=len(adj)
    trans=[T for T in chosen if sorted(parts[v] for v in T)==list(range(k))]
    F={}
    used=[]
    for T in trans:
        check(is_mis(adj,T),"retained_original_maximality")
        ft=facets(T)
        if any(f in F for f in ft): continue
        for f in ft: F[f]=T
        used.append(T)
    maxd=max(((adj[v]&mask(w for w in range(n) if parts[w]==parts[v])).bit_count()
              for v in range(n) if parts[v]>=0),default=0)
    check(len(F)== k*len(used),"facet_disjoint_count")
    actual=Counter()
    for S in C(range(n),k):
        if all(B in F for B in facets(S)):
            check(is_ind(adj,S),"simplex_literal_independence")
            check(sorted(parts[v] for v in S)==list(range(k)),"simplex_literal_transversality")
            for B in facets(S):
                u=next(v for v in F[B] if v not in B)
                x=next(v for v in S if v not in B)
                check(parts[u]==parts[x],"same_part_completion")
                check(x==u or (adj[u]>>x)&1,"maximality_forces_debit")
                actual[B]+=1
                if x!=u:
                    summary["alternative_completion_incidences"]+=1
    for B,T in F.items():
        check(1<=actual[B]<=1+maxd,"per_facet_cap")
    check(sum(actual.values())<=len(F)*(1+maxd),"total_simplex_cap")
    summary["physical_selected_sets"]+=len(used)
    summary["physical_simplices"]+=sum(actual.values())//k

def small_case(n,edges,seed):
    adj=adj_from_edges(n,edges)
    omega=max((k for k in range(n+1) if any(all((adj[v]>>w)&1
             for v,w in C(T,2)) for T in C(range(n),k))),default=0)
    for k in range(3,n+1):
        chosen=[T for T in C(range(n),k) if is_mis(adj,T)]
        ff=defaultdict(list)
        for T in chosen:
            for B in facets(T):
                ff[B].append(next(v for v in T if v not in B))
        for B,ext in ff.items():
            check(len(ext)<=omega,"completion_clique_cap")
            for u,v in C(ext,2):
                check((adj[u]>>v)&1,"completion_clique_literal_edge")
        for v in range(n):
            shows=sum(v in T for T in chosen)
            thick=sum(len(ext) for B,ext in ff.items() if v in B)
            check(thick==(k-1)*shows,"vertex_face_incidence")
            check((k-1)*shows<=omega*comb(n-1,k-2),"vertex_count_cap")
        if chosen:
            # Three distinct physical slot assignments, each retaining an
            # actual selected set, and an arbitrary additional assignment.
            for j in range(min(3,len(chosen))):
                p=[(seed+7*v+3*j)% (k+1)-1 for v in range(n)]
                for i,v in enumerate(chosen[j]): p[v]=i
                simplex_fixture(adj,k,chosen,p)
            simplex_fixture(adj,k,chosen,[(seed+5*v)%k for v in range(n)])
    summary["small_graphs"]+=1

for n in range(3,7):
    es=list(C(range(n),2))
    for g in range(1<<len(es)):
        small_case(n,[e for i,e in enumerate(es) if (g>>i)&1],g)
# Multi-order full simplexes with genuine non-selected completions:
# k disjoint edges, one vertex per edge; parity half of the words.
for k in range(3,9):
    adj=adj_from_edges(2*k,[(2*i,2*i+1) for i in range(k)])
    T=[tuple(2*i+v for i,v in enumerate(w)) for w in product(range(2),repeat=k) if sum(w)%2==0]
    simplex_fixture(adj,k,T,[i//2 for i in range(2*k)])

# Exact rational fractional vertex rounding. All probability weights
# are integer multiples of 1/4. The last class is exceptional.
D=4
ps=[(a,b,D-a-b) for a in range(D+1) for b in range(D-a+1)]
for n in (3,4):
    es=list(C(range(n),2))
    for z in range(120):
        weights=[ps[(11*z+7*v+3*v*z)%len(ps)] for v in range(n)]
        E=[e for i,e in enumerate(es) if (z>>i)&1]
        tot=ex=inte=0
        for labels in product(range(3),repeat=n):
            w=prod(weights[v][labels[v]] for v in range(n))
            tot+=w
            ex+=w*labels.count(2)
            inte+=w*sum(labels[u]==labels[v]<2 for u,v in E)
            cnt["literal_fractional_assignments"]+=1
        check(tot==D**n,"rounding_probability_mass")
        check(ex==D**(n-1)*sum(w[2] for w in weights),"rounding_exception_expectation")
        raw=sum(weights[u][c]*weights[v][c] for u,v in E for c in range(2))
        check(inte==D**(n-2)*raw,"rounding_internal_expectation")
        # Integral on S_c^2 uses two oriented rectangles per undirected edge.
        directed=sum(weights[u][c]*weights[v][c] for u in range(n) for v in range(n)
                     if u!=v and tuple(sorted((u,v))) in E for c in range(2))
        check(directed==2*raw,"oriented_integral_factor")
        summary["rounding_instances"]+=1

def make_RS(h,A):
    T=[((0,z),(1,z+a),(2,z+2*a)) for z in range(h) for a in A]
    V=sorted(set(v for t in T for v in t))
    idx={v:i for i,v in enumerate(V)}
    R=set(tuple(sorted((idx[u],idx[v]))) for t in T for u,v in C(t,2))
    target={tuple(sorted(idx[v] for v in t)) for t in T}
    triangle=set()
    for S in C(range(len(V)),3):
        if all(e in R for e in C(S,2)):
            triangle.add(S)
    check(triangle==target,"RS_all_triangles_literal")
    f=Counter(e for S in triangle for e in C(S,2))
    check(set(f)==R and set(f.values())=={1},"RS_unique_edge_triangle")
    check(len(triangle)==h*len(A),"RS_triangle_count")
    return V,R,target

def construct(H,A):
    h=len(H)
    V,R,target=make_RS(h,A)
    p=len(V)
    q=p+3*h
    edges=set()
    for u,v in C(range(p),2):
        if V[u][0]!=V[v][0] and (u,v) not in R:
            edges.add((u,v))
    for u,v in edge_list(H):
        edges.add((p+u,p+v))
    for a in range(h):
        for b in range(h):
            if a!=b:
                edges.add((p+a,p+h+b))
                edges.add((p+a,p+2*h+b))
    for u,(i,_) in enumerate(V):
        for a in range(h): edges.add((u,p+i*h+a))
    G=adj_from_edges(q,edges)
    # A K4 contains an edge with two adjacent common neighbors:
    # inspect the literal finite intersections and count all such pairs.
    for u,v in edge_list(G):
        common=G[u]&G[v]
        for x in bits(common):
            check(not G[x]&common,"constructed_graph_K4_free")
    for u,v in C(range(h),2):
        check(((G[p+u]>>(p+v))&1)==((H[u]>>v)&1),"literal_induced_H")
    covered=0
    alltri=sorted(target)+[(p+v,p+h+v,p+2*h+v) for v in range(h)]
    for T in alltri:
        check(is_ind(G,T),"constructed_triple_independence")
        N=mask(T)
        for v in T: N|=G[v]
        for v in range(q): check((N>>v)&1,"constructed_triple_domination")
        check(is_mis(G,T),"constructed_triple_maximality")
        covered|=mask(T)
    check(covered==(1<<q)-1,"every_vertex_covered")
    check(len(set(alltri))==h*len(A)+h,"distinct_designated_triples")
    check(3*h<=q<=9*h,"constructed_vertex_budget")
    summary["constructed_graphs"]+=1
    summary["constructed_vertices"]+=q

for h in (1,2,3,4,5):
    es=list(C(range(h),2))
    AP=[tuple(a for a in range(h) if m>>a&1) for m in range(1,1<<h)]
    AP=[a for a in AP if not any(x!=z and x+z==2*y for x,y,z in product(a,repeat=3))]
    for m in range(1<<len(es)):
        H=adj_from_edges(h,[e for i,e in enumerate(es) if m>>i&1])
        if any(all((H[u]>>v)&1 for u,v in C(T,2)) for T in C(range(h),3)):
            continue
        construct(H,AP[m%len(AP)])
# A real nontrivial connected triangle-free input, and literal Mycielski
# enlargement (checks structural embedding only; no coloring solver).
H=adj_from_edges(5,[(0,1),(1,2),(2,3),(3,4),(0,4)])
for r in range(2):
    h=len(H)
    def in_A(a):
        while a:
            if a%3==2:return False
            a//=3
        return True
    A=tuple(a for a in range(h) if in_A(a))
    construct(H,A)
    E=edge_list(H)
    H=adj_from_edges(2*h+1, E+
            [tuple(sorted((u,h+v))) for u,v in E]+
            [tuple(sorted((v,h+u))) for u,v in E]+
            [(h+v,2*h) for v in range(h)])

print(json.dumps({"checks":dict(sorted(cnt.items())),"total_exact_controls":sum(cnt.values()),
                  "summary":dict(sorted(summary.items()))},sort_keys=True,indent=2))
