#!/usr/bin/env python3
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import product, combinations
import json, random

C=Counter()
def ck(tag, ok):
    assert ok, tag
    C[tag]+=1

def arcs(g,v): return sorted(g[v])
def depth(g,r):
    dist={r:0}; par={r:-1}; todo=[r]
    for v in todo:
        for w in arcs(g,v):
            if w==par[v]: continue
            assert w not in dist
            dist[w]=dist[v]+1; par[w]=v; todo.append(w)
    return dist,par

def components(g):
    seen=set(); cs=[]
    for v in range(len(g)):
        if v not in seen:
            ds,_=depth(g,v); seen.update(ds); cs.append(sorted(ds))
    return cs

def forest(n,edges):
    g=[{} for _ in range(n)]
    for a,b in edges:
        if b in depth(g,a)[0]: return None
        g[a][b]=set(); g[b][a]=set()
    return g

def put(g,u,v,R):
    g[u][v]=set(R); g[v][u]={(b,a) for a,b in R}

def legal(g,labs):
    return all((labs[u],labs[v]) not in R for u in range(len(g)) for v,R in g[u].items())

def relation(p,d,rng,ordinary=False,forced=None):
    if ordinary: return {(a,a) for a in range(p)}
    R=set()
    for k in range(d):
        perm=list(range(p)); rng.shuffle(perm)
        if forced is not None and k==0:
            a,b=forced; j=perm.index(b); perm[a],perm[j]=perm[j],perm[a]
        R.update((a,b) for a,b in enumerate(perm))
    return R

def sparse(R,p,d):
    ck('forbidden_row_degree',all(sum(a==x for a,b in R)<=d for x in range(p)))
    ck('forbidden_column_degree',all(sum(b==x for a,b in R)<=d for x in range(p)))

def volume(g,u,p,d,weights):
    ds,_=depth(g,u); rho=Q(d,p-d)
    return sum(Q(weights[z])*rho**ell for z,ell in ds.items())

# Enumerate all exact finite repair outcomes, with probabilities of the
# variable allowed-set branches multiplied, not a resampling approximation.
def outcomes(g,labs,p,u,parent,pc,R):
    choices=[i for i in range(p) if (i,pc) not in R]
    assert labs[u] not in choices and choices
    for a in choices:
        rows=[({u:a},Q(1,len(choices)))]
        for v in arcs(g,u):
            if v==parent or (a,labs[v]) not in g[u][v]: continue
            sub=list(outcomes(g,labs,p,v,u,a,g[v][u]))
            rows=[(dict(old,**{})|new,pr*ps) for old,pr in rows for new,ps in sub]
        yield from rows

def check_repair(g,labs,p,d,u,v,R):
    assert legal(g,labs) and (labs[u],labs[v]) in R
    ds,par=depth(g,u); assert v not in ds
    rows=list(outcomes(g,labs,p,u,-1,labs[v],R)); seen=Counter(); eunit=Q(0); eweight=Q(0); weights=[1+len(a) for a in g]; mincnt=len(ds)+1
    ck('exact_distribution_mass',sum(pr for changes,pr in rows)==1)
    for plan,pr in rows:
        assert u in plan and v not in plan
        nl=labs[:];
        for z,a in plan.items(): nl[z]=a; seen[z]+=pr
        ck('actual_tentative_root_conflict',nl[u]!=labs[u] and (nl[u],labs[v]) not in R)
        ck('actual_tentative_all_edges',legal(g,nl))
        ck('actual_tentative_changed_set',{z for z in range(len(g)) if labs[z]!=nl[z]}==set(plan))
        for z in plan:
            if z!=u:
                pa=par[z]
                ck('actual_propagated_edge',pa in plan and (plan[pa],labs[z]) in g[pa][z])
        eunit+=pr*len(plan); eweight+=pr*sum(weights[z] for z in plan); mincnt=min(mincnt,len(plan))
    for z,ell in ds.items(): ck('exact_visit_probability',seen[z]<=Q(d,p-d)**ell)
    ck('exact_unit_weight_expectation',eunit<=volume(g,u,p,d,[1]*len(g)))
    ck('exact_degree_weight_expectation',eweight<=volume(g,u,p,d,weights))
    ck('exact_deterministic_repair_bound',mincnt<=volume(g,u,p,d,[1]*len(g)))
    C['complete_exact_repair_distributions']+=1

# All labelled forests through four vertices and all actual proper old
# ordinary 3-colour assignments, all potential conflicting links and both sides.
for n in range(2,5):
    edges=list(combinations(range(n),2))
    for bits in range(1<<len(edges)):
        E=[e for i,e in enumerate(edges) if bits>>i&1]
        g=forest(n,E)
        if g is None: continue
        for u,v in E: put(g,u,v,{(i,i) for i in range(3)})
        C['exhaustive_small_forests']+=1
        pairs=[(u,v) for u,v in edges if v not in depth(g,u)[0]]
        for labs in product(range(3),repeat=n):
            if not legal(g,labs):continue
            C['exhaustive_old_colour_assignments']+=1
            for u,v in pairs:
                if labs[u]==labs[v]:
                    R={(i,i) for i in range(3)}
                    check_repair(g,list(labs),3,1,u,v,R)
                    check_repair(g,list(labs),3,1,v,u,R)

rng=random.Random(30122026)
for p,d in [(3,1),(4,1),(5,2),(6,2),(7,3)]:
    for trial in range(75):
        n=6;g=[{} for _ in range(n)];
        # Two independent trees joined only in the hypothetical update.
        for start,end in ((0,3),(3,6)):
            for v in range(start+1,end):
                u=rng.randrange(start,v);R=relation(p,d,rng);sparse(R,p,d);put(g,u,v,R)
        labs=[None]*n
        for root in (0,3):
            labs[root]=rng.randrange(p);ds,par=depth(g,root)
            for v in sorted(ds,key=ds.get):
                if v==root:continue
                pa=par[v];labs[v]=rng.choice([a for a in range(p) if (a,labs[pa]) not in g[v][pa]])
        ck('nonmatching_legal_old_assignment',legal(g,labs))
        u=rng.randrange(3);v=rng.randrange(3,6);R=relation(p,d,rng,forced=(labs[u],labs[v]));sparse(R,p,d)
        check_repair(g,labs,p,d,u,v,R);check_repair(g,labs,p,d,v,u,{(b,a) for a,b in R})

# A literal resumable traversal: one yield per elementary ledger operation.
# Full and raced executions use the same local PRNG tapes. The two sides
# do not modify real labels until one entire plan has finished.
def repair_steps(g,labs,p,u,v,R,seed):
    rng=random.Random(seed); root=u; plan={}; stack=[(root,-1,labs[v],R)]; steps=0
    while stack:
        z,pa,pc,rz=stack.pop();yield ('pop',z); steps+=1
        choices=[]
        for a in range(p):
            yield ('test_label',z,a);steps+=1
            if (a,pc) not in rz:choices.append(a)
        assert choices and labs[z] not in choices
        a=rng.choice(choices);yield ('choose',z,a);steps+=1
        assert z not in plan;plan[z]=a
        for child in arcs(g,z):
            yield ('inspect_edge',z,child);steps+=1
            if child!=pa and (a,labs[child]) in g[z][child]:
                stack.append((child,z,a,g[child][z]));yield ('push',z,child);steps+=1
    return plan

def complete(gen):
    n=0
    while True:
        try:next(gen);n+=1
        except StopIteration as e:return n,e.value

def race(a,b):
    gens=[a,b];i=0;n=0
    while True:
        try:next(gens[i]);n+=1;i^=1
        except StopIteration as e:return i,n,e.value

def actual_run(p,d,ordinary,seed,n):
    rng=random.Random(seed);g=[{} for _ in range(n)];labs=[rng.randrange(p) for _ in range(n)];hist=[];E=[]
    for t in range(n-1):
        comps=components(g)
        assert len(comps)==n-t
        edges=[(u,v) for i,A in enumerate(comps) for B in comps[i+1:] for u in A for v in B]
        # Adaptive: prefer a currently equal-color pair in ordinary coloring.
        same=[(u,v) for u,v in edges if labs[u]==labs[v]]
        u,v=rng.choice(same if ordinary and same else edges)
        R=relation(p,d,rng,ordinary,forced=(labs[u],labs[v]) if t%2==0 else None);sparse(R,p,d)
        weights=[1+len(a) for a in g]; ds,dp=depth(g,u);dt,tp=depth(g,v); assert v not in ds
        hist.append((u,v,ds,dt,weights,min(volume(g,u,p,d,weights),volume(g,v,p,d,weights))))
        old=labs[:]
        if (labs[u],labs[v]) in R:
            rR={(b,a) for a,b in R};seeds=(rng.randrange(2**30),rng.randrange(2**30))
            A=lambda:repair_steps(g,labs,p,u,v,R,seeds[0]);B=lambda:repair_steps(g,labs,p,v,u,rR,seeds[1])
            sa,pa=complete(A());sb,pb=complete(B()); idx,steps,plan=race(A(),B())
            ck('actual_race_losing_prefix_bound',steps<=2*min(sa,sb)+1 and steps>=min(sa,sb))
            ck('actual_race_winner_literal_plan',plan==(pa if idx==0 else pb))
            ck('actual_race_no_tentative_writes',labs==old)
            for x,a in plan.items():labs[x]=a
            ck('actual_race_change_certificate',{x for x in range(n) if old[x]!=labs[x]}==set(plan))
            ck('actual_race_previous_edges',legal(g,labs));C['actual_race_committed_vertices']+=len(plan);C['actual_race_instructions']+=steps;C['actual_race_conflicts']+=1
        else: ck('actual_no_conflict_no_changes',labs==old)
        assert (labs[u],labs[v]) not in R
        put(g,u,v,R);E.append((u,v));ck('actual_completed_update',legal(g,labs));C['physical_edge_insertions']+=1
    finalw=[1+len(a) for a in g];rho=Q(d,p-d); dsf,par=depth(g,0);total=Q(0); actual=Q(0)
    # Every old selected child side is contained in the final subtree.
    for u,v,du,dv,weights,bound in hist:
        if par[v]==u:b=v;old=dv
        else: assert par[u]==v;b=u;old=du
        finaldist,_=depth(g,b)
        for z,ell in old.items():
            x=z
            while x!=-1 and x!=b:x=par[x]
            ck('actual_final_tree_descendant',x==b)
            ck('actual_final_distance_preserved',finaldist[z]==ell)
            ck('actual_degree_monotonicity',weights[z]<=finalw[z])
        charge=sum(finalw[z]*rho**ell for z,ell in old.items());ck('actual_side_minimum_charge',bound<=charge);actual+=bound;total+=charge
    ceiling=Q(sum(finalw),1-rho);ck('actual_geometric_total_bound',actual<=total<=ceiling);ck('actual_total_weight_bound',sum(finalw)<=4*(n-1));C['completed_adaptive_tapes']+=1

for p,d,ordinary in [(3,1,True),(4,1,True),(3,1,False),(5,2,False),(6,2,False),(7,3,False)]:
    for seed in range(60):actual_run(p,d,ordinary,seed+100000*p+1000*ordinary,8+seed%9)

# Actual balanced merge lower: all endpoint choices under both group phases,
# and each possible new phase pair. The old subtree group is connected and
# must entirely flip when its phase changes.
for h in range(2,6):
    n=2**h
    for seed in range(20):
        rng=random.Random(seed+100*h);g=[{} for _ in range(n)]
        for i in range(h):
            s=2**i
            for left in range(0,n,2*s):
                A=list(range(left,left+s));B=list(range(left+s,left+2*s));da,_=depth(g,A[0]);db,_=depth(g,B[0]);assert set(da)==set(A) and set(db)==set(B)
                if s>=2:
                    for pa,pb in product(range(2),repeat=2):
                        ca={z:(ell+pa)%2 for z,ell in da.items()};cb={z:(ell+pb)%2 for z,ell in db.items()}
                        ck('actual_balanced_group_components',sum(ca.values())==sum(cb.values())==s//2)
                        eq=0
                        for u,v in product(A,B):
                            match=ca[u]==cb[v];eq+=match
                            if match:
                                for fa,fb in product(range(2),repeat=2):
                                    if (ca[u]^fa)!=(cb[v]^fb):
                                        written=sum((ca[z]^fa)!=ca[z] for z in A)+sum((cb[z]^fb)!=cb[z] for z in B)
                                        ck('actual_balanced_merge_group_flip_lower',written>=s)
                        ck('exact_equal_endpoint_fraction',eq*2==s*s)
                u=rng.choice(A);v=rng.choice(B);put(g,u,v,{(0,0),(1,1)});C['actual_balanced_merge_links']+=1
# Exact sparse threshold and modular-shift collision frequencies.
for d in range(1,10):
    for p in range(d+1,4*d+2):
        if p<=2*d:
            sizes=(d,p-d);ck('two_group_threshold',all(0<s<=d for s in sizes))
        else:ck('geometric_threshold',Q(d,p-d)<1)
        for a,b in product(range(p),repeat=2):
            ct=sum((b-a-shift)%p<d for shift in range(p));ck('literal_modular_relation_collision',ct==d)
print(json.dumps(dict(sorted(C.items())),sort_keys=True,indent=2))
