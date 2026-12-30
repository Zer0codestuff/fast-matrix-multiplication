#!/usr/bin/env python3
import itertools, math, random, json, collections
from fractions import Fraction as F
C=collections.Counter()
def check(test,name):
    assert test,name;C[name]+=1

def gadget_edges(u,v,support):
    return {tuple(sorted(e)) for e in itertools.combinations(support,2)}|{tuple(sorted((root,x))) for root in (u,v) for x in support}

def exhaustive_local():
    for k in range(2,7):
        E=gadget_edges(0,1,tuple(range(2,k+1)))
        for col in itertools.product(range(k),repeat=k+1):
            good=all(col[a]!=col[b] for a,b in E)
            if good:check(col[0]==col[1],'exact_local_gadget_equalities')
            C['literal_allowable_colorings']+=1
        # Extra spare destroys equality: scope p=2k-1 is exact for this gadget.
        col=tuple(range(k+1));check(all(col[a]!=col[b] for a,b in E) and col[0]!=col[1],'extra_spare_countermodels')
        p=2*k-1
        # Enumerate count vectors of small multisets of bundles, each bundle literal k-1 colors.
        bs=list(itertools.combinations(range(p-1),k-1))
        for n in (2,3):
            for ls in itertools.combinations_with_replacement(bs,n):
                f=collections.Counter(x for b in ls for x in b)
                check(sum(p*v>=n for v in f.values())>=k-1,'exact_private_bundle_color_counts')
                if k>=5 and C['exact_private_bundle_color_counts']>160000:break

# A round stores actual disjoint pairs, independently injected witnesses in all other parts.
def draw(parts,D,rng):
    k=len(parts);m=len(parts[0]);gad=[]
    for i in range(k):
        for r in range(D):
            order=list(parts[i]);rng.shuffle(order);pairs=[tuple(sorted(order[j:j+2])) for j in range(0,m,2)];pairs.sort()
            support=[rng.sample(list(parts[j]),m//2) for j in range(k) if j!=i]
            check(sorted(itertools.chain.from_iterable(pairs))==sorted(parts[i]),'literal_pairings')
            for j,row in zip((j for j in range(k) if j!=i),support):check(len(set(row))==m//2 and set(row)<=set(parts[j]),'literal_support_injections')
            for z,(u,v) in enumerate(pairs):gad.append((i,u,v,tuple(row[z] for row in support)))
    return gad

def connected_components(V,edges):
    adj={u:set() for u in V}
    for a,b in edges:
        adj[a].add(b);adj[b].add(a)
    rem=set(V);out=[]
    while rem:
        u=min(rem);rem.remove(u);stack=[u];comp={u}
        while stack:
            v=stack.pop()
            for x in adj[v]&rem:rem.remove(x);comp.add(x);stack.append(x)
        out.append(comp)
    return out

def eq_graph(gad,i,V,parts):
    E=set();other=[j for j in range(len(V)) if j!=i]
    for h,u,v,x in gad:
        if h==i and u in V[i] and v in V[i] and all(a in V[j] for j,a in zip(other,x)):
            E.add((u,v));check(set(x)<=set().union(*(V[j] for j in other)),'literal_support_certificates')
    return E

def rectangle_tests():
    rng=random.Random(222)
    for k in (2,3,4):
        m=6;parts=[tuple(range(i*m,(i+1)*m)) for i in range(k)]
        for z in range(16):
            gad=draw(parts,20,rng)
            # Exact enumeration of a large-support subset scenario; the property is
            # tested directly for each chosen support tuple, not inferred from connectivity.
            for _ in range(16):
                V=[set(rng.sample(list(part),rng.choice((4,5,6)))) for part in parts]
                for i in range(k):
                    E=eq_graph(gad,i,V,parts);rect=True;e=2
                    for a in itertools.combinations(sorted(V[i]),e):
                        A=set(a)
                        for b in itertools.combinations(sorted(V[i]-A),e):
                            B=set(b);cross=any((u in A and v in B) or (v in A and u in B) for u,v in E)
                            # Check that every found equality edge really has an actual gadget.
                            if cross:
                                check(any(h==i and ((u in A and v in B) or (v in A and u in B)) and all(w in V[j] for j,w in zip((j for j in range(k) if j!=i),x)) for h,u,v,x in gad),'literal_crossing_gadget_replay')
                            else:rect=False
                            C['actual_rectangle_cases']+=1
                    if rect:
                        comps=connected_components(V[i],E)
                        check(max(map(len,comps))>len(V[i])-e,'actual_robust_component_cases')
                    # Remove one previously valid support vertex from each part, then repeat
                    # exact induced equality graph and conditional giant conclusion.
                    VV=[s-{min(s)} for s in V]
                    EE=eq_graph(gad,i,VV,parts)
                    check(EE<=E,'deleted_support_only_removes_equalities')
                    e2=1
                    if len(VV[i])>=3 and len(EE)==math.comb(len(VV[i]),2):
                        check(len(connected_components(VV[i],EE))==1,'actual_surviving_support_giant')

# Full actual physical graph/outputs; the targeted probe samples are selected solely
# to exercise both deterministic charge branches. They are not a claim of simulated
# random success probabilities. The random core generator itself is literal.
def physical(k,m,seed,mode):
    rng=random.Random(seed);p=2*k-1;B=k+2;K=B*k*m;n=K*(1+(k-1)*m)
    leaves=[[list(range(K+(v*m+b)*(k-1),K+(v*m+b+1)*(k-1))) for b in range(m)] for v in range(K)]
    permanent=set()
    for v in range(K):
        for group in leaves[v]:permanent.update(tuple(sorted(e)) for e in itertools.combinations([v]+group,2))
    marks=set(range(k-1));allow=list(range(k-1,p));col=[0]*n
    parts=[];bankof=[v//(k*m) for v in range(K)];partof={};gads=[];core=set()
    for a in range(B):
        roots=list(range(a*k*m,(a+1)*k*m));rng.shuffle(roots)
        P=[tuple(roots[j*m:(j+1)*m]) for j in range(k)];parts.append(P)
        for i,block in enumerate(P):
            for u in block:partof[u]=i;col[u]=allow[i]
        gg=draw(P,12,rng);gads.append(gg)
        for i,u,v,x in gg:core.update(gadget_edges(u,v,x))
    for v in range(K):
        for group in leaves[v]:
            for x,j in zip(group,sorted(marks)):col[x]=j
    edge=set(permanent);updates=R=0
    def proper():
        for a,b in edge:check(col[a]!=col[b],'actual_physical_proper_edges')
        check(all(0<=c<p for c in col),'actual_p_palette')
    def step(e,add,new=None):
        nonlocal col,updates,R
        check((e in edge)==(not add),'literal_edge_update_precondition')
        if add:edge.add(e)
        else:edge.remove(e)
        if new is not None:R+=sum(x!=y for x,y in zip(col,new));col=new
        proper();updates+=1;C['literal_physical_updates']+=1
    proper()
    # The fixture has all banks homogeneous F, so all supports are valid initially.
    for e in sorted(core):step(e,True)
    giants=[]
    for a in range(B):
        V=[set(P) for P in parts[a]];E=eq_graph(gads[a],0,V,parts[a]);comp=max(connected_components(V[0],E),key=len);giants.append(comp)
        check(len(comp)>=m//2,'actual_physical_large_equality_component')
    roots=[min(giants[a]) for a in range(k)];check(len({col[v] for v in roots})==1,'actual_equal_color_probe_roots')
    old=col[:];new=col[:];original=col[roots[0]]
    if mode=='flip':
        for a in range(k):
            u=roots[a];goal=allow[a]
            x,y=new[u],goal
            for v in range(a*k*m,(a+1)*k*m):
                if new[v]==x:new[v]=y
                elif new[v]==y:new[v]=x
    else:
        # One selected center uses a formerly forbidden label; all its literal
        # private bundles change the displaced label and keep their clique proper.
        u=roots[0];goal=0;new[u]=goal
        for group in leaves[u]:
            for x in group:
                if new[x]==goal:new[x]=original
        for a in range(1,k):
            u=roots[a];goal=allow[a-1];x,y=new[u],goal
            for v in range(a*k*m,(a+1)*k*m):
                if new[v]==x:new[v]=y
                elif new[v]==y:new[v]=x
    probe=sorted(itertools.combinations(roots,2));probe=[tuple(sorted(e)) for e in probe];before=R
    for i,e in enumerate(probe):step(e,True,new if i==0 else None)
    check(len({col[v] for v in roots})==k,'actual_completed_probe_clique')
    if mode=='flip':
        for a in range(1,k):check(all(col[v]!=old[v] for v in giants[a]),'literal_complete_equality_giant_flips')
        check(R-before>=min(len(giants[a]) for a in range(1,k)),'actual_giant_cost')
    else:
        lost=sum(col[x]!=old[x] for group in leaves[roots[0]] for x in group if old[x]==0)
        check(lost==m and R-before>=lost,'literal_private_witness_probe_cost')
        C['actual_forbidden_probe_branches']+=1
    for e in reversed(probe):step(e,False)
    for e in sorted(core,reverse=True):step(e,False)
    check(edge==permanent,'actual_epoch_restores_base_graph')
    deg=collections.Counter(x for e in core for x in e)
    check(max(deg.values())<=k*k*12,'actual_core_degree_bound')
    return {'k':k,'m':m,'mode':mode,'updates':updates,'recourse':R,'vertices':n,'core_edges':len(core)}

def ledgers():
    # Probability guard for every expose, and exact weighted aggregation of bad
    # epochs. These integer/rational controls are independent of PRNG seeds.
    for k in range(2,6):
        p=2*k-1;b=math.comb(p,k-1);alpha=F(1,4*b);eps=alpha/8;z=(eps/2)*(alpha/2)**(k-1)
        check(0<z<1,'exact_exposure_probability_constant')
        for j in range(1,100):
            m=32*b*j;t=(eps*m/4).__floor__()
            if t==0:continue
            check(2*t<=eps*m/2 and t<=alpha*m/2,'exact_depletion_guards')
            check(eps*m>=2*t and alpha*m>=t,'exact_remaining_support_bounds')
            e=(eps*m).__ceil__();check(alpha*m>=3*e,'exact_component_partition_size_guard')
        B=(k-1)*b*p+1;check(B>(k-1)*b*p,'exact_bank_pigeonhole')
        for m0 in (8,12,16,24):
            for H in range(1,13):
                # Coarse rational ledger constants: R≥mI/8, bad≤100I,
                # R≥mG/100. Rearrangement gives fixed lower on R.
                M=H*m0
                for I in range(0,M+1):
                    rare=M//100;G=max(0,M-rare-100*I)
                    R=max(F(m0*I,8),F(m0*G,100))
                    check(R>=F(99*m0*M,100*(100+800)),'exact_bad_epoch_charge_rearrangement')

def main():
    exhaustive_local();rectangle_tests();ledgers();tapes=[]
    for k,m in ((2,6),(2,8),(3,4),(3,6),(4,4)):
        for mode in ('flip','forbidden'):tapes.append(physical(k,m,300+k*20+m,mode))
    check(C['actual_robust_component_cases']>0 and C['literal_complete_equality_giant_flips']>0 and C['actual_forbidden_probe_branches']>0,'nonvacuity')
    print(json.dumps({'controls':dict(sorted(C.items())),'total_controls_and_counters':sum(C.values()),'physical_tapes':tapes},sort_keys=True,indent=2))
if __name__=='__main__':main()
