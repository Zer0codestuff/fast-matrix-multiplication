#!/usr/bin/env python3
"""Exact finite structural controls; no hardware/comparator implementation."""
import collections
import functools
import hashlib
import itertools as it
import json
import random

R = random.Random(20261230)
C = collections.Counter()
DIG = hashlib.sha256()

def chk(test,name,amount=1):
    if not test:
        raise AssertionError(name)
    C[name] += amount

def E(u,v):
    assert u != v
    return (min(u,v),max(u,v))

def adj(n, edges):
    A=[set() for _ in range(n)]
    for u,v in edges:
        A[u].add(v); A[v].add(u)
    return A

def gmask(A):
    return sum(bool(a) for a in A)

def remove(edges,high):
    return frozenset((u,v) for u,v in edges if u not in high and v not in high)

def star_engine(n,edges):
    A=adj(n,edges)
    @functools.lru_cache(None)
    def stars(d):
        if not d: return (0,)
        ans=set()
        for v in range(n):
            for others in it.combinations(sorted(A[v]),d):
                ans.add((1<<v)|sum(1<<w for w in others))
        return tuple(sorted(ans))
    @functools.lru_cache(None)
    def literal(ds, used=0):
        if not ds: return True
        d=ds[0]
        return any(not (s&used) and literal(ds[1:],used|s) for s in stars(d))
    masks=[sum(1<<w for w in aa) for aa in A]
    @functools.lru_cache(None)
    def hall(ds,used=0):
        if not ds:return True
        if n-used.bit_count()<sum(d+1 for d in ds):return False
        candidates=[tuple(v for v in range(n) if not used>>v&1
                          and (masks[v]&~used).bit_count()>=d) for d in ds]
        if any(len(candidates[j])<j+1 for j in range(len(ds))):return False
        # Enumerate literal distinct centers, using Hall inequalities on
        # the fixed number of leaf groups. No matching routine is called.
        # Partial Hall is a necessary guard because adding centers can
        # only remove available leaf labels.
        def fill(sel,center_mask):
            j=len(sel)
            if j:
                for subset in range(1,1<<j):
                    union=0; demand=0
                    for t,v in enumerate(sel):
                        if subset>>t&1:
                            union |= masks[v]; demand+=ds[t]
                    if (union & ~used & ~center_mask).bit_count()<demand:
                        return False
            if j==len(ds):return True
            for v in candidates[j]:
                if center_mask>>v&1:continue
                if j and ds[j]==ds[j-1] and v<=sel[-1]:continue
                if fill(sel+(v,),center_mask|(1<<v)):return True
            return False
        return fill((),0)
    @functools.lru_cache(None)
    def pack(ds,used=0):
        if n<=8:
            ans=literal(ds,used)
            # Compare two independent exact occurrence formulations.
            chk(ans==hall(ds,used),"literal_masks_vs_center_hall_occurrence")
            return ans
        return hall(ds,used)
    return A, pack

def forest_size(F):
    ds,iso=F
    return sum(d+1 for d in ds)+iso

def forbidden(n,edges,family,support=False):
    A,pack=star_engine(n,edges)
    nv=gmask(A) if support else n
    return any(nv>=forest_size(f) and pack(f[0]) for f in family)

def trace(n,tape,family,support=False):
    states=[frozenset()]
    bits=[]
    for e in tape:
        trial=states[-1]|{e}
        b=not forbidden(n,trial,family,support)
        bits.append(b)
        states.append(trial if b else states[-1])
    return bits,states

def validate(n,tape,family,bits,support=False):
    current=frozenset()
    for e,b in zip(tape,bits):
        correct=not forbidden(n,current|{e},family,support)
        if b!=correct: return False
        if b: current=current|{e}
    return True

def signature(n,edges,family,D):
    A,pack=star_engine(n,edges)
    high=frozenset(i for i,a in enumerate(A) if len(a)>=D)
    chk(all(len(high)<len(ds) for ds,_ in family),'high_center_count')
    residual=remove(edges,high)
    _,rpack=star_engine(n,residual)
    prefixes=[]
    for ds,_ in family:
        rd=ds[len(high):]
        chk(not rpack(rd),'residual_full_forbidden_absent')
        p=0
        while p<len(rd) and rpack(rd[:p+1]):
            p+=1
        chk(p<len(rd),'missing_prefix_exists')
        prefixes.append(p)
    return high,tuple(prefixes)

def check_high_equivalence(n,edges,family,D,all_subsets=False):
    A,pack=star_engine(n,edges)
    high=tuple(i for i,a in enumerate(A) if len(a)>=D)
    if all_subsets:
        subsets=[frozenset(s) for k in range(len(high)+1) for s in it.combinations(high,k)]
    else:
        subsets=[frozenset(),frozenset(high)]
        if high: subsets.append(frozenset(high[:len(high)//2]))
    for hh in subsets:
        _,rpack=star_engine(n,remove(edges,hh))
        for ds,iso in family:
            if n<forest_size((ds,iso)): continue
            chk(pack(ds)==(len(hh)>=len(ds) or rpack(ds[len(hh):])),
                'pointwise_high_center_equivalence')

def reconstruct(n,tape,family,bits,states,support=False):
    m=len(tape); D=max(forest_size(f) for f in family)
    if not support and n<D:
        # Fixed-size host has constant size; correctness of the direct
        # validator, not a phase assertion, is the appropriate control.
        chk(validate(n,tape,family,bits,support),'small_fixed_host_direct')
        return
    start=0
    if support:
        while start<=m and gmask(adj(n,states[start]))<D:
            start+=1
        if start>m:
            chk(sum(bits)<=((D-1)*(D-2))//2,'support_never_crosses_bound')
            chk(validate(n,tape,family,bits,support),'support_never_crosses_validation')
            return
        chk(sum(bits[:start-1])<=((D-1)*(D-2))//2,'support_prefix_bound')
        chk(bits[start-1] and gmask(adj(n,states[start-1]))<D,'support_crossing_literal')
    caps=[signature(n,states[t],family,D) for t in range(start,m+1)]
    transitions=[start+i for i in range(len(caps)-1) if caps[i]!=caps[i+1]]
    chk(len(transitions)<=(1+sum(len(ds) for ds,_ in family))**2,'transition_count')
    chk(all(bits[t] for t in transitions),'transitions_accepted')
    # Extract the bounded certificates from the independently generated literal tape.
    certificates=[]
    a=start
    for b in transitions+[m]:
        high,p=caps[a-start]
        chk(all(caps[t-start]==(high,p) for t in range(a,b+1)), 'phase_stasis')
        d=min(ds[len(high)+p_i] for (ds,_),p_i in zip(family,p))
        residual=remove(states[b],high)
        A=adj(n,residual)
        X=frozenset(v for v in range(n) if v not in high and len(A[v])>=d)
        chk(len(X)<=D*D,'exceptional_center_bound')
        positive=frozenset(t for t in range(a,b) if bits[t] and
                           not set(tape[t])&high and set(tape[t])&X)
        chk(len(positive)<=D*D*(D-1),'positive_list_bound')
        certificates.append((a,b,high,d,X,positive))
        if high: C['high_nonempty_phases']+=1
        if X: C['exceptional_nonempty_phases']+=1
        if 0<d-1: C['positive_cap_phases']+=1
        else: C['zero_cap_phases']+=1
        if positive: C['positive_list_nonempty_phases']+=1
        a=b+1
    # Rebuild from certificate only, simulating cap counters, not a comparator.
    replay=list(bits[:start]); current=states[start]
    for a,b,high,d,X,positive in certificates:
        chk(len(replay)==a,'literal_phase_start')
        outside=set(range(n))-high-X
        initial=adj(n,remove(current,high))
        cap=d-1
        used={v:len(initial[v]) for v in outside}
        chk(all(x<=cap for x in used.values()),'ordinary_initial_degree_cap')
        for t in range(a,b):
            u,v=tape[t]; ends={u,v}
            if ends&high:
                accept=True
                C['unconditional_high_edges']+=1
            elif ends&X:
                accept=t in positive
                if accept:
                    for w in ends&outside:
                        chk(used[w]<cap,'prescribed_auxiliary_slot_available')
                        used[w]+=1
            else:
                accept=used[u]<cap and used[v]<cap
                if accept: used[u]+=1;used[v]+=1
                C['ordinary_degree_decisions']+=1
                if accept: C['ordinary_degree_acceptances']+=1
            replay.append(accept)
            if accept: current=current|{(u,v)}
            chk(accept==bits[t],'actual_phase_edge_bit')
            chk(current==states[t+1],'actual_phase_prefix_graph')
            rr=adj(n,remove(current,high))
            chk(all(used[w]==len(rr[w]) for w in outside),'actual_ordinary_residual_degree',len(outside))
        if b<m:
            replay.append(True); current=current|{tape[b]}
            chk(current==states[b+1],'actual_transition_prefix_graph')
    chk(replay==bits,'literal_whole_tape_reconstruction',len(tape))
    chk(validate(n,tape,family,replay,support),'unique_validator_accepts_actual')
    if m:
        flip=list(replay); q=R.randrange(m);flip[q]=not flip[q]
        chk(not validate(n,tape,family,flip,support),'validator_rejects_corruption')
    DIG.update(bytes(bits))

def F(*ds,iso=0):
    return (tuple(sorted(ds,reverse=True)),iso)

FAMILIES=[
    (F(1),), (F(1,1),), (F(1,1,1),), (F(2),), (F(2,1),),
    (F(2,2),), (F(3,1),), (F(3,2),), (F(3,3,1),), (F(2,2,2),),
    (F(3,2),F(2,2,1)), (F(3,1),F(2,2)), (F(2,2),F(1,1,1)),
    (F(4,1),F(3,3),F(3,1,1)), (F(3,3,3),F(2,2,2,2)),
]

def small_tapes():
    # Every order on every edge subset of K4.
    edges=list(it.combinations(range(4),2))
    for k in range(len(edges)+1):
        for tape in it.permutations(edges,k):
            for family in FAMILIES[:6]:
                bits,states=trace(4,tape,family)
                reconstruct(4,tape,family,bits,states)
                C['exhaustive_ordered_tapes']+=1
    # All K5 edge subsets, in forward and reverse order; actual high-vertex
    # equivalence checked on all possible subsets of high labels.
    edges=list(it.combinations(range(5),2))
    for mask in range(1<<len(edges)):
        tape=[e for i,e in enumerate(edges) if mask>>i&1]
        for family in (FAMILIES[0],FAMILIES[1],FAMILIES[3],FAMILIES[4],FAMILIES[5]):
            D=max(forest_size(f) for f in family)
            check_high_equivalence(5,tape,family,D,True)
            for tt in (tape,tape[::-1]):
                bits,states=trace(5,tt,family)
                reconstruct(5,tt,family,bits,states)
                C['exhaustive_subset_tapes']+=1
    # Dense, sparse, star-first, repeated hub-first, and partial orders.
    for n in (6,8,11,15,20):
        all_edges=list(it.combinations(range(n),2))
        for family in FAMILIES:
            D=max(forest_size(f) for f in family)
            for mode in range(5):
                tape=list(all_edges)
                if mode==0: R.shuffle(tape)
                elif mode==1:
                    R.shuffle(tape); tape=tape[:max(n,2*n)]
                elif mode==2: tape.sort(key=lambda e:(e[0] not in (0,1,2),e))
                elif mode==3: tape.sort(key=lambda e:(e[1],e[0]))
                else: tape=[e for e in tape if e[0] in (0,1,2,3)];R.shuffle(tape)
                bits,states=trace(n,tape,family)
                reconstruct(n,tape,family,bits,states)
                for t in range(0,len(states),max(1,n//2)):
                    check_high_equivalence(n,states[t],family,D)
                C['larger_actual_tapes']+=1
    # Isolates, both conventions, crossing/no-crossing.
    isolate_families=[(F(2,1,iso=2),),(F(1,1,iso=3),F(3,iso=1)),
                      (F(2,2,iso=1),F(3,1,iso=2)),(F(1,iso=4),)]
    for n in (5,8,10,14):
        edges=list(it.combinations(range(n),2))
        for fam in isolate_families:
            for mode in range(4):
                tt=list(edges);R.shuffle(tt)
                if mode==1:tt=tt[:3]
                if mode==2:tt=tt[:n+1]
                if mode==3:tt=sorted(tt)
                for support in (False,True):
                    bits,states=trace(n,tt,fam,support)
                    reconstruct(n,tt,fam,bits,states,support)
                    C['isolated_vertex_tapes']+=1
    # Uniqueness of validator, exhaust all proposed bit strings on K4.
    tape=list(it.combinations(range(4),2))
    for family in (FAMILIES[0],FAMILIES[1],FAMILIES[3],FAMILIES[4],
                   (F(2,iso=1),)):
        for support in (False,True):
            b,_=trace(4,tape,family,support)
            valid=[x for x in it.product((False,True),repeat=len(tape))
                   if validate(4,tape,family,x,support)]
            chk(valid==[tuple(b)],'all_candidate_strings_unique_validator',1<<len(tape))

def mis(n,edges,order):
    A=adj(n,edges); chosen=set()
    for v in order:
        if not A[v]&chosen: chosen.add(v)
    return chosen

def subdivision_controls():
    oldN=5; old=list(it.combinations(range(oldN),2))
    for mask in range(1<<len(old)):
        es=[e for i,e in enumerate(old) if mask>>i&1]
        for order in (list(range(oldN)),list(reversed(range(oldN)))):
            before={v:i for i,v in enumerate(order)}
            expected=mis(oldN,es,order)
            for ell in (5,9):
                NN=oldN; EE=[]; incoming=collections.defaultdict(list)
                for x,y in es:
                    i,j=sorted((x,y),key=before.__getitem__)
                    intern=list(range(NN,NN+ell-1));NN+=ell-1
                    incoming[j].extend(intern)
                    path=[i]+intern+[j]
                    EE.extend(E(u,v) for u,v in zip(path,path[1:]))
                    chk(len(path)==ell+1,'odd_subdivision_physical_path')
                oo=[]
                for v in order:oo.extend(incoming[v]);oo.append(v)
                got=mis(NN,EE,oo)
                chk(got&set(range(oldN))==expected,'subdivided_original_acceptance',oldN)
                C['ordered_subdivision_instances']+=1

# Small literal non-induced copy checker: only finite structural proof controls.
def contains(n,edges,h,hedges):
    if n<h: return False
    A=adj(n,edges); B=adj(h,hedges)
    order=sorted(range(h),key=lambda v:(-len(B[v]),v))
    images={}
    def rec(k,used):
        if k==h: return True
        v=order[k]
        domain=set(range(n))-used
        for w in B[v]:
            if w in images: domain &= A[images[w]]
        for x in sorted(domain):
            if len(A[x])<len(B[v]):continue
            images[v]=x
            if rec(k+1,used|{x}):return True
            del images[v]
        return False
    return rec(0,set())

def cycle(h):
    return frozenset(E(i,(i+1)%h) for i in range(h))

def basic(n,ge,h,he,s,a,b):
    # Construction A.
    out={(0,i+1) for i in range(n)};NN=n+1
    for i,j in ge:
        mp={s:0,a:i+1,b:j+1}
        for v in range(h):
            if v not in mp:mp[v]=NN;NN+=1
        out.update(E(mp[u],mp[v]) for u,v in he)
    return NN,frozenset(out)

def attach_B(n,ge,m,me,s,a,b,H,HE,rest,z):
    NN,EE=basic(n,ge,m,me,s,a,b)
    out=set(EE)
    for i in range(n):
        mp={z:i+1}
        for v in rest:
            if v!=z:mp[v]=NN;NN+=1
        out.update(E(mp[u],mp[v]) for u,v in HE if u in mp and v in mp)
    return NN,frozenset(out)

def test_signal(n,ge,NN,EE,h,he):
    special={(0,i+1) for i in range(n)}
    for mask in range(1<<n):
        I={i for i in range(n) if mask>>i&1}
        gg=(EE-special)|{(0,i+1) for i in I}
        exp=any(u in I and v in I for u,v in ge)
        chk(contains(NN,gg,h,he)==exp,'credited_pointwise_A_B_literal_copy')
    C['physical_prior_construction_samples']+=1

def prior_controls():
    tri=cycle(3); q=cycle(4); k4=frozenset(it.combinations(range(4),2))
    diamond=k4-{(2,3)}
    bow=frozenset(set(tri)|{(2,3),(3,4),(2,4)})
    # A when z differs from both ports: C4 with triangle hung at vertex 3,
    # use s=1, a=0, b=2 (z=3).
    c4tail=q|{(3,4),(4,5),(3,5)}
    for n in (2,3,4,5):
        forestbank=[[(i,i+1) for i in range(n-1)],
                    [(0,i) for i in range(1,n)],
                    [(i,i+1) for i in range(0,n-1,2)]]
        for ge in forestbank:
            for h,he,s,a,b in [(3,tri,0,1,2),(4,q,0,1,3),(5,cycle(5),0,1,4),
                               (4,k4,0,1,2),(4,diamond,2,0,1),
                               (6,c4tail,1,0,2)]:
                NN,EE=basic(n,ge,h,he,s,a,b)
                test_signal(n,ge,NN,EE,h,he)
            # Butterfly: z=2=b, hang triangle on each w_i.
            NN,EE=attach_B(n,ge,3,tri,0,1,2,5,bow,{2,3,4},2)
            test_signal(n,ge,NN,EE,5,bow)
    # Leaf extension on a triangle, with the rooted tail of length 2.
    n=4; es=list(it.combinations(range(n),2)); H=tri|{(0,3),(3,4)}
    for mask in range(1<<len(es)):
        old={e for i,e in enumerate(es) if mask>>i&1}
        ext=set(old)
        for v in range(n):ext|={E(v,n+2*v),E(n+2*v,n+2*v+1)}
        chk(contains(3*n,ext,5,H)==contains(n,old,3,tri),'core_rooted_tree_pointwise')
    # Maximal nonstar rather than largest-sized component; pad with a larger star.
    path={(0,1),(1,2),(2,3)}
    star={(0,i) for i in range(1,5)}
    h=9; H=path|{(u+4,v+4) for u,v in star}
    for mask in range(1<<len(es)):
        old={e for i,e in enumerate(es) if mask>>i&1}
        ext=old|{(u+n,v+n) for u,v in star}
        chk(contains(n+5,ext,h,H)==contains(n,old,4,path),'maximal_component_not_largest_pointwise')
    # Repeated maximal components.
    H=tri|{(u+3,v+3) for u,v in tri}
    for mask in range(1<<len(es)):
        old={e for i,e in enumerate(es) if mask>>i&1}
        ext=old|{(u+n,v+n) for u,v in tri}
        chk(contains(n+3,ext,6,H)==contains(n,old,3,tri),'repeated_component_pointwise')

def star_padding_controls():
    families=[(F(2,1),F(3)),(F(3,2),F(3,3),F(4,1)),
              (F(2,2,1),F(2,2,2),F(3,1)),(F(4,2),F(3,3,1),F(3,3,2))]
    for family in families:
        chosen=min(family,key=lambda z:(z[0][0],z[0].count(z[0][0])))
        d=chosen[0][0]
        n=5; old=list(it.combinations(range(n),2))
        pad=set();N=n
        for j in chosen[0][1:]:
            pad.update((N,N+w) for w in range(1,j+1));N+=j+1
        for mask in range(1<<len(old)):
            base={e for i,e in enumerate(old) if mask>>i&1}
            expected=max(map(len,adj(n,base)))>=d
            actual=forbidden(N,base|pad,family)
            chk(actual==expected,'finite_star_family_padding_pointwise')

def main():
    small_tapes();subdivision_controls();prior_controls();star_padding_controls()
    print(json.dumps({"checks":dict(sorted(C.items())),"total":sum(C.values()),
                      "ordered_tape_sha256":DIG.hexdigest(),
                      "status":"exact finite controls; proof is general"},
                     sort_keys=True,indent=2))
if __name__=='__main__':main()
