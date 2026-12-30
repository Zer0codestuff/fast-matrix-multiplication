#!/usr/bin/env python3
"""Exact finite controls for closed rank / measurable transductive compiler."""
import itertools as it
import json
import random
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from math import comb

checks=Counter()
records={}
def chk(name,condition):
    assert condition,name
    checks[name]+=1

def words(a,n):
    return tuple(it.product(range(a),repeat=n))

def canonical(seq):
    return tuple(sorted(set(seq)))

def starts(w,p):
    return len(w)>=len(p) and w[:len(p)]==p

@lru_cache(None)
def has_tree(F,I):
    if not I:
        return bool(F)
    groups={}
    for w in F:
        groups.setdefault(w[I[0]],[]).append(w)
    return sum(has_tree(tuple(g),I[1:]) for g in groups.values())>=2

def rank(F,indices):
    if not F:return -1
    for d in range(len(indices),0,-1):
        for I in it.combinations(indices,d):
            if has_tree(F,I):return d
    return 0

def exact_leaf_tree(Qs,I):
    """Literal projected complete binary tree with exactly its leaves."""
    P={tuple(w[i] for i in I) for w in Qs}
    if len(P)!=2**len(I):
        return False
    for j in range(len(I)):
        C={}
        for p in P:
            C.setdefault(p[:j],set()).add(p[j])
        if len(C)!=2**j or any(len(c)!=2 for c in C.values()):
            return False
    return True

def finite_case(F,a,run_dp=True):
    F=canonical(F); n=len(F[0])
    P=[canonical(w[:t] for w in F) for t in range(n+1)]
    @lru_cache(None)
    def proposals(state):
        k,p=state;t=len(p)
        out=[]
        for s in range(t+k,n+1):
            C=tuple(w for w in P[s] if starts(w,p))
            if len(C)<2**k:continue
            collections=tuple(it.combinations(C,2**k))
            for I in it.combinations(range(t,s),k):
                for B in collections:
                    if exact_leaf_tree(B,I):
                        out.append((I,B))
                        chk("actual_legal_projected_proposal",all(starts(q,p) and q in P[s] for q in B))
                        if I[-1]<s-1:
                            chk("actual_trailing_label_witness",len(B[0])-1>I[-1])
                        if I[0]>t or any(j>i+1 for i,j in zip(I,I[1:])):
                            chk("actual_skipped_position_witness",True)
            # Every tested projected tree really has a full proposal at this endpoint.
            for I in it.combinations(range(t,s),k):
                chk("complete_projection_proposal_existence",
                    has_tree(C,I)==any(J==I and len(B[0])==s for J,B in out))
        return tuple(out)
    @lru_cache(None)
    def brank(state):
        k,p=state
        moves=proposals(state)
        if not moves:return 0
        return 1+max(min(brank((k+1,q)) for q in B) for I,B in moves)
    def select(state,B):
        k,p=state
        return min(B,key=lambda q:(brank((k+1,q)),q))
    root=(1,())
    rootrank=brank(root)
    reach={root}
    todo=[root]
    while todo:
        s=todo.pop();k,p=s
        for I,B in proposals(s):
            q=select(s,B)
            chk("actual_B_selected_winning_rank_descent",brank((k+1,q))<brank(s))
            for w in B:
                child=(k+1,w)
                if child not in reach:
                    reach.add(child);todo.append(child)

    # Complete finite A frontier: choosing maximal-minimum A moves, assigning
    # ALL B children, survives exactly the independently evaluated rank.
    frontier=[root];depth=0
    while all(proposals(s) for s in frontier):
        nxt=[]
        for s in frontier:
            k,p=s
            I,B=max(proposals(s),key=lambda IB:min(brank((k+1,q)) for q in IB[1]))
            chk("frontier_actual_A_proposal_legal",(I,B) in proposals(s))
            nxt.extend((k+1,q) for q in B)
        chk("complete_frontier_rank_step",
            min(map(brank,nxt))==min(map(brank,frontier))-1)
        frontier=nxt;depth+=1
    chk("complete_frontier_matches_attractor_rank",depth==rootrank)
    chk("complete_frontier_has_terminal_branch",min(map(brank,frontier))==0)

    @lru_cache(None)
    def selected(state):
        return canonical(select(state,B) for I,B in proposals(state))
    @lru_cache(None)
    def family(state,N):
        k,p=state
        if N<len(p):return ()
        return tuple(w for w in P[N] if starts(w,p) and
                     not any(starts(w,q) for q in selected(state)))

    # Actual finite surrogates, prefix ledger, projected ranks.
    for state in sorted(reach):
        k,p=state; t=len(p); d=k-1
        for N in range(t,n+1):
            M=family(state,N)
            chk("actual_surrogate_ordered_rank_cap",rank(M,tuple(range(N)))<k)
            for w in M:
                chk("actual_surrogate_avoids_selected_full_cylinders",
                    w in P[N] and starts(w,p) and not any(starts(w,q) for q in selected(state)))
                for m in range(t,N+1):
                    chk("actual_prefix_conservation",w[:m] in family(state,m))
        residual=family(state,n)
        for w in residual:
            for m in range(t,n+1):
                chk("actual_residual_all_prefix_inclusion",w[:m] in family(state,m))

        @lru_cache(None)
        def W(past):
            t0=len(past) # number seen; mathematical current index t=t0+1
            r=Q(int(past in family(state,t0)),(t0+1)**(d+1))
            for j in range(1,min(d,n-t0)+1):
                for I in it.combinations(range(t0,n),j):
                    C=tuple(w for w in family(state,I[-1]+1) if starts(w,past))
                    if has_tree(C,I):
                        r+=Q(1,(I[-1]+1)**(d+1))
            return r
        for t0 in range(t,n):
            # Include infeasible children too.
            for past in P[t0]:
                if not starts(past,p):continue
                parent=W(past)
                child=[W(past+(y,)) for y in range(a)]
                # Test labels outside this tape's alphabet as well.
                child.append(W(past+(a,)))
                for c in child:
                    chk("exact_weight_child_monotone",c<=parent)
                for c,e in it.combinations(child,2):
                    chk("exact_parent_two_child_weight_ledger",c+e<=parent)
        for b in residual:
            m=0;initial=W(p);past=p
            for y in b[t:]:
                wt=[W(past+(z,)) for z in range(a)]
                yhat=max(range(a),key=lambda z:(wt[z],-z))
                chk("actual_realizable_child_positive",wt[y]>0)
                if yhat!=y:
                    m+=1
                    chk("actual_realizable_mistake_decay",3*wt[y]<=2*W(past))
                else:chk("actual_realizable_correct_decay",wt[y]<=W(past))
                past=past+(y,)
            chk("actual_weight_product",initial>=Q(3,2)**m*W(b))
            chk("actual_empty_term_lower",W(b)>=Q(1,(n+1)**(d+1)))
            if d==0:chk("actual_rank_zero_expert_perfect",m==0)

    # Every full candidate lands in a residual following actual B actions.
    for b in F:
        state=root;visited=set()
        while True:
            chk("actual_cover_prefix_feasible",starts(b,state[1]))
            if b in family(state,n):break
            opts=[(I,B) for I,B in proposals(state) if starts(b,select(state,B))]
            chk("actual_cover_advancing_proposal_exists",bool(opts))
            I,B=opts[0];prev=state
            state=(state[0]+1,select(state,B))
            chk("actual_cover_strict_rank_descent",brank(state)<brank(prev))
            assert state not in visited
            visited.add(state)
        for N in range(len(state[1]),n+1):
            chk("actual_cover_captured_all_horizons",b[:N] in family(state,N))

    if run_dp:
        # Exact finite minimax backward recursion against best literal word.
        # The water level is unique since the alphabet here is finite.
        policy={}
        @lru_cache(None)
        def value(u):
            if len(u)==n:
                return -Q(min(sum(x!=y for x,y in zip(w,u)) for w in F))
            g=[1+value(u+(y,)) for y in range(a)]
            order=sorted(range(a),key=lambda y:(-g[y],y))
            for k in range(1,a+1):
                active=order[:k]
                w=(sum((g[y] for y in active),Q(0))-1)/k
                p=tuple(max(Q(0),v-w) for v in g)
                if sum(p)==1:break
            else:raise AssertionError("water level")
            chk("exact_DP_feasible_simplex",sum(p)==1 and min(p)>=0)
            chk("exact_DP_primal_worst_response",max(v-p[y] for y,v in enumerate(g))==w)
            pos=[y for y in range(a) if p[y]>0]
            chk("exact_DP_uniform_active_dual",
                (sum((g[y] for y in pos),Q(0))-1)/len(pos)==w)
            policy[u]=p
            return w
        v=value(())
        actual_max=None
        for y in words(a,n):
            loss=[Q(0)]
            for j,label in enumerate(y):
                loss.append(loss[-1]+1-policy[y[:j]][label])
            regret=loss[-1]+value(y)
            chk("actual_full_tape_DP_regret",regret<=v)
            actual_max=regret if actual_max is None else max(actual_max,regret)
            for b in F:
                comp=0
                for l in range(n+1):
                    if l:comp+=b[l-1]!=y[l-1]
                    ext=y[:l]+b[l:]
                    tail=sum((1-policy[ext[:j]][ext[j]] for j in range(l,n)),Q(0))
                    extreg=loss[l]-comp+tail
                    chk("actual_prefix_completion_nonnegative_suffix",extreg>=loss[l]-comp)
                    chk("actual_prefix_completion_against_same_comparator",extreg<=v)
        chk("exact_DP_value_attained_on_actual_tape",actual_max==v)
    # Clear per-case memoized objects, including large shared shatter cache.
    has_tree.cache_clear()
    return rootrank,len(reach)

def exhaustive(a,n):
    bank=words(a,n)
    out=Counter()
    for mask in range(1,1<<len(bank)):
        F=tuple(w for j,w in enumerate(bank) if mask>>j&1)
        rr,s=finite_case(F,a)
        out[rr]+=1
    records[f"exhaustive_{a}_{n}"]=dict(sorted(out.items()))

exhaustive(2,2)
exhaustive(2,3)
exhaustive(3,2)
rng=random.Random(323331)
for a,n,count,maxsize in [(2,4,150,16),(2,5,45,12),(3,3,150,14),(3,4,25,11)]:
    bank=words(a,n)
    out=Counter()
    for j in range(count):
        size=rng.randint(1,min(maxsize,len(bank)))
        F=tuple(rng.sample(bank,size))
        rr,s=finite_case(F,a)
        out[rr]+=1
    records[f"sampled_{a}_{n}"]=dict(sorted(out.items()))

# Full-prefix embedded shattering versus ordinary projected shattering.
@lru_cache(None)
def embedded(F,I,start):
    if not I:return bool(F)
    t=I[0];groups={}
    for w in F:
        groups.setdefault(w[start:t],{}).setdefault(w[t],[]).append(w)
    return any(sum(embedded(tuple(g),I[1:],t+1) for g in G.values())>=2
               for G in groups.values())
for n in range(1,8):
    F=tuple((j+2,)+p for j,p in enumerate(words(2,n)))
    chk("literal_header_payload_projected_rank",rank(F,tuple(range(n+1)))==n)
    for I in it.combinations(range(n+1),2):
        chk("literal_header_blocks_every_two_split_embedded_tree",not embedded(F,I,0))
    chk("literal_header_still_one_embedded_split",embedded(F,(0,),0))
    has_tree.cache_clear();embedded.cache_clear()

# Actual finite outer tree and label tapes: every block in breadth-first order,
# labels outside a path default to zero, chosen h_u is a canonical full leaf.
for D in (2,3,4):
    levels=[[()]]
    for j in range(D):
        levels.append([u+(z,) for u in levels[-1] for z in words(2,j+1)])
    outer=[u for level in levels[:-1] for u in level]
    leaves=levels[-1]
    blocks={};N=0
    for u in outer:
        d=len(u)+1;blocks[u]=tuple(range(N,N+d));N+=d
    def filled(b):
        label=[]
        for u in outer:
            label+=list(b[len(u)] if b[:len(u)]==u else (0,)*(len(u)+1))
        return tuple(label)
    tape={b:filled(b) for b in leaves}
    chk("literal_outer_path_injection",len(set(tape.values()))==len(leaves))
    # For D=4 the 1024 leaves are still small, but avoid full pairwise matrices.
    for i,u in enumerate(outer):
        ds=[b for b in leaves if b[:len(u)]==u]
        h=tape[ds[0]];I=blocks[u]
        proj={tuple(tape[b][j] for j in I) for b in ds}
        chk("literal_outer_projected_full_binary_block",proj==set(words(2,len(u)+1)))
        for b in ds:
            for v in outer[:i]:
                J=blocks[v]
                chk("literal_outer_indifference_on_earlier_block",
                    tuple(h[j] for j in J)==tuple(tape[b][j] for j in J))
            for k in range(len(u)):
                v=u[:k]
                chk("literal_outer_ancestor_path_consistency",
                    tuple(tape[b][j] for j in blocks[v])==u[k])
        # Every outer prefix cylinder retains arbitrarily deeper projected
        # witnesses up to the literal finite truncation depth.
        for j in range(len(u),D):
            v=next(v for v in levels[j] if v[:len(u)]==u)
            G=[b for b in ds if b[:len(v)]==v]
            I=blocks[v]
            chk("literal_local_outer_cylinder_deep_projected_tree",
                {tuple(tape[b][i] for i in I) for b in G}==set(words(2,j+1)))
    records[f"outer_depth_{D}"]={"leaves":len(leaves),"positions":N,"nodes":len(outer)}

# Moment and dyadic lower/upper arithmetic (no sampling).
for n in range(1,61):
    E2=sum((Q(comb(n,k),2**n)*(2*k-n)**2 for k in range(n+1)),Q(0))
    E4=sum((Q(comb(n,k),2**n)*(2*k-n)**4 for k in range(n+1)),Q(0))
    Eabs=sum((Q(comb(n,k),2**n)*abs(2*k-n) for k in range(n+1)),Q(0))
    chk("exact_fair_sign_second_moment",E2==n)
    chk("exact_fair_sign_fourth_moment",E4==3*n*n-2*n)
    chk("exact_fair_sign_root_advantage",3*Eabs*Eabs>=n)
for j in range(1,40):
    total=2**j-1;new=2**j
    chk("actual_exponential_block_fraction",Q(new,total+new)>=Q(1,2))
    bigger=2*total+1
    chk("actual_dominant_block_two_thirds",Q(bigger,total+bigger)>=Q(2,3))

print(json.dumps({"checks":dict(sorted(checks.items())),"records":records,
                  "total_exact_checks":sum(checks.values())},sort_keys=True,indent=2))
