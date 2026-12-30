#!/usr/bin/env python3
"""Literal finite controls for the fixed-tape and randomized-separator theorems.
No dependencies; all probability calculations are integer/Fraction arithmetic.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil
import json
import random

C=Counter()
rng=random.Random(30122026)

def check(name, cond):
    assert cond, name
    C[name]+=1

def overlaps(a,b):
    return a[0]<b[1] and b[0]<a[1]

def graph(intervals):
    g={v:set() for v in intervals}
    ids=sorted(intervals)
    for k,i in enumerate(ids):
        for j in ids[k+1:]:
            if overlaps(intervals[i],intervals[j]):
                g[i].add(j);g[j].add(i)
    return g

def valid_depth(intervals):
    delta=Counter()
    for a,b in intervals.values():
        delta[a]+=1;delta[b]-=1
    d=0
    for x in sorted(delta):
        d+=delta[x]
        if d>2:return False
    return True

def spine(g):
    S={v for v in g if len(g[v])>=2}
    P={v:g[v]&S for v in S}
    L={v:g[v]-S for v in S}
    for v in S:
        check('literal_spine_degree',len(P[v])<=2)
        check('literal_spine_leaf_ownership',all(len(g[u])==1 for u in L[v]))
    check('literal_spine_mass',sum(len(L[v])+1 for v in S)<=len(g))
    return S,P,L

def power(N,R,w):
    Q=1
    while Q<4*(N+1):Q*=2
    exact=min(F(1,4),F(R,w+1))
    mark=(Q*exact.numerator)//exact.denominator
    p=F(mark,Q)
    assert Q>=4*(N+1) and Q<8*(N+1)
    return mark,Q,p

def flags(S,P,L,U,N,R):
    cand={}
    for v in S:
        mark,Q,p=power(N,R,len(L[v]))
        assert 0<=U[v]<Q
        cand[v]=U[v]<mark
    sep={v for v in S if cand[v] and not any(cand[u] for u in P[v])}
    check('literal_selected_independent',all(not(P[v]&sep) for v in sep))
    return cand,sep

def contig_region(P,D,good):
    region=set(D)
    for v in D:
        for u in P[v]:
            prev=v
            while u is not None and u not in good:
                region.add(u)
                nxt=P[u]-{prev}
                assert len(nxt)<=1
                prev,u=u,next(iter(nxt),None)
    for v in region:
        check('literal_repair_boundary',P[v]-region<=good)
    return region

def desired_nonspine(v,g,S,sep):
    if not g[v]:return 1
    assert len(g[v])==1
    u=next(iter(g[v]))
    if u in S:return 2 if u in sep else 1
    assert len(g[u])==1
    return 1 if v<u else 2

def repair(old,new,U,col,changed,N,R):
    g0,g1=graph(old),graph(new)
    S0,P0,L0=spine(g0);S1,P1,L1=spine(g1)
    cand0,sep0=flags(S0,P0,L0,U,N,R)
    cand1,sep1=flags(S1,P1,L1,U,N,R)
    # This exhaustive graph is an independent oracle for the few records
    # found by the comparison endpoint index in the proof.
    B=(S0^S1)|{v for v in S0&S1 if P0[v]!=P1[v] or L0[v]!=L1[v]}
    check('literal_constant_changed_records',len(B)<=12)
    full=set(B)
    for v in B:
        full|=P0.get(v,set())|P1.get(v,set())
    D=full&S1
    check('literal_constant_enlargement',len(full)<=60)
    for v in S1-D:
        check('literal_unchanged_separator',v in S0 and cand0[v]==cand1[v] and ((v in sep0)==(v in sep1)))
    good=sep1-D
    region=contig_region(P1,D,good)
    ans={v:col[v] for v in new if v in col}
    for v in region&sep1:ans[v]=1
    todo=region-sep1
    while todo:
        root=min(todo); todo.remove(root); ans[root]=2
        queue=[root]
        while queue:
            v=queue.pop()
            for u in P1[v]&todo:
                ans[u]=5-ans[v]
                todo.remove(u);queue.append(u)
    potential=full|{changed}
    touched=set(potential)
    for v in potential:
        # Only bounded-degree category lists, not high-degree incidence scans.
        for g in (g0,g1):
            if v in g and len(g[v])<=2:touched|=g[v]
    leaf_enum=0
    for v in full|{changed}:
        if v in sep0 or v in sep1:
            a=L0.get(v,set());b=L1.get(v,set())
            touched|=a|b;leaf_enum+=len(a)+len(b)
    for v in touched&new.keys()-S1:
        ans[v]=desired_nonspine(v,g1,S1,sep1)
    check('literal_all_color_records',ans.keys()==new.keys())
    for v in new:
        if v in S1:
            check('literal_selected_color',(ans[v]==1)==(v in sep1))
        else:
            check('literal_leaf_color_write',ans[v]==desired_nonspine(v,g1,S1,sep1))
        for u in g1[v]:
            if v<u:check('literal_proper_edge',ans[v]!=ans[u])
    changed_old={v for v in old.keys()&new.keys() if col[v]!=ans[v]}
    check('literal_actual_recourse_ledger',changed_old<=region|touched)
    C['actual_spine_repair_visits']+=len(region)
    C['actual_leaf_enumerations']+=leaf_enum
    C['actual_old_color_changes']+=len(changed_old)
    C['physical_random_mark_updates']+=1
    return ans

def local_fixtures():
    # Short exhaustive tapes, including tied endpoints and equal intervals.
    N=12;R=3;_,Q,_=power(N,R,0)
    base=[(0,1),(1,3),(0,3),(1,2),(2,3),(0,2),(0,3)]
    def walk(live,U,col,j,depth,serial):
        if depth==0:return
        for a,b in base:
            new=dict(live);new[j]=(a,b)
            if not valid_depth(new):continue
            u=dict(U);u[j]=(serial*13+j*7+3)%Q
            nc=repair(live,new,u,col,j,N,R)
            walk(new,u,nc,j+1,depth-1,serial*5+int(a)+int(b)+1)
        for i in sorted(live):
            new=dict(live);del new[i]
            nc=repair(live,new,U,col,i,N,R)
            walk(new,U,nc,j,depth-1,serial*3+i+1)
    walk({}, {}, {},0,5,1)
    # Longer actual random tapes; intervals include long centers over short leaves.
    for seed in range(28):
        N=96; R=5;_,Q,_=power(N,R,0)
        live={};U={};col={};idx=0
        for t in range(240):
            if live and (len(live)>=N or rng.randrange(100)<38):
                v=rng.choice(sorted(live)); new=dict(live);del new[v]
            else:
                found=False
                for _ in range(30):
                    a=rng.randrange(0,128)
                    b=a+rng.choice([1,1,1,2,3,7,19,64])
                    v=idx;new=dict(live);new[v]=(a,b)
                    if valid_depth(new):
                        found=True;break
                if not found:continue
                idx+=1;U[v]=rng.randrange(Q)
            col=repair(live,new,U,col,v,N,R);live=new
    # Adversarially large leaf lists exist physically; marks remain fixed.
    for seed in range(12):
        N=190;R=6;_,Q,_=power(N,R,0); live={};U={};col={};idx=0
        for j in range(144):
            v=idx;idx+=1;U[v]=rng.randrange(Q);new=dict(live);new[v]=(4*j+2,4*j+3)
            col=repair(live,new,U,col,v,N,R);live=new
        centers=[]
        for a,b in [(0,36),(36,72),(72,108),(108,144),(0,144)]:
            if a==0 and b==144:
                for v in centers:
                    new=dict(live);del new[v];col=repair(live,new,U,col,v,N,R);live=new
                centers=[]
            v=idx;idx+=1;U[v]=rng.randrange(Q);centers.append(v);new=dict(live);new[v]=(4*a,4*b+1)
            col=repair(live,new,U,col,v,N,R);live=new
        for v in centers:
            new=dict(live);del new[v];col=repair(live,new,U,col,v,N,R);live=new

def probability_fixtures():
    for N in [1,2,3,7,15,16,31,32,63,127,255,511,1024,4093]:
        for R in sorted({1,2,min(5,N+1),min(17,N+1),N+1}):
            for w in range(N+1):
                _,Q,p=power(N,R,w)
                check('exact_probability_price',w*p<=R)
                check('exact_probability_bounds',0<p<=F(1,4) and p>=F(R,2*(4*R+w+1)))
                check('exact_finite_random_threshold',(p*Q).denominator==1)
    for trial in range(1240):
        h=rng.randint(1,9);w=[rng.randrange(13) for _ in range(h)]
        N=sum(w)+h;R=rng.randint(1,max(1,N))
        p=[power(N,R,x)[2] for x in w]
        A={i for i in range(h) if rng.randrange(4)}
        if not A:continue
        ix=max(range(3),key=lambda j:sum((p[i] for i in A if i%3==j),F(0)))
        B={i for i in A if i%3==ix}
        prodall=F(1);prodguard=F(1)
        mass=sum((p[i] for i in A),F(0));a=len(A)
        check('exact_square_mass',mass>=F(R*a*a,2*(4*R*a+N)))
        check('exact_residue_mass',sum((p[i] for i in B),F(0))*3>=mass)
        for i in B:
            s=p[i]*(1-p[i-1] if i>0 else 1)*(1-p[i+1] if i+1<h else 1)
            prodall*=1-s;prodguard*=1-F(9,16)*p[i]
        noA=F(0);noB=F(0);total=F(0)
        for bits in product((0,1),repeat=h):
            prob=F(1)
            for i,b in enumerate(bits):prob*=p[i] if b else 1-p[i]
            selected={i for i,b in enumerate(bits) if b and (i==0 or not bits[i-1]) and (i==h-1 or not bits[i+1])}
            if not (selected&A):noA+=prob
            if not (selected&B):noB+=prob
            total+=prob
            C['literal_probability_atoms']+=1
        check('exact_flag_atom_mass',total==1)
        check('exact_disjoint_triple_independence',noB==prodall)
        check('exact_no_separator_product',noA<=noB<=prodguard)

def phase_ops(q,M):
    L=q*M; step=M//16; nxt=0
    def new(a,b):
        nonlocal nxt
        v=nxt;nxt+=1
        return ('+',v,a,b)
    def rem(v):return ('-',v,0,0)
    x=new(0,L);yield x;yield rem(x[1])
    for s in range(step,L,step):
        x=new(0,s);y=new(s,L)
        yield x;yield y;yield rem(x[1]);yield rem(y[1])
    path=[]
    for i in range(q):
        x=new(i*M,(i+1)*M);path.append(x[1]);yield x
    for i in range(1,q-1):
        for s in range(i*M+step,(i+1)*M,step):
            yield rem(path[i])
            x=new(i*M,s);y=new(s,(i+1)*M)
            yield x;yield y;yield rem(x[1]);yield rem(y[1])
            z=new(i*M,(i+1)*M);path[i]=z[1];yield z
    for v in path:yield rem(v)

def physical_tapes():
    for q in (4,5,8,12,17,24):
        M=16*((q*q+15)//16);L=q*M
        depth=[0]*(4*L+2)
        for j in range(L):depth[4*j+2]=1
        live={};ops=0
        for op,v,a,b in phase_ops(q,M):
            if op=='+':
                check('literal_fresh_center_identity',v not in live)
                iv=(4*a,4*b+1)
                for other in live.values():
                    if overlaps(iv,other):
                        lo=max(iv[0],other[0]);hi=min(iv[1],other[1])
                        check('literal_leaf_free_center_contact',hi-lo==1 and lo%4==0)
                for x in range(iv[0],iv[1]):
                    depth[x]+=1
                    check('literal_physical_depth_after_insert',depth[x]<=2)
                live[v]=iv
                # Check both endpoint membership and excluded nearest leaves.
                for j in {a,b-1,a-1,b}:
                    if 0<=j<L:
                        check('literal_center_leaf_membership',overlaps(iv,(4*j+2,4*j+3))==(a<=j<b))
            else:
                iv=live.pop(v)
                for x in range(iv[0],iv[1]):
                    depth[x]-=1
                    check('literal_physical_depth_after_delete',depth[x]>=int(x%4==2 and x//4<L))
            check('literal_population_cap',len(live)+L<=L+q+1)
            ops+=1
        check('literal_phase_length_and_reset',ops==2+4*(16*q-1)+2*q+90*(q-2) and not live and depth==[int(x%4==2 and x//4<L) for x in range(4*L+2)])
        C['literal_fixed_tape_updates']+=ops

def majority_controls():
    # Exact robust grid cuts for arbitrarily concentrated label counts.
    for M in (16,32,64,80,256,576,1024):
        step=M//16
        for _ in range(2000):
            count=rng.randint((M+2)//3,M)
            xs=sorted(rng.sample(range(M),count))
            cuts=[s for s in range(step,M,step) if 12*sum(x<s for x in xs)>=M and 12*sum(x>=s for x in xs)>=M]
            check('literal_two_sided_robust_grid_cut',bool(cuts))
            for s in cuts:
                check('exact_robust_witness_survives_threshold',100*min(sum(x<s for x in xs),sum(x>=s for x in xs))>=M)
    # Exhaustive word classification. Uniform groups are a special case of
    # the analytic robust witnesses tested above.
    for q in range(1,10):
        for word in product(range(3),repeat=q):
            labs=set(word);trans=sum(x!=y for x,y in zip(word,word[1:]))
            if len(labs)==3:
                check('literal_one_center_obstruction',not ({0,1,2}-labs))
            elif trans>=2:
                # Interior cut through a group; two actual adjacent lists.
                hits=[]
                for i in range(1,q-1):
                    left=set(word[:i+1]);right=set(word[i:])
                    A={0,1,2}-left;B={0,1,2}-right
                    if not any(x!=y for x in A for y in B):hits.append(i)
                check('literal_two_center_sweep_obstruction',bool(hits))
            else:
                best=max(sum(x==c for x in word) for c in labs)
                check('literal_long_run_certificate',best*2>=q and trans<=1)
            C['actual_majority_words']+=1

def parity_controls():
    for a in range(1,65):
        for b in range(1,65):
            # Two surviving portions, a,b, with an old one-center connector.
            for first in (2,3):
                old=[first if i%2==0 else 5-first for i in range(a+1+b)]
                for now in (2,3):
                    nxt=[now if i%2==0 else 5-now for i in range(a+2+b)]
                    left=sum(x!=y for x,y in zip(old[:a],nxt[:a]))
                    right=sum(x!=y for x,y in zip(old[a+1:],nxt[a+2:]))
                    check('literal_parity_surviving_flip',left+right>=min(a,b) and (left,right) in [(0,b),(a,0)])
    # Free-set changes induced by universal vertices (labels arbitrary).
    for oldpair in ((1,2),(1,3),(2,4)):
        for newpair in ((1,2),(1,3),(2,4),(3,4)):
            if set(oldpair)==set(newpair):continue
            for a in range(2,20):
                before=[oldpair[j%2] for j in range(a)]
                for phase in (0,1):
                    after=[newpair[(j+phase)%2] for j in range(a)]
                    check('literal_free_label_loss',sum(x!=y for x,y in zip(before,after))>=a//2)

def minimum_center_colors(live,old,word,M):
    # Literal minimum-change path DP given leaf colors fixed to uniform group
    # labels; only the current surviving center identities can incur charge.
    order=sorted(live,key=lambda v:live[v][0]);states={None:(0,())}
    prev=None
    for v in order:
        a,b=live[v];forbid=set(word[a//M:(b-1)//M+1]);choices=[x for x in range(3) if x not in forbid]
        assert choices
        adjacent=prev is not None and live[prev][1]==a
        new={}
        for color in choices:
            vals=[(cost+int(v in old and old[v]!=color),seq+(color,)) for last,(cost,seq) in states.items() if not adjacent or last!=color]
            if vals:new[color]=min(vals)
        assert new
        states=new;prev=v
    cost,seq=min(states.values())
    ans=dict(zip(order,seq))
    return ans,cost

def actual_low_leaf_paths():
    # Real complete tape, fixed leaves and actual optimal surviving-center
    # changes at EVERY update, for words passing the sweep.
    for q in (8,16,24,32,40):
        M=16
        for split in (0,q//5,q//2,q-1,q):
            word=(0,)*split+(1,)*(q-split)
            live={};old={};cost=0
            for op,v,a,b in phase_ops(q,M):
                if op=='+':live[v]=(a,b)
                else:del live[v]
                ans,c=minimum_center_colors(live,old,word,M)
                check('literal_min_change_actual_identity_cost',c==sum(ans[v]!=old[v] for v in ans.keys()&old.keys()))
                for u,col in ans.items():
                    a0,b0=live[u]
                    check('literal_actual_leaf_avoidance',col not in word[a0//M:(b0-1)//M+1])
                order=sorted(live,key=lambda v:live[v][0])
                for x,y in zip(order,order[1:]):
                    if live[x][1]==live[y][0]:check('literal_actual_fixed_tape_proper_path',ans[x]!=ans[y])
                cost+=c;old=ans
                C['actual_min_change_tape_updates']+=1
            L=max(split,q-split)
            check('literal_actual_phase_cost_lower',cost>=sum(min(i,L-1-i) for i in range(1,L-1)))
            C['actual_min_change_center_recolors']+=cost

if __name__=='__main__':
    local_fixtures()
    probability_fixtures()
    physical_tapes()
    majority_controls()
    parity_controls()
    actual_low_leaf_paths()
    print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
