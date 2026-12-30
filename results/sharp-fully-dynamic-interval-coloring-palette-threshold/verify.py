#!/usr/bin/env python3
import itertools, json, math, random
from collections import Counter
C=Counter()
def ck(name,ok,weight=1):
    assert ok,name
    C[name]+=weight

def graph(I):
    ev=[]
    for i,(l,r) in I.items():
        assert l<r
        ev.extend(((l,1,i),(r,0,i)))
    A={i:set() for i in I};act=set()
    for _,typ,i in sorted(ev):
        if typ:
            if len(act)>=2:return None
            for j in act:A[i].add(j);A[j].add(i)
            act.add(i)
        else:act.remove(i)
    return A

def proper(A,col):
    ck('all_record_colors',set(A)==set(col) and all(1<=x<=4 for x in col.values()),len(A)+1)
    for i,ns in A.items():
        for j in ns:
            if i<j:ck('literal_overlap_coloring',col[i]!=col[j])

def paths(A):
    spine={i for i in A if len(A[i])>=2}; P={i:A[i]&spine for i in spine}
    for i,ns in P.items():ck('spine_degree_two',len(ns)<=2)
    seen=set();out=[]
    for i in sorted(P):
        if len(P[i])>1 or i in seen:continue
        cur=i;prev=None;p=[]
        while cur is not None:
            ck('spine_unique_path',cur not in seen);seen.add(cur);p.append(cur)
            nxt=P[cur]-({prev} if prev is not None else set())
            prev,cur=cur,next(iter(nxt)) if nxt else None
        out.append(p)
    ck('spine_paths_cover',seen==spine,len(spine)+1)
    return spine,P,out

def ordinary(A,three=True):
    S,P,ps=paths(A);col={}
    for p in ps:
        for j,i in enumerate(p):col[i]=2+(j%2)
    for i in A:
        if i in S:continue
        if len(A[i])==1:
            j=next(iter(A[i]))
            if j not in S:col[i]=1+int(i>j)
            else:col[i]=1
        else:col[i]=1
    proper(A,col);return col

def upper(A,old,col,B,four=False):
    S,P,ps=paths(A)
    O={i for i in old if len(old[i])>=2}
    dirty={i for i in S if i not in O or P[i]!=(old[i]&O) or (A[i]-S)!=(old[i]-O)}
    heavy={i for i in S if len(A[i]-S)>B}
    ck('heavy_leaf_disjoint_mass',len(heavy)*(B+1)<=len(A))
    ck('bounded_dirty_spines',len(dirty)<=12)
    res={i:col[i] for i in S-dirty}
    if four:
        for i in sorted(dirty):
            res[i]=min({2,3,4}-{res[j] for j in P[i] if j in res})
    else:
        for p in ps:
            marked=set();n=len(p)
            for k,d in enumerate(p):
                if d not in dirty:continue
                marked.add(k)
                for dr in (-1,1):
                    j=k+dr
                    while 0<=j<n:
                        i=p[j]
                        if i not in dirty and col[i]==1:break
                        marked.add(j)
                        if i not in dirty and i not in heavy:break
                        j+=dr
            ck('local_region_size',len(marked)<=len(dirty)*(2*len(heavy)+2*len(dirty)+5))
            runs=[]
            for j in sorted(marked):
                if not runs or runs[-1][-1]+1!=j:runs.append([j])
                else:runs[-1].append(j)
            for R in runs:
                l,r=R[0],R[-1];L=res.get(p[l-1]) if l else None;U=res.get(p[r+1]) if r+1<n else None
                for j in R:
                    ck('good_separator_not_rebuilt',p[j] in dirty or col[p[j]]!=1)
                def alternating(a,b,left,right):
                    if a>b:return {} if left!=right or left in (None,1) else None
                    for first in (2,3):
                        vals={p[j]:2+((first-2+j-a)%2) for j in range(a,b+1)}
                        if (left is None or vals[p[a]]!=left) and (right is None or vals[p[b]]!=right):return vals
                    return None
                new=alternating(l,r,L,U)
                if new is None:
                    ck('parity_conflict_two_fixed_nonseparator',L in (2,3) and U in (2,3))
                    cand=[j for j in R if p[j] not in heavy]
                    ck('repair_light_exists',bool(cand))
                    z=cand[0];new={p[z]:1}
                    left=alternating(l,z-1,L,1);right=alternating(z+1,r,1,U)
                    ck('separator_two_sides',left is not None and right is not None)
                    new.update(left);new.update(right);C['actual_new_separator']+=1
                res.update(new)
    ck('all_spines_assigned',set(res)==S)
    for i in A:
        if i in S:
            ck('separator_light_or_four',res[i]!=1 or i not in heavy)
            continue
        if len(A[i])==1:
            j=next(iter(A[i]))
            res[i]=(2 if res[j]==1 else 1) if j in S else 1+int(i>j)
        else:res[i]=1
    proper(A,res)
    if not four:ck('three_palette',max(res.values(),default=1)<=3)
    r=sum(res[i]!=col[i] for i in A.keys()&old.keys())
    ck('actual_recourse_bound',r <= (24 if four else 100*(B+len(heavy)+1)))
    C['actual_old_record_changes']+=r
    return res

def structural(A,old,inserted,deleted):
    if inserted is not None:
        ck('at_most_two_nonisolated_old_neighbors',sum(bool(old[j]) for j in A[inserted])<=2)
    if deleted is not None:
        ck('at_most_two_old_spine_neighbors',sum(len(old[j])>=2 for j in old[deleted])<=2)
    ck('at_most_two_old_spine_membership_changes',sum((len(A[i])>=2)!=(len(old[i])>=2) for i in A.keys()&old.keys())<=2)

def run_tape(tape,B):
    I={};old={};c3={};c4={};nextid=0
    for op,arg in tape:
        if op=='+':
            i=nextid;nextid+=1;I[i]=arg;ins=i;dele=None
        else:del I[arg];ins=None;dele=arg
        A=graph(I);ck('valid_update_depth_two',A is not None)
        structural(A,old,ins,dele)
        c3=upper(A,old,c3,B);c4=upper(A,old,c4,B,True)
        C['literal_interval_updates']+=1;old=A
    C['literal_tapes']+=1

# Exhaust all small valid interval subsets (deterministic order and reverse
# deletion), and random insert/delete sequences, including long containment.
ivs=[(i,j) for i in range(6) for j in range(i+1,7)]
for m in range(1,5):
    for ss in itertools.combinations(ivs,m):
        if graph(dict(enumerate(ss))) is None:continue
        run_tape([('+',x) for x in ss]+[('-',i) for i in reversed(range(m))],1+(m%3))
rng=random.Random(29121813)
for trial in range(160):
    I={};t=[];nid=0
    for step in range(75):
        if I and rng.randrange(4)==0:
            i=rng.choice(sorted(I));del I[i];t.append(('-',i));continue
        for _ in range(80):
            a=rng.randrange(200);b=a+rng.choice([1,1,2,4,7,30,80])
            if graph(dict(I,**{} ) | {nid:(a,b)}) is not None:
                I[nid]=(a,b);nid+=1;t.append(('+',(a,b)));break
        else:
            if I:i=rng.choice(sorted(I));del I[i];t.append(('-',i))
    run_tape(t,1+trial%9)
# Heavy stars, bridges, deletions, and leaf counts at threshold.
for q in range(3,18):
    t=[('+',(4*i,4*i+1)) for i in range(8*q)]
    # four adjacent centers with gaps permitting parity repair.
    for j in range(4):t.append(('+',(8*q*j-2,8*q*(j+1)-1)))
    t += [('-',8*q+1),('+',(8*q-2,16*q-1)),('-',8*q+2),('+',(16*q-2,24*q-1))]
    run_tape(t,q//2+1)

# Adversary runs on literal intervals and actual proper colorings.  Stable
# 2/3-spine policy exercises parity flips, an actual upper algorithm exercises
# light separators, and deliberate legal leaf recolorings exercise retirement.
def phase(q,mode,mixed=False):
    n=24*q*q;I={i:(4*i,4*i+1) for i in range(n)};A=graph(I);col={i:1 for i in I};nid=n;B=math.ceil(math.sqrt(n+4*q+3))
    P=4*q+2
    if mixed:
        col={i:1 if (i%5 in (0,2,4)) else 2+(i%2) for i in I}
    groups=[];bounds=[];g=[];start=0
    for i in range(n):
        if col[i]==1:g.append(i)
        if len(g)==q:
            groups.append(tuple(g));bounds.append((start,i));g=[];start=i+1
            if len(groups)==P:break
    ck('phase_initial_core_groups',len(groups)==P)
    if mixed:ck('literal_mixed_nondesignated_leaves',any(b-a+1>q for a,b in bounds))
    dead=set();ops=0;deaths=0;center_moves=0;leaf_moves=0;retire=0;reserve_moves=0;good=0;attempts=0
    left=[];right=[];reserve=[2*q,2*q+1];bridges=[];kill_index=None
    def geom(lo,hi):return (4*bounds[lo][0]-2,4*bounds[hi][1]+3)
    def upd(op,arg,kill=None):
        nonlocal A,col,nid,ops,leaf_moves,center_moves,deaths
        old=A;oc=col
        if op=='+':i=nid;nid+=1;I[i]=arg;ins=i;dele=None
        else:i=arg;del I[i];ins=None;dele=i
        A=graph(I);ck('adversarial_actual_depth_two',A is not None)
        structural(A,old,ins,dele)
        if mode=='upper':new=upper(A,old,oc,B)
        else:new=ordinary(A)
        if kill is not None and kill not in dead:
            for j in groups[kill]:
                if new[j]==1:new[j]=min({2,3}-{new[v] for v in A[j]})
        proper(A,new);ck('adversarial_three_colors',max(new.values())<=3)
        for j in I.keys()&oc.keys():
            if oc[j]!=new[j]:
                if j<n:leaf_moves+=1
                else:center_moves+=1
        col=new;ops+=1;newdead={j for j,g in enumerate(groups) if sum(col[i]==1 for i in g)*2<q}-dead
        dead.update(newdead);deaths+=len(newdead)
        C['adversarial_new_deaths']+=len(newdead)
        ck('permanent_leaves_preserved',set(range(n))<=I.keys(),n)
        ck('population_cap',len(I)<=n+P+2)
        return i,newdead
    def addcore(j,lo=None,hi=None):
        lo=j if lo is None else lo;hi=j if hi is None else hi
        i,_=upd('+',geom(lo,hi));return [j,lo,hi,i]
    for j in range(P):
        if j in reserve:continue
        if len(dead)>=q:break
        (left if j<reserve[0] else right).append(addcore(j))
    def remove(side,k):
        nonlocal retire
        core,lo,hi,i=side.pop(k);ck('retired_distinguished_group_dead',core in dead)
        upd('-',i);retire+=1
        if k:
            p,a,b,pi=side[k-1];upd('-',pi);side[k-1]=addcore(p,a,hi)
            C['physical_center_span_merges']+=1
    def repair():
        nonlocal reserve_moves
        while len(dead)<q:
            found=False
            for side in (left,right):
                for k,v in enumerate(side):
                    if v[0] in dead:remove(side,k);found=True;break
                if found:break
            if found:continue
            for r,side in enumerate((left,right)):
                if reserve[r] not in dead:continue
                ck('reserve_replacement_available',len(side)>=q)
                core,lo,hi,i=side.pop(-1 if r==0 else 0);upd('-',i);reserve[r]=core;reserve_moves+=1;found=True;break
            if not found:break
    def livecheck():
        ck('restored_chain_sizes',len(left)>=q and len(right)>=q)
        ck('alive_reserves',all(j not in dead for j in reserve))
        for side in (left,right):
            for j,v in enumerate(side):
                core,lo,hi,i=v;ck('live_center_covers_own_core',core not in dead and all(x in A[i] for x in groups[core]))
                ck('chain_avoid_blocked_color',col[i]!=1)
                nbr={x[3] for x in side[max(0,j-1):j+2] if x is not v}
                ck('literal_center_path_edges',{u for u in A[i] if u>=n}==nbr)
        ck('gap_two_sides_ordered',left[-1][2]<reserve[0]<reserve[1]<right[0][1] or left[-1][0]<reserve[0]<reserve[1]<right[0][0])
    while attempts<q and len(dead)<q:
        repair()
        if len(dead)>=q:break
        livecheck();attempts+=1
        L=left[-1][3];R=right[0][3];before={x[3]:col[x[3]] for x in left+right};need=2 if col[L]==col[R] else 1
        start=I[L][1]-1;end=I[R][0]+1
        if need==1: spans=[(start,end)]
        else:
            j=bounds[reserve[0]][1];spans=[(start,4*j+3),(4*j+2,end)]
        newdeath=False
        for u,w in enumerate(spans):
            target=None
            if mode=='retire' and u==0:
                target=reserve[0] if attempts%3==1 else (right[len(right)//2][0] if attempts%3==2 else reserve[1])
            i,dd=upd('+',w,target);bridges.append(i)
            if dd:newdeath=True;break
        if not newdeath:
            full=left+[[None,None,None,x] for x in bridges]+right
            for a,b in zip(full,full[1:]):ck('actual_completed_bridge_path',b[3] in A[a[3]])
            ck('bridge_colors_two',all(col[x[3]]!=1 for x in full))
            flips=sum(col[i]!=x for i,x in before.items())
            ck('actual_parity_requires_q_flips',flips>=q)
            C['actual_parity_center_flips']+=flips;good+=1
        for i in bridges:upd('-',i)
        bridges=[]
    ck('terminal_phase_threshold',len(dead)>=q or attempts==q)
    ck('distinct_death_leaf_charge',leaf_moves*2>=q*len(dead))
    ck('successful_attempt_center_charge',center_moves>=q*good)
    ck('phase_total_lower',(leaf_moves+center_moves)*2>=q*q)
    ck('phase_accounting_failed_attempts',attempts-good<=len(dead))
    for i in list(I):
        if i>=n:upd('-',i)
    ck('phase_returns_to_leaf_bank',set(I)==set(range(n)))
    ck('phase_update_upper',ops<=100*q)
    C['actual_phase_updates']+=ops;C['actual_phase_leaf_recolors']+=leaf_moves;C['actual_phase_center_recolors']+=center_moves;C['actual_reserve_transfers']+=reserve_moves;C['actual_retirements']+=retire;C['actual_phases']+=1
for q in (4,5,7,10,14):
    for mode in ('stable','upper','retire'):phase(q,mode)
for q in (4,7,11):
    for mode in ('stable','retire'):phase(q,mode,True)
# All 2-color chain orientations and varying bridges/available labels.  Verify
# that any valid completion with no dead core has the parity flip or a lost
# occupied color, including arbitrary universal-palette label changes.
for q in range(2,7):
    for oldpair in itertools.combinations((2,3,4,5,6),2):
        for newpair in itertools.combinations((2,3,4,5,6),2):
            for a,b in itertools.product(oldpair,repeat=2):
                L=[oldpair[(oldpair.index(a)+j)%2] for j in range(q)]
                R=[oldpair[(oldpair.index(b)+j)%2] for j in range(q)]
                t=2 if L[-1]==R[0] else 1
                for x in newpair:
                    full=[newpair[(newpair.index(x)+j)%2] for j in range(2*q+t)]
                    flips=sum(u!=v for u,v in zip(L+R,full[:q]+full[-q:]))
                    ck('universal_palette_parity_lower',flips>=q//2)
                    if oldpair==newpair:ck('unchanged_palette_full_chain_flip',flips>=q)
# Integer ledger all possible stopping totals, no stochastic interpretation.
for q in range(4,100):
    for d in range(q+3):
        for a in range(q+1):
            if d<q and a<q:continue
            for g in range(a+1):
                if a-g>d:continue
                ck('terminal_integer_charge',2*q*g+q*d>=q*q)
print(json.dumps({'checks':dict(sorted(C.items())),'total':sum(C.values()),'scope':'literal depth-two intervals and exact recourse, parity and phase accounting; not timing'},sort_keys=True,indent=2))
