#!/usr/bin/env python3
"""Exact reproducible finite controls; no solver, timing, or external data."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import random, json

C = Counter()
def ck(b, name):
    assert b, name
    C[name] += 1

def make_chunks(jobs):
    chunks = {}
    ops = []
    for j,(r,seq) in enumerate(jobs):
        seq = tuple(p for p in seq if p>0)
        assert seq and all(type(p) is int and p>0 for p in seq)
        ops.append(seq)
        kprev = -1
        idx = -1
        for i,p in enumerate(seq):
            k = p.bit_length()-1
            if k>kprev:
                idx += 1
                kprev = k
                chunks[(j,idx)] = (r,k,[])
            chunks[(j,idx)][2].append(p)
    return chunks,ops

def run(jobs):
    # The physical decisions below use current revealed sizes/classes only.
    # The precomputed metadata is consulted ONLY in independent checks afterwards.
    chunks,ops = make_chunks(jobs)
    n=len(jobs)
    m=max(len(seq) for _,seq in jobs)
    F=set(); P=[]; idx=[0]*n; left=[0]*n; cur=[None]*n; klass={}
    act={}; finish={}; ticks=[]; snaps=[]
    byrel=defaultdict(list)
    for j,(r,s) in enumerate(jobs): byrel[r].append(j)
    t=0; alg_flow=0; done=0
    while done<n:
        for j in byrel[t]:
            c=(j,0); cur[j]=c; left[j]=ops[j][0]; klass[c]=left[j].bit_length()-1
            act[c]=t; F.add(c)
        js=F|set(P); alg_flow+=len(js)
        ck(len(js)==len(F)+len(P), 'physical_disjoint')
        ck(all(cur[c[0]]==c for c in js), 'one_active_chunk')
        ck(4*(len(F)+1)>=len(js),'full_fraction')
        # snapshots before the push, exactly the convention of the proof
        snaps.append((frozenset(F),tuple(P),frozenset(act)))
        before=frozenset(F); st=tuple(P); push=None
        if F:
            x=min(F,key=lambda c:(klass[c],left[c[0]],c[0]))
            if not P or (4*len(F)>=len(js) and klass[x]<klass[P[-1]]):
                F.remove(x); P.append(x); push=x
        if not P:
            ck(not F,'idle_empty'); ticks.append((None,None,push,before,st)); t+=1; continue
        c=P[-1]; h=klass[c]; j=c[0]
        ck(all(klass[P[i]]>klass[P[i+1]] for i in range(len(P)-1)),'stack_strict_actual')
        ck(c==cur[j] and left[j]>0,'physical_operation')
        ticks.append((c,h,push,before,st))
        left[j]-=1
        if left[j]==0:
            idx[j]+=1
            if idx[j]==len(ops[j]):
                ck(P.pop()==c,'pop_completion'); finish[c]=t+1; cur[j]=None; done+=1
            else:
                # Actual revelation is at completion; no future access before this line.
                left[j]=ops[j][idx[j]]; k=left[j].bit_length()-1
                if k>h:
                    ck(P.pop()==c,'pop_new_record'); finish[c]=t+1
                    cc=(j,c[1]+1); cur[j]=cc; klass[cc]=k; act[cc]=t+1; F.add(cc)
                else:
                    ck(k<=h,'continue_record_chunk')
                    # No queue changes within a chunk.
        t+=1
    snaps.append((frozenset(),tuple(),frozenset(act)))
    ck(set(chunks)==set(act)==set(finish),'all_chunks_realized')
    # Independently compute whole-job SRPT in the corresponding integer model.
    rem={}; optsets=[]; opt_flow=0
    for u in range(len(ticks)+1):
        for j in byrel[u]: rem[j]=sum(ops[j])
        alive=frozenset(j for j,p in rem.items() if p>0); optsets.append(alive)
        opt_flow+=len(alive)
        if alive:
            j=min(alive,key=lambda x:(rem[x],x)); rem[j]-=1
    ck(not any(rem.values()),'opt_finishes')
    ck(alg_flow<=676*m*opt_flow,'flow_bound')
    # Structural metadata agreement is independent of the scheduling decisions.
    for c,(r,k,s) in chunks.items():
        ck(k==klass[c],'literal_record_class')
        ck(sum(tick[0]==c for tick in ticks)==sum(s),'literal_chunk_volume')
    return chunks,ops,m,ticks,snaps,act,finish,optsets,alg_flow,opt_flow

def check_snapshot(jobs, res, tau, full_replay):
    chunks,ops,m,ticks,snaps,act,finish,optsets,_,_=res
    F,P,E=snap=snaps[tau]; J=F|set(P); U=optsets[tau]
    if not J:
        ck(not U,'work_conserving_empty'); return
    ck(bool(U),'work_conserving_nonempty')
    K={}; V={}
    for c in E:
        r,h,ss=chunks[c]
        if c in F:
            h1=min(h,max([0]+[ticks[t][1] for t in range(act[c],tau) if ticks[t][0] is not None]))
        else: h1=h
        K[c]=h1; V[c]=sum(min(p,2**(h1+1)-1) for p in ss)
        ck(2**h1<=V[c]<len(ss)*2**(h1+1),'effective_volume')
        ck(V[c]<=sum(ss),'volume_leq_actual')
        if c not in F: ck(h1==h and V[c]==sum(ss),'processed_unchanged')
        if c in F and h1<h: C['lowered_full_observed']+=1
        if c in F and c[1] and h1<chunks[(c[0],c[1]-1)][1]: C['dropped_below_predecessor_observed']+=1
    # Replay every earlier tick for small cases and representative ticks for large ones.
    if full_replay: replay=range(tau)
    else: replay=sorted(set(t for t in [0,tau-1,tau//2,*[act[c] for c in F]] if 0<=t<tau))
    for t in replay:
        c,h,push,before,oldP=ticks[t]
        if c is None:
            ck(not before and not oldP,'effective_idle'); continue
        ck(c in E and K[c]==h,'actual_processed_class')
        ck(all(K[x]>=0 for x in before|set(oldP)), 'effective_active')
        n=len(before)+len(oldP)
        if push:
            ck(push==c and push in before,'effective_actual_push')
            ck(K[push]==min(K[x] for x in before),'effective_min_push')
            ck(not oldP or (4*len(before)>=n and K[push]<K[oldP[-1]]),'effective_valid_push')
            FF=before-{push}; PP=oldP+(push,)
        else:
            ck(bool(oldP) and oldP[-1]==c,'effective_no_push_top')
            ck(not before or 4*len(before)<n or min(K[x] for x in before)>=h,'effective_valid_no_push')
            FF=before; PP=oldP
        ck(all(K[PP[i]]>K[PP[i+1]] for i in range(len(PP)-1)),'effective_stack_order')
        other=FF|set(PP[:-1]); lo=sum(K[x]<h for x in other); le=sum(K[x]<=h for x in other)
        ck(lo==0 or le==1,'effective_stack_lemma_c')
    byk=defaultdict(list)
    for c in F: byk[K[c]].append(c)
    Kjob={j:max(K[c] for c in E if c[0]==j) for j in set(c[0] for c in E)}
    pjob={j:sum(V[c] for c in E if c[0]==j) for j in Kjob}
    for j in Kjob: ck(pjob[j]<=2*m*2**Kjob[j],'activated_job_volume')
    charges=defaultdict(Fraction); obj=Fraction(0); skipped=0
    for k in sorted(byk):
        f=len(byk[k]); witnesses={}
        for strict in (True,False):
            if strict and k==0:
                witnesses[strict]=(frozenset(),0); continue
            def good(h): return h<k if strict else h<=k
            s=max([-1]+[t for t in range(tau) if ticks[t][0] is None or not good(ticks[t][1])])
            S=frozenset(c for c in E if good(K[c]) and jobs[c[0]][0]>s)
            e=max(0,sum(V[c] for c in S)-(tau-min(jobs[c[0]][0] for c in S))) if S else 0
            targets=frozenset(c for c in F if good(K[c])); old=targets-S
            work=[ticks[t][0] for t in range(s+1,tau)]
            ck(all(c is not None and good(K[c]) for c in work),'busy_suffix')
            outside=[c for c in work if c not in S]; w=sum(V[c] for c in targets)
            if strict:
                ck(not outside,'strict_no_old_processing')
                ck(len(old)<=1,'strict_single_old_tail')
                ck(e>=w-sum(V[c] for c in old),'strict_exact_excess')
                if old:
                    d=next(iter(old)); C['strict_dropped_tail_observed']+=1
                    ck(d[1]>0 and act[d]==s+1 and ticks[s][0]==(d[0],d[1]-1) and finish[(d[0],d[1]-1)]==s+1,'strict_tail_literal_birth')
            else:
                ck(len({c[0] for c in outside})<=1,'weak_one_old_work_job')
                ck(len(old)<=2,'weak_two_old_targets')
                ck(len(outside)+sum(V[c] for c in old)<=2*m*2**(k+1),'weak_combined_omission')
                ck(e>=w-2*m*2**(k+1),'weak_exact_excess')
                if len(old)==2: C['weak_two_old_observed']+=1
            ck(e>=sum(V[c] for c in targets&S)-len(outside),'literal_excess_capacity')
            groups=defaultdict(int)
            for c in S: groups[c[0]]+=V[c]
            for j in groups: ck(good(Kjob[j]),'whole_activated_job_class_membership')
            ck(sum(min(v,e) for j,v in groups.items() if j in U)>=e,'job_cover_srpt')
            witnesses[strict]=(S,e)
        if f>=8*m:
            S,e=witnesses[False]; y=Fraction(1,2**k)
            ck(e*y>=Fraction(f,2),'dense_contribution')
            C['dense_dual_observed']+=1
        else:
            S,e=witnesses[True]
            if e==0:
                skipped+=f; continue
            y=Fraction(f,e); C['sparse_dual_observed']+=1
        obj+=e*y
        groups=defaultdict(int)
        for c in S: groups[c[0]]+=V[c]
        for j,v in groups.items(): charges[j]+=min(v,e)*y
    ck(skipped<16*m,'zero_sparse_at_most_two')
    ck(obj>=Fraction(len(F)-16*m,2),'dual_objective')
    for j,v in charges.items(): ck(v<=76*m,'actual_job_dual_load')
    ck(obj<=sum(charges[j] for j in U),'dual_cover_sum')
    ck(obj<=76*m*len(U),'dual_scaled_certificate')
    ck(len(J)<=676*m*len(U),'pointwise_bound')

def exercise(jobs, allsnaps=True, full_replay=True):
    res=run(jobs); L=len(res[3]); m=res[2]
    C['instances']+=1
    if allsnaps: times=range(L+1)
    else: times=sorted(set([0,L,L//2,*[r for r,_ in jobs],*[t for t in res[5].values()],*[t for t in range(0,L+1,max(1,L//16))]]))
    for t in times: check_snapshot(jobs,res,t,full_replay)
    return res

# Explicit dropped-tail counterexample to blindly re-forming chunks after the cap.
exercise([(0,(4,64)),(0,(7,))],True,True)
# Other directed record patterns, releases at idle epochs and exact boundaries.
for j in range(1,8):
    exercise([(0,(2**j,0,2**(j+2),1)),(0,(2**j+1,)),(2**j,(1,1,1)),(2**j+3,(4,0,2))],False,False)
# Dense threshold and many sparse classes, plus repeated idle epochs.
exercise([(0,(1,)) for _ in range(20)]+[(30,(1,)) for _ in range(20)],True,True)
exercise([(0,(1,2,1)) for _ in range(40)],False,False)
exercise([(0,(1<<i,1,1<<(i+1))) for i in range(7)],False,False)
# Exhaustive 2-job ordered positive patterns of length 1,2, and release 0..3.
seqs=[(x,) for x in range(1,5)]+list(product(range(1,5),repeat=2))
for a,b,r in product(seqs,seqs,range(4)):
    exercise([(0,a),(r,b)],True,True)
# Mixed-stage, arrival and power-of-two boundaries with deterministic seed.
rng=random.Random(292026)
for i in range(420):
    n=rng.randrange(2,9); jobs=[]
    for j in range(n):
        s=tuple(rng.randrange(0,13) for _ in range(rng.randrange(1,5)))
        if not any(s): s=(1,)+s[1:]
        jobs.append((rng.randrange(0,24),s))
    exercise(jobs,True,False)
for i in range(160):
    n=rng.randrange(8,29); jobs=[]
    for j in range(n):
        s=tuple(rng.choice([1,2,3,4,7,8,15,16,31,32]) for _ in range(rng.randrange(1,6)))
        jobs.append((rng.randrange(0,40),s))
    exercise(jobs,False,False)
assert C['dropped_below_predecessor_observed']>0 and C['strict_dropped_tail_observed']>0
assert C['dense_dual_observed']>0 and C['sparse_dual_observed']>0
print(json.dumps({'counts':dict(sorted(C.items())),'total_counted_controls':sum(C.values()),'scope':'finite deterministic exact integer simulation and rational dual audit; no system benchmark'},indent=2,sort_keys=True))
