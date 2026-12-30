#!/usr/bin/env python3
"""Exact finite physical controls for the unrestricted stable comparator theorem."""
import hashlib
import itertools as it
import json
import random

rng=random.Random(8220)
counts={}
evidence=hashlib.sha256()
def record(label,x):
    counts[label]=counts.get(label,0)+1
    evidence.update((label+":"+json.dumps(x,separators=(",",":"))+"\n").encode())
def key_value(r,I):
    if I is None: return r+1
    l,h=I
    return r-l if r<l else r-h if r>h else 0
def run(pi,ops,I=None):
    a=list(pi)
    trace=[]
    for op in ops:
        if op[0]=="P":
            a=[a[i] for i in op[1]]
            continue
        _,i,j,f=op
        x,y=a[i],a[j]
        u,v=key_value(x,I),key_value(y,I)
        s=(u>v) if u!=v else bool(f)
        trace.append((min(x,y),max(x,y),s,bool(f)))
        if s: a[i],a[j]=y,x
    return a,trace
def relative(n,trace,I):
    a=list(range(n));x={};l,h=I
    for i,j,s,f in trace:
        if s!=f:
            x[i,j]=x.get((i,j),0)+1
            if l<=i<j<=h:a[i],a[j]=a[j],a[i]
    return a,x
def inversions(p):
    return sum(a>b for i,a in enumerate(p) for b in p[i+1:])
def interval_check(pi,ops,stable=False):
    n=len(pi);ref,trace=run(pi,ops);P={}
    for l in range(n):
        for h in range(l,n):
            actual,_=run(pi,ops,(l,h))
            rel,x=relative(n,trace,(l,h))
            assert actual==[rel[r] for r in ref]
            P[l,h]=inversions(rel[l:h+1])%2
            assert P[l,h]==sum(v for (i,j),v in x.items() if l<=i<j<=h)%2
            if stable:
                assert ref==list(range(n))
                assert actual==list(range(l))+[r for r in pi if l<=r<=h]+list(range(h+1,n))
                assert P[l,h]==inversions([r for r in pi if l<=r<=h])%2
            record("stable_actual_collapse" if stable else "arbitrary_actual_collapse",
                   [pi,l,h,actual,P[l,h]])
    for i in range(n):
        for j in range(i+1,n):
            p=P[i,j]^P.get((i+1,j),0)^P.get((i,j-1),0)^P.get((i+1,j-1),0)
            assert p==x.get((i,j),0)%2
            if stable:assert p==(pi.index(j)<pi.index(i))
            record("stable_rank_inversion_difference" if stable else "arbitrary_rank_interval_difference",
                   [i,j,p])
def normalize(n,ops):
    labels=list(range(n));g=[]
    for op in ops:
        if op[0]=="P":labels=[labels[i] for i in op[1]];continue
        _,i,j,f=op
        g.append(("C",labels[j] if f else labels[i],labels[i] if f else labels[j],0))
        if f:labels[i],labels[j]=labels[j],labels[i]
    return g,labels
def close_equal_trace(n,ops):
    _,p=normalize(n,ops)
    return list(ops)+[("P",tuple(p.index(i) for i in range(n)))]

for n in range(2,9):
    for _ in range(300):
        pi=list(range(n));rng.shuffle(pi)
        ops=[]
        for t in range(rng.randrange(1,70)):
            if rng.randrange(9)==0:
                p=list(range(n));rng.shuffle(p);ops.append(("P",p))
            else:ops.append(("C",*rng.sample(range(n),2),rng.randrange(2)))
        ops=close_equal_trace(n,ops)
        g,p=normalize(n,ops);assert p==list(range(n))
        assert run(pi,ops)[0]==run(pi,g)[0]
        record("actual_normalized_distinct",[pi,run(pi,g)[0]])
        for l in range(n):
            for h in range(l,n):
                assert run(pi,ops,(l,h))[0]==run(pi,g,(l,h))[0]
                record("actual_normalized_collapse",[n,l,h,run(pi,g,(l,h))[0]])
        interval_check(pi,ops)

for n in range(1,7):
    ops=[("C",i,i+1,0) for t in range(n) for i in range(t%2,n-1,2)]
    assert len(ops)==n*(n-1)//2
    for pi in it.permutations(range(n)):
        ref,trace=run(pi,ops)
        assert ref==list(range(n))
        assert sum(s for _,_,s,_ in trace)==inversions(pi)
        record("exact_odd_even_actual_swap_count",[n,pi,inversions(pi)])
        interval_check(pi,ops,True)

def interval_word_ok(n,W):
    for size in range(3,n+1):
        for l in range(n-size+1):
            h=l+size-1;a=list(range(n))
            for i,j in W:
                if l<=i<j<=h:a[i],a[j]=a[j],a[i]
            if a[l:h+1]!=list(range(h,l-1,-1)):return False
    return True
def wire_word(n,W):
    a=list(range(n-1,-1,-1));good=True
    for i,j in W:
        p,q=a.index(i),a.index(j)
        good=good and p==q+1
        a[p],a[q]=a[q],a[p]
    return good and a==list(range(n))
# Exhaustive all chronological pair words through n=5 (3,628,800 at n=5).
# Emit digest for every interval-compatible word, and exact count of tested
# incompatible words.  No numerical testing.
for n in range(2,6):
    E=list(it.combinations(range(n),2));good=bad=0
    for W in it.permutations(E):
        if interval_word_ok(n,W):
            assert wire_word(n,W)
            good+=1
            record("all_interval_compatible_words",[n,W])
        else:bad+=1
    assert good=={2:1,3:2,4:16,5:768}[n]
    record("all_pair_word_census",[n,good,bad])

# Random adjacent reversal words, literally move their outer edge through
# every insertion position; verify interval condition iff adjacent word.
for n in range(6,13):
    for trial in range(30):
        a=list(range(n-1,-1,-1));W=[]
        while True:
            p=[i for i in range(n-1) if a[i]>a[i+1]]
            if not p:break
            i=rng.choice(p);W.append((a[i+1],a[i]));a[i],a[i+1]=a[i+1],a[i]
        e=(0,n-1);V=[f for f in W if f!=e]
        for j in range(len(V)+1):
            U=V[:j]+[e]+V[j:]
            o=interval_word_ok(n,U);a=wire_word(n,U)
            assert o==a
            record("outer_edge_reinsertion_identity",[n,j,o])

def composition(n):
    if not n:yield ();return
    for i in range(1,n+1):
        for r in composition(n-i):yield (i,)+r
def merge_ops(runlens):
    res=[];p=runlens[0]
    for m in runlens[1:]:
        for j in range(m):
            for i in range(p+j-1,j-1,-1):res.append(("C",i,i+1,0))
        p+=m
    return res
def valid_run_perm(pi,runlens):
    p=0
    for r in runlens:
        if any(pi[i]>pi[i+1] for i in range(p,p+r-1)):return False
        p+=r
    return True
for n in range(2,7):
    for r in composition(n):
        ops=merge_ops(r)
        p=sum(a*b for i,a in enumerate(r) for b in r[i+1:])
        assert len(ops)==p
        rev=[];s=n
        for m in r:
            rev.extend(range(s-m,s));s-=m
        assert inversions(rev)==p
        assert run(rev,ops)[0]==list(range(n))
        record("stable_merge_reverse_blocks",[r,p,rev])
        for pi in it.permutations(range(n)):
            if not valid_run_perm(pi,r):continue
            ref,tr=run(pi,ops);assert ref==list(range(n))
            for l in range(n):
                for h in range(l,n):
                    actual,_=run(pi,ops,(l,h))
                    assert actual==list(range(l))+[x for x in pi if l<=x<=h]+list(range(h+1,n))
                    record("stable_merge_all_actual_collapses",[r,pi,l,h,actual])
result={"schema":1,"counts":counts,"stream_sha256":evidence.hexdigest()}
print(json.dumps(result,sort_keys=True,indent=2))
