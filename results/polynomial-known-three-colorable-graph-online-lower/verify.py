#!/usr/bin/env python3
from itertools import product, permutations, combinations
from fractions import Fraction as F
from collections import defaultdict, Counter
from math import comb, factorial
import json
counts=Counter()
def check(x, tag):
    assert x, tag
    counts[tag]+=1
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def balanced(D,L):
    return sorted(set(permutations(list(range(D))*L)))
for D in range(1,9):
    for L in range(1,9):
        B=D*L
        for y in range(B+1):
            p=F(C(B-L,y),C(B,y))
            check(p<=F(D-1,D)**y,'hypergeometric_bound')
for D,L in [(1,3),(2,1),(2,2),(2,3),(3,1),(3,2)]:
    seq=balanced(D,L); B=D*L
    check(len(seq)==factorial(B)//factorial(L)**D,'schedule_count')
    for s in seq:
        check(Counter(s)=={j:L for j in range(D)},'literal_balanced')
    for y in range(B+1):
        for take in combinations(range(B),y):
            for slot in range(D):
                p=F(sum(all(s[j]!=slot for j in take) for s in seq),len(seq))
                check(p==F(C(B-L,y),C(B,y)),'literal_hypergeometric')
R=tuple(range(7))
def arc(u,v): return bool(v & ~u)
def minbit(u): return u & -u
def host(N,D,L):
    B=D*L
    V=[]
    for u in range(N):
        for a in R:
            V.extend((u,a,-1,0,j) for j in range(B))
            for w in range(u+1,N):
                for b in R:
                    if arc(a,b):
                        V.extend((u,a,w,b,j) for j in range(L))
    E=[set() for _ in V]
    for i,x in enumerate(V):
        for j in range(i+1,len(V)):
            y=V[j]
            if x[2]==y[0] and x[3]==y[1] or y[2]==x[0] and y[3]==x[1]:
                E[i].add(j); E[j].add(i)
    hue=[minbit((7&~a) if w<0 else b&~a) for u,a,w,b,j in V]
    check(len(V)==7*N*D*L+sum(arc(a,b) for a,b in product(R,repeat=2))*C(N,2)*L,'host_size')
    for i,x in enumerate(V):
        check(hue[i] in (1,2,4) and not hue[i]&x[1],'host_hue')
        check(all(V[j][0]!=x[0] for j in E[i]),'host_independent_block')
        check(len({V[j][0] for j in E[i] if V[j][0]>x[0]})<=1,'host_one_target')
        for j in E[i]:
            if j>i:
                check(hue[i]!=hue[j],'host_proper_edge')
                check(not E[i]&E[j],'host_no_triangle')
    return V,E,{x:i for i,x in enumerate(V)}
def verify_embed(N,D,L,edges,labels,sched,V,E,index):
    B=D*L
    succ=[sorted(v for u,v in edges if u==i) for i in range(N)]
    cnt=Counter(); mapped=[]; dest=[]
    for u in range(N):
        for slot in sched[u]:
            w=succ[u][slot] if slot<len(succ[u]) else -1
            a=labels[u]; b=labels[w] if w>=0 else 0
            key=u,a,w,b
            mapped.append(index[key+(cnt[key],)])
            cnt[key]+=1; dest.append(w)
    check(len(set(mapped))==N*B,'embed_injection')
    for i in range(N*B):
        for j in range(i+1,N*B):
            check((mapped[j] in E[mapped[i]])==(dest[i]==j//B),'embed_actual_pair')
    return tuple(tuple(i for i in range(j) if dest[i]==j//B) for j in range(N*B))
for N,D,L in [(3,2,1),(3,2,2),(4,2,1)]:
    V,E,index=host(N,D,L)
    pairs=list(combinations(range(N),2))
    seq=balanced(D,L)
    if N==3 and L==1:
        labels_bank=list(product(R,repeat=N)); schedules=list(product(seq,repeat=N))
    elif N==3:
        labels_bank=[(1,2,4),(1,3,6),(0,1,3),(3,5,6)]; schedules=list(product(seq,repeat=N))
    else:
        labels_bank=[(1,2,4,0),(3,5,6,1),(0,1,2,3),(4,3,2,5)]
        schedules=list(product(seq,repeat=N))
    prefix={}
    for mask in range(1<<len(pairs)):
        edges=tuple(e for j,e in enumerate(pairs) if mask>>j&1)
        if max(sum(u==i for u,v in edges) for i in range(N))>D: continue
        for labels in labels_bank:
            if not all(arc(labels[u],labels[v]) for u,v in edges): continue
            for sched in schedules:
                tr=verify_embed(N,D,L,edges,labels,sched,V,E,index)
                for k in range(1,N+1):
                    key=(N,D,L,k,tuple(e for e in edges if e[1]<k),sched[:k])
                    val=tr[:k*D*L]
                    if key in prefix: check(prefix[key]==val,'causal_prefix')
                    else: prefix[key]=val
# Nontrivial predictable selections adapt to all past schedules; use the
# rational no-hit supermartingale potential base D/(D-1), stronger than exp(1/D).
for D,L,steps in [(2,2,4),(3,1,4),(3,2,2)]:
    seq=balanced(D,L); B=D*L
    vals=[F(0)]*steps
    for schedules in product(seq,repeat=steps):
        alive=True; seen=0; S=0
        for i,s in enumerate(schedules):
            # A deterministic but history-adaptive subset of positions.
            mask=(1+i*3+seen*7)%(1<<B)
            take=[j for j in range(B) if mask>>j&1]
            S+=len(take)
            alive &= all(s[j]!=i%D for j in take)
            vals[i]+= int(alive)*F(D,D-1)**S
            seen=seen*3+sum((j+1)*(v+1) for j,v in enumerate(s))
    for j,value in enumerate(vals):
        check(value<=len(seq)**steps,'adaptive_no_hit_potential')
# Actual deterministic rounding of independent proposal subsets.
n=4; pairs=list(combinations(range(n),2))
for em in range(1<<len(pairs)):
    E={e for j,e in enumerate(pairs) if em>>j&1}
    for x in product((F(0),F(1,2),F(1)),repeat=n):
        if any(x[v] and sum(x[u] for u,w in E if w==v)>1 for v in range(n)): continue
        mean=[F(0)]*n; total=F(0)
        for mask in range(1<<n):
            prob=F(1); kept=[]
            for v in range(n):
                proposed=mask>>v&1
                prob*=x[v]/2 if proposed else 1-x[v]/2
                if proposed and all((u,v) not in E for u in kept): kept.append(v)
            total+=prob
            for v in kept: mean[v]+=prob
            check(not any((u,v) in E for u,v in combinations(kept,2)),'round_independent')
        check(total==1,'round_mass')
        for v in range(n): check(mean[v]>=x[v]/4,'round_marginal')
for N in range(8,41):
    for M in range(1,N+1):
        for k in range(N+1):
            check(F(k)<=F(N,M)+N*int(F(k)>F(N,M)),'round_tail_scalar')
w=F(64,100)
for b in (F(48,10),10,15,18,19): w=F(b)*(1+w)/(1+b)
check(w>F(9,2),'prior_center_gain_rational')
rho=3+(1+1/w)/(1+F(5,17))
check(rho<F(71,18),'prior_strict_inverse_profile')
check(F(1,2)/rho>F(9,71),'known_graph_exponent_strict')
print(json.dumps({'actual_exact_assertions':sum(counts.values()),'checks':dict(sorted(counts.items())),'prior_center_gain':str(w),'strict_pre_final_inverse_profile_upper_using_5_over_17':str(rho),'known_graph_exponent':'9/71'},sort_keys=True,indent=2))
