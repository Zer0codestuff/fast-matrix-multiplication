#!/usr/bin/env python3
from collections import Counter, deque
from itertools import combinations, product
from math import isqrt
from random import Random
import json

rng=Random(513906)
cnt=Counter()
def check(condition,key,n=1):
    assert condition,key
    cnt[key]+=n

def subsets(xs):
    xs=tuple(sorted(xs))
    return [frozenset(s) for k in range(len(xs)+1) for s in combinations(xs,k)]

def cut(E,x):
    return sum((u in x)!=(v in x) for u,v in E)

def gain(E,x,S):
    return cut(E,x^S)-cut(E,x)

def cross(E,S,T):
    return sum((u in S and v in T) or (v in S and u in T) for u,v in E)

def minima(E,x,region,p,q):
    ss=subsets(region)
    g={s:gain(E,x,s) for s in ss}
    out=[]
    for s in ss[1:]:
        if q*g[s]>=p*len(s) and not any(t<s for t in out):
            out.append(s)
    return out,g

def distances(n,E,u):
    adj=[[] for _ in range(n)]
    for a,b in E:
        adj[a].append(b);adj[b].append(a)
    d={u:0};todo=deque([u])
    while todo:
        a=todo.popleft()
        for b in adj[a]:
            if b not in d:
                d[b]=d[a]+1;todo.append(b)
    return d,max(map(len,adj),default=0)

def replay(n,E,x0,trace,p,q):
    # Every trace entry is (flip, actual threshold numerator, denominator).
    orig=[x0];F=0
    for A,a,b in trace:
        x=orig[-1]; g=gain(E,x,A)
        check(b*g>=a*len(A) and a*q>=p*b,"actual_density")
        check(all(b*gain(E,x,T)<a*len(T) for T in subsets(A)[1:-1]),"actual_minimality")
        orig.append(x^A);F+=len(A)
    check(p*F<=q*len(E),"total_flips")
    touched=set().union(*(A for A,_,_ in trace))
    for v in sorted(touched):
        d,Delta=distances(n,E,v)
        for r in range(1,max(d.values())+2):
            B=frozenset(u for u,h in d.items() if h<=r)
            a1=sum(h==r+1 for h in d.values()); cap=min(Delta,a1)
            y=x0;fr=Fr=0
            for i,(A,a,b) in enumerate(trace):
                S=A&B;T=A-B
                c=cross(E,S,T);c_ext=cross(E,S,set(range(n))-B)
                gx=gain(E,orig[i],S);gy=gain(E,y,S)
                check(b*gx>=a*len(S)-2*b*c,"chronological_fragment")
                check(gy>=gx-2*c_ext,"replay_boundary")
                y=y^S;fr+=sum(d[u]==r for u in S);Fr+=len(S)
                check(y&B==orig[i+1]&B,"interior_label_equality",len(B))
            g=gain(E,x0,y^x0)
            check(q*g>=p*Fr-4*q*cap*fr,"replay_aggregate")
            check(Fr>=1 and len(y^x0)<=Fr and y^x0<=B,"parity_support")
            # epsilon=1/16, base b>=1/4.
            if 64*cap*fr<=Fr:
                check(y!=x0 and 16*q*g>=(16*p-q)*len(y^x0),"quiet_radius_witness")
    return orig[-1]

def full_trace(n,E,x,thresholds):
    trace=[];V=frozenset(range(n));x0=x
    for p,q in thresholds:
        while True:
            out,_=minima(E,x,V,p,q)
            if not out:break
            A=rng.choice(out)
            if len(A)>1:cnt["multi_vertex_actions"]+=1
            trace.append((A,p,q));x=x^A
        check(not minima(E,x,V,p,q)[0],"maximality")
    return trace,x

# Exhaustive graphs, labelings and inclusion-minimal flips.
for n in range(1,5):
    V=tuple(range(n));P=tuple(combinations(V,2))
    for edges in subsets(P):  # generic set enumeration; tuples sort lexicographically
        E=tuple(sorted(edges));cnt["graphs_exhaustive"]+=1
        for x in subsets(V):
            for p,q in ((1,4),(1,2),(3,4),(1,1)):
                out,g=minima(E,x,V,p,q)
                for A in out:
                    cnt["minimal_actions_exhaustive"]+=1
                    for S in subsets(A):
                        T=A-S;c=cross(E,S,T)
                        signed=sum((1 if (u in x)==(v in x) else -1) for u,v in E if (u in S and v in T) or (u in T and v in S))
                        check(g[S]+g[T]-g[A]==2*signed,"cut_identity")
                        check(q*g[S]>=p*len(S)-2*q*c,"fragment_exhaustive")
# Exact explicit domain-wall multi-flip.
E=((0,1),(1,2),(2,3));x=frozenset((2,3));A=frozenset((1,2))
check(A in minima(E,x,range(4),1,1)[0],"domain_wall")
replay(4,E,x,[(A,1,1)],1,1)

# Random graph traces with varying thresholds, including disconnected graphs.
for case in range(160):
    n=rng.randrange(3,10)
    denom=rng.randrange(2,8);num=rng.randrange(1,denom)
    E=tuple((u,v) for u,v in combinations(range(n),2) if rng.randrange(denom)<num)
    x=frozenset(u for u in range(n) if rng.randrange(2))
    tr,last=full_trace(n,E,x,((1,4),(1,2),(3,4)))
    res=replay(n,E,x,tr,1,4)
    check(res==last,"full_trace_final")
    check(all(gain(E,last,frozenset((v,)))<=0 for v in range(n)),"full_trace_stability")

# Separated two-region phases: literal ambient edge gains and parallel composition.
for case in range(160):
    n=rng.randrange(5,10)
    # Edges only within or between each side and a central halo.
    left=frozenset(range(0,n//2));right=frozenset(range(n//2+1,n))
    E=tuple((u,v) for u,v in combinations(range(n),2) if not ((u in left and v in right) or (u in right and v in left)) and rng.randrange(2))
    x0=frozenset(u for u in range(n) if rng.randrange(2));x=x0
    local=[]
    for Q in (left,right):
        y=x0;tr=[]
        while True:
            out,_=minima(E,y,Q,1,4)
            if not out:break
            A=rng.choice(out);tr.append((A,1,4));y=y^A
        local.append((tr,y))
    for tr,y in local:
        for A,p,q in tr:
            check(A in minima(E,x,A,p,q)[0],"parallel_serial_ambient_minimality")
            x=x^A
    check(x==((local[0][1]&left)|(local[1][1]&right)|(x0-left-right)),"parallel_serial_labels")
    check(not minima(E,x,left,1,4)[0] and not minima(E,x,right,1,4)[0],"parallel_maximality")
    # Later global cleanup and post-phase certificate replay from the actual earlier state.
    later,last=full_trace(n,E,x,((1,2),))
    replay(n,E,x,later,1,2)
    check(all(gain(E,last,frozenset((v,)))<=0 for v in range(n)),"phase_final_stability")

# Exact guard checks for the two branch radius, independent of graph enumeration.
# Tighter synthetic integer D bounds are still sufficient: F<=M and log F < D.
for case in range(2500):
    n=rng.randrange(2,5000);Delta=rng.randrange(1,n);K=rng.randrange(1,8)
    M=2*n*(n-1);D=1+M.bit_length()
    R=min(1+32*K*D*Delta,1+isqrt(32*K*D*n))
    check(R>32*K*D*Delta or R*R>32*K*D*n,"strict_radius")
    # A finite connected BFS layer profile; f counts repeated vertex flips.
    a=[1];remain=n-1
    while remain and len(a)<min(R+2,300):
        w=rng.randrange(1,min(remain,max(1,2*Delta))+1)
        a.append(w);remain-=w
    F0=rng.randrange(1,4);f=[F0]
    budget=M-F0
    for w in a[1:]:
        j=rng.randrange(0,min(budget,4*w)+1);budget-=j;f.append(j)
    # Empty terminal shell is literal if this chosen profile covers all vertices;
    # if not, extend with an unused shell to give an admissible finite profile.
    if remain:a.append(remain);f.append(0)
    a.append(0);f.append(0)
    F=F0;quiet=False
    for r in range(1,min(R,len(f)-1)+1):
        F+=f[r]
        dr=min(Delta,a[r+1] if r+1<len(a) else 0)
        if 32*K*dr*f[r]<=F:
            quiet=True;break
    check(quiet,"integer_quiet_shell")


# General edge potentials with three local strategies and asymmetric integer tables.
def general_P(E,tables,x):
    return sum(T[3*x[u]+x[v]] for (u,v),T in zip(E,tables))
def general_apply(x,y,S):
    return tuple(y[u] if u in S else x[u] for u in range(len(x)))
def support(x,y):
    return frozenset(u for u in range(len(x)) if x[u]!=y[u])
def general_min(E,T,x,p,q):
    hold=general_P(E,T,x);cand=[]
    for y in product(range(3),repeat=len(x)):
        A=support(x,y)
        if A and q*(general_P(E,T,y)-hold)>=p*len(A):
            cand.append((A,y))
    cand.sort(key=lambda t:(len(t[0]),t[1]))
    out=[]
    for A,y in cand:
        if not any(B<A for B,_ in out):
            out.append((A,y))
    return out

for case in range(90):
    n=rng.randrange(2,7);W=rng.randrange(1,8)
    E=tuple((u,v) for u,v in combinations(range(n),2) if rng.randrange(3))
    T=[tuple(rng.randrange(W+1) for _ in range(9)) for _ in E]
    x0=tuple(rng.randrange(3) for _ in range(n));x=x0
    trace=[]
    for p,q in ((1,4),(1,2)):
        while True:
            out=general_min(E,T,x,p,q)
            if not out:break
            A,y=rng.choice(out)
            if len(A)>1:cnt["general_multi_vertex_actions"]+=1
            hold=general_P(E,T,x)
            for S in subsets(A):
                z=general_apply(x,y,S)
                check(q*(general_P(E,T,z)-hold)>=p*len(S)-2*q*W*cross(E,S,A-S),"general_fragment")
            trace.append((A,x,y,p,q));x=y
        check(not general_min(E,T,x,p,q),"general_maximality")
    F=sum(len(A) for A,*_ in trace)
    check(F<=4*W*len(E),"general_total_flips")
    touched=set().union(*(A for A,*_ in trace))
    for root in sorted(touched):
        dist,Delta=distances(n,E,root)
        for r in range(1,max(dist.values())+2):
            B=frozenset(v for v,h in dist.items() if h<=r)
            dr=min(Delta,sum(h==r+1 for h in dist.values()))
            y=x0;fr=Fr=0
            for A,old,new,p,q in trace:
                S=A&B;z=general_apply(y,new,S)
                old_target=general_apply(old,new,S)
                g=general_P(E,T,z)-general_P(E,T,y)
                g0=general_P(E,T,old_target)-general_P(E,T,old)
                check(g>=g0-2*W*cross(E,S,set(range(n))-B),"general_replay_boundary")
                fr+=sum(dist[v]==r for v in S);Fr+=len(S);y=z
                check(all(y[v]==new[v] for v in B),"general_inside_labels",len(B))
            g=general_P(E,T,y)-general_P(E,T,x0);C=support(x0,y)
            check(4*g>=Fr-16*W*dr*fr and C<=B and len(C)<=Fr,"general_replay_aggregate")
            if 64*W*dr*fr<=Fr:
                check(C and 16*g>=3*len(C),"general_quiet_witness")
    for v in range(n):
        for label in range(3):
            y=tuple(label if u==v else x[u] for u in range(n))
            check(general_P(E,T,y)<=general_P(E,T,x),"general_final_stability")
print(json.dumps({"checks":dict(sorted(cnt.items())),"total_checks":sum(cnt.values())},sort_keys=True,indent=2))
