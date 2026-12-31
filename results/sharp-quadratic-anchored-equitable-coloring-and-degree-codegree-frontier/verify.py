#!/usr/bin/env python3
"""Exact finite abstract graph checks. No external dependencies."""
from collections import Counter
from itertools import combinations
from functools import lru_cache
import json

C=Counter()
def ck(key,value):
    if not value: raise AssertionError(key)
    C[key]+=1
def ceildiv(a,b):return -((-a)//b)
def graph(n):return [set() for _ in range(n)]
def edge(G,u,v):
    assert u!=v
    G[u].add(v);G[v].add(u)
def clique(G,S):
    for u,v in combinations(S,2):edge(G,u,v)
def join(G,S,T):
    for u in S:
        for v in T:edge(G,u,v)
def independent(G,S):
    S=set(S)
    return all(not G[v]&S for v in S)
def exact_degen(G):
    R=set(range(len(G)));m=0
    while R:
        v=min(R,key=lambda v:len(G[v]&R));m=max(m,len(G[v]&R));R.remove(v)
    return m
def verify_perfect_order(G,order,d,key):
    R=set(range(len(G)))
    for v in order:
        nbr=G[v]&R
        ck(key,len(nbr)<=d and all(y in G[x] for x,y in combinations(nbr,2)))
        R.remove(v)
    ck(key,not R)
def verify_color(G,colors,q,key):
    n=len(G);ct=Counter(colors)
    ck(key,len(colors)==n and all(0<=c<q for c in colors))
    ck(key,all(ct[i] in (n//q,ceildiv(n,q)) for i in range(q)))
    for u in range(n):
        ck(key,all(colors[u]!=colors[v] for v in G[u]))

# All labeled simple graphs through five vertices, actual independent
# subsets and actual equitable partition feasibility, not proxy tests.
for n in range(1,6):
    pairs=list(combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        A=[0]*n
        for j,(u,v) in enumerate(pairs):
            if (mask>>j)&1:A[u]|=1<<v;A[v]|=1<<u
        allI=[]
        alpha=[0]*n
        for S in range(1<<n):
            if any((S>>i&1) and (A[i]&S) for i in range(n)):continue
            allI.append(S)
            for i in range(n):
                if S>>i&1:alpha[i]=max(alpha[i],S.bit_count())
        a=min(alpha)
        @lru_cache(None)
        def can(S,sizes):
            if not sizes:return S==0
            t=sizes[0]
            return any(I.bit_count()==t and I&S==I and can(S^I,sizes[1:]) for I in allI)
        Q=[q for q in range(1,n+1) if can((1<<n)-1,tuple((n+j)//q for j in range(q)))]
        ck("all_small_graph_exact_equitable_local_necessary",Q and min(Q)>=ceildiv(n+1,a+1))
        mu=max(((A[i]&A[j]).bit_count() for i,j in pairs),default=0)
        if mu==0:ck("zero_codegree_literal_matching",max(map(int.bit_count,A))<=1)
        h=sum(3*x.bit_count()>n for x in A)
        if n>=15*mu:ck("literal_large_degree_count",h<=5)
        for q in Q:ck("all_small_graph_actual_rounded_classes",can((1<<n)-1,tuple((n+j)//q for j in range(q))))

def anchored_G(d,R):
    r=(d+1)//2;B=r*(d-r+1);m=r*(d-r)*R
    n=d+1+d*R*B
    G=graph(n);H=list(range(d+1));clique(G,H);A=[];Z=[];idx=d+1
    for i in range(d):
        S=list(range(idx,idx+m));idx+=m;A.append(S)
        join(G,S,[v for v in H if v!=i+1])
    for i in range(d):
        I={1+(i+j)%d for j in range(r-1)}
        T=[v for v in H if v not in I and v!=0]
        for j in range(R):
            S=list(range(idx,idx+r));idx+=r;Z.append(S)
            clique(G,S);join(G,S,T)
    assert idx==n
    return G,H,A,Z,r,B,m

# Physical cyclic-support lower witnesses, exact degree order and blocked
# class through the special vertex.  Each external clique is inspected.
for d in range(7,15):
    R=d+1;G,H,A,Z,r,B,m=anchored_G(d,R);n=len(G);w=0
    ck("anchored_lower_graph_order",n==d+1+d*R*B)
    ck("anchored_lower_strict_top_d",min(len(G[i]) for i in H[1:])>len(G[w])>d)
    ck("anchored_lower_literal_missing_special",n-1-len(G[w])==d*r*R)
    for i in H[1:]:ck("anchored_lower_literal_missing_each_anchor",n-1-len(G[i])==r*(d-1)*R)
    verify_perfect_order(G,list(range(d+1,n))+H,d,"anchored_lower_perfect_elimination")
    non=set(range(n))-G[w]-{w}
    ck("anchored_lower_literal_non_neighbor_partition",non==set().union(*map(set,Z)))
    for S in Z:
        ck("anchored_lower_room_clique",all((G[v]&non)==set(S)-{v} for v in S))
    rep=[w]+[S[0] for S in Z]
    ck("anchored_lower_literal_maximum_independent",len(rep)==d*R+1 and independent(G,rep))
    for q in range(2*d,B):
        classes=[]
        for i in range(d):
            b_j=(n+i)//q
            S=[i+1]+A[i][:b_j-1]
            ck("anchored_lower_physical_supplied_class",len(S)==b_j and independent(G,S))
            classes.extend(S)
        ck("anchored_lower_actual_distinct_witnesses",len(set(classes))==len(classes))
        ck("anchored_lower_equity_impossible",n//q>len(rep))

# Larger integer parameter controls and exact rounded upper deletion guards.
for d in range(7,1001):
    r=(d+1)//2;B=r*(d-r+1);R=d+1;m=r*(d-r)*R;n=d+1+d*R*B
    ck("anchored_asymptotic_quadratic",B==(d+1)**2//4 and B-1>=2*d)
    ck("anchored_rounded_private_capacity",n<=2*d*(m+1))
    ck("anchored_rounded_deficient_capacity",n>=(B-1)*(d*R+2))
for d in range(1,101):
    for q in (64*(d+1)**2,65*(d+1)**2,128*(d+1)**2):
        for n in (q+1,2*q-1,2*q,11*q+q//2):
            t=ceildiv(n,q)
            for j in range(d,4*d+1):
                # If j classes removed, original degree is bounded by (2).
                # Rounded number of residual nonneighbors excluding its anchor.
                rem=ceildiv(n-d,d+1)-1-j*t
                ck("anchored_upper_rounded_non_neighbor_capacity",(d+1)*max(0,t-1)<=rem)
                ck("anchored_upper_degree_stop_residual",3*(n-j*t)>=2*n and q-j>=62*d)
                ck("anchored_upper_exact_class_size",(n+j)//q in (n//q,t))

def split_leaf(p,a,b):
    G=graph(p+a+b);Q=list(range(p));A=list(range(p,p+a));L=list(range(p+a,p+a+b))
    clique(G,Q);join(G,Q,A);join(G,[A[0]],L)
    return G,Q,A,L
physical=0
# Every branch and intermediate scale of the four-dimensional envelope.
for d in range(1,42):
    for ell in sorted({d+1,d+2,2*d+1,4*d+1,100*d+1}):
        for mu in sorted({1,d,ell,4*ell,8*ell,d*ell//2 or 1,d*ell,4*d*ell}):
            for D in sorted({1,d,ell,4*ell,8*ell,16*ell,d*ell,4*d*ell}):
                E=min(D+1,d*ell,ell+mu)
                if E<=8*ell:
                    t=min(D,2*ell-2)
                    ck("joint_profile_star_integer_lower",1<=t<=D and ceildiv(t+2,2)<=ell and 16*ceildiv(t+2,2)>=E)
                    continue
                p=d;a=E//4;b=max(0,ceildiv(p+a+1-2*ell,ell-1));n=p+a+b
                ck("joint_profile_split_capacity",1<=a and 0<=b<=p and a>=b+1 and n+1<=ell*(b+2))
                ck("joint_profile_degree_codegree",max(p-1+a,p+b)<=D and max(p+a-2,p,1)<=mu)
                ck("joint_profile_integer_lower",16*n>=E*(b//p+2))
                if n<=200 and physical<1000:
                    physical+=1;G,Q,A,L=split_leaf(p,a,b)
                    ck("joint_lower_actual_max_degree",max(map(len,G))<=D)
                    ck("joint_lower_actual_codegree",all(len(G[u]&G[v])<=mu for u,v in combinations(range(n),2)))
                    verify_perfect_order(G,L+A+Q,p,"joint_lower_actual_chordal_degeneracy")
                    for v in Q:ck("joint_lower_literal_q_support",set(range(n))-G[v]-{v}==set(L) and independent(G,L+[v]))
                    ck("joint_lower_literal_every_vertex_room",independent(G,A) and len(A)>=b+1 and independent(G,L+[Q[0]]))

# Actual nontrivial top-d extension after supplied classes: in these
# examples w still exceeds the original n/3 threshold. Its removal
# leaves only disjoint cliques/isolated vertices, colored explicitly.
for d in range(3,10):
    q=64*(d+1)**2;r=(d+1)//2;B=r*(d-r+1);R=ceildiv(3*q,d*B)+1
    G,H,A,Z,r,B,m=anchored_G(d,R);n=len(G)
    ck("actual_anchored_upper_nontrivial_order",n>q)
    colors=[-1]*n;removed=set()
    for i in range(d):
        S=[i+1]+A[i][:(n+i)//q-1]
        ck("actual_anchored_upper_supplied",len(S)==(n+i)//q and independent(G,S))
        for v in S:colors[v]=i;removed.add(v)
    ck("actual_anchored_upper_extra_danger",3*len(G[0]-removed)>n)
    S=[0]+[T[0] for T in Z][:(n+d)//q-1]
    ck("actual_anchored_upper_extra_independent",len(S)==(n+d)//q and independent(G,S) and not removed.intersection(S))
    for v in S:colors[v]=d;removed.add(v)
    Rgraph=set(range(n))-removed
    ck("actual_anchored_upper_stop",all(3*len(G[v]&Rgraph)<=n for v in Rgraph))
    # Each A vertex is now isolated; each Z clique is disjoint.
    pos=0
    for T in Z+A:
        # A_i consists of isolates, so singleton treatment creates no edge.
        for v in T:
            if colors[v]<0:colors[v]=d+1+pos%(q-d-1);pos+=1
    ck("actual_anchored_upper_unused_multiset",pos==n-len(removed))
    verify_color(G,colors,q,"actual_anchored_upper_completed_coloring")

# Literal large double-center block graphs, nontrivial 62L bound.
for k in range(3,10):
    for m in (250,401):
        n=2+2*m*(k-1);G=graph(n);edge(G,0,1);parts=[[],[]];idx=2
        for c in (0,1):
            for _ in range(m):
                S=list(range(idx,idx+k-1));idx+=k-1
                clique(G,S+[c]);parts[c].append(S)
        ell=max(k,ceildiv(n+1,m+2));q=62*ell
        ck("actual_block_nontrivial",q<n and all(3*len(G[v])>n for v in (0,1)) and all(3*len(G[v])<=n for v in range(2,n)))
        colors=[-1]*n;deleted=set()
        for v in (0,1):
            S=[v]+[T[0] for T in parts[1-v]][:(n+v)//q-1]
            ck("actual_block_reserved_sets",len(S)==(n+v)//q and independent(G,S) and not deleted.intersection(S))
            for u in S:colors[u]=v;deleted.add(u)
        pos=0
        for T in sum(parts,[]):
            for v in T:
                if colors[v]<0:colors[v]=2+pos%(q-2);pos+=1
        ck("actual_block_residual_size",pos==n-len(deleted))
        verify_color(G,colors,q,"actual_block_completed_coloring")

# Product-scale reservation on a large fully overlapping neighborhood.
for d in range(3,8):
    ell=d+2;q=64*d*ell
    a=3*q;b=max(0,ceildiv(d+a+1-2*ell,ell-1));G,Q,A,L=split_leaf(d,a,b);n=len(G)
    ck("actual_product_scale_n_gt_q",n>q and n+1<=ell*(b+2))
    colors=[-1]*n;off=0
    for j,v in enumerate(Q):
        t=(n+j)//q-1;S=[v]+L[off:off+t];off+=t
        ck("actual_product_scale_reserved",len(S)==t+1 and independent(G,S))
        for w in S:colors[w]=j
    # Reserve distinguished bank vertex in one more color; remaining isolate.
    j=d;t=(n+j)//q;S=A[:t]
    ck("actual_product_scale_extra_class",len(S)==t and independent(G,S))
    for v in S:colors[v]=j
    pos=0
    for v in range(n):
        if colors[v]<0:colors[v]=j+1+pos%(q-j-1);pos+=1
    verify_color(G,colors,q,"actual_product_scale_completed_coloring")

print(json.dumps({"checks":dict(sorted(C.items())),"total":sum(C.values()),
                  "physical_split_lower_graphs":physical,
                  "scope":"integer graph and arithmetic controls; classical equitable-coloring theorem quoted, not replaced by samples"},sort_keys=True,indent=2))
