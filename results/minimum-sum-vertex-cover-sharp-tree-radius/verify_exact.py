"""Standalone exact integer controls for the radius threshold theorem."""
from collections import Counter
import itertools as it
import json
import random

rng = random.Random(202612291857)
checks = Counter()
def ck(key, truth):
    assert truth, key
    checks[key] += 1

def histogram(counts):
    c = Counter(x for x in counts if x)
    if not c:
        return [0]
    h = [0] * (max(c)+1)
    for i in range(len(h)-1, 0, -1):
        h[i] = c[i] + (h[i+1] if i+1<len(h) else 0)
    return h

def F(d):
    return sum(i*a for i,a in enumerate(sorted((x for x in d if x),reverse=True),1))

def cost(edges, order):
    pos = [0]*len(order)
    for i,v in enumerate(order,1):
        pos[v] = i
    return sum(min(pos[u],pos[v]) for u,v in edges)

def given(n, edges, own):
    d=[0]*n
    for (a,b),c in zip(edges,own):
        ck("physical_edge_assignment", c==a or c==b)
        d[c]+=1
    return d

def sorted_cost(edges,d):
    return cost(edges,sorted(range(len(d)),key=lambda i:(-d[i],i)))

def check_h(d):
    h=histogram(d)
    ck("histogram_identity", F(d)==sum(a*(a+1)//2 for a in h))
    return h

def adjacency(n,edges):
    adj=[[] for _ in range(n)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    return adj

def distances(adj,s):
    d={s:0}; q=[s]
    for v in q:
        for w in adj[v]:
            if w not in d:
                d[w]=d[v]+1
                q.append(w)
    return d

def prufer(code):
    n=len(code)+2; deg=[1]*n
    for v in code: deg[v]+=1
    e=[]
    for v in code:
        u=deg.index(1)
        e.append((u,v))
        deg[u]-=1;deg[v]-=1
    u,v=[i for i in range(n) if deg[i]==1]
    return e+[(u,v)]

def radius_two(n,edges,z):
    adj=adjacency(n,edges)
    spokes=sorted((len(adj[v])-1,v) for v in adj[z])
    d=[0]*n
    for a,v in spokes: d[v]=a+1
    h=histogram(d)+[0]*(n+1)
    # Initial center count zero. Scan actual prefix assignments, updating F locally.
    value=sum(a*(a+1)//2 for a in h)
    best=(value,0)
    for r,(a,v) in enumerate(spokes,1):
        if r!=a+1:
            value+=h[r]+1-h[a+1]
            h[r]+=1;h[a+1]-=1
        d[z]+=1;d[v]-=1
        ck("radius_two_histogram_scan", value==F(d))
        best=min(best,(value,r))
    d=[0]*n
    d[z]=best[1]
    for i,(a,v) in enumerate(spokes):
        d[v]=a+int(i>=best[1])
    own=[]
    for u,v in edges:
        if u==z or v==z:
            w=v if u==z else u
            own.append(z if any(w==s for a,s in spokes[:best[1]]) else w)
        else:
            own.append(u if u in adj[z] else v)
    dd=given(n,edges,own)
    ck("radius_two_literal_assign", dd==d and sorted_cost(edges,d)==best[0])
    return best[0]

def small_trees():
    ck("singleton",radius_two(1,[],0)==0)
    all_cases=[]
    for n in range(2,6):
        all_cases.extend((n,prufer(c)) for c in it.product(range(n),repeat=n-2))
    for n in (6,7):
        all_cases.extend((n,prufer([rng.randrange(n) for _ in range(n-2)])) for _ in range(40))
    for n,edges in all_cases:
        opt=min(cost(edges,p) for p in it.permutations(range(n)))
        best=10**30
        for bits in it.product((0,1),repeat=len(edges)):
            own=[e[b] for e,b in zip(edges,bits)]
            d=given(n,edges,own)
            check_h(d)
            f=F(d);best=min(best,f)
            ck("sorted_order_upper", sorted_cost(edges,d)<=f)
        ck("exact_tree_permutation_vs_assignment", opt==best)
        adj=adjacency(n,edges)
        for z in range(n):
            if max(distances(adj,z).values())<=2:
                ck("radius_two_brute_optimum",radius_two(n,edges,z)==opt)

def transfer_and_toy():
    for _ in range(1200):
        a,b=rng.randrange(1,10),rng.randrange(10)
        r=[rng.randrange(15) for _ in range(rng.randrange(20))]
        before=[a,b]+r;after=[a-1,b+1]+r
        diff=F(after)-F(before)
        ck("transfer_sign", (diff<0 if b>=a else diff==0 if b==a-1 else diff>0))
        if b>=a:
            h=histogram(before)+[0]*12
            ck("transfer_exact", diff==h[b+1]+1-h[a])
    for _ in range(850):
        b=rng.randrange(5);k=rng.randrange(1,8)
        if _%2==0:
            a=[rng.randrange(5)]
            for j in range(k-1):a.append(a[-1]+rng.randrange(2))
        else:
            a=sorted(rng.randrange(9) for j in range(k))
        outside=[rng.randrange(20) for j in range(rng.randrange(20))]
        # Physical star of stars, plus arbitrary fixed independent count profile.
        e=[];n=1;sp=[]
        for j in range(b): e.append((0,n));n+=1
        for val in a:
            v=n;n+=1;sp.append((len(e),v));e.append((0,v))
            for j in range(val):e.append((v,n));n+=1
        own0=[u if u==0 and i not in {j for j,v in sp} else (v if u==0 else u)
              for i,(u,v) in enumerate(e)]
        prefix=[]
        for r in range(k+1):
            own=own0[:]
            for i,v in sp[:r]: own[i]=0
            cnt=given(n,e,own)
            prefix.append(F(cnt+outside))
        for bits in it.product((0,1),repeat=k):
            own=own0[:]
            for (i,v),x in zip(sp,bits):
                if x:own[i]=0
            f=F(given(n,e,own)+outside)
            ck("toy_fixed_r_physical_prefix", prefix[sum(bits)]<=f)
            if all(a[i+1]-a[i]<=1 for i in range(k-1)):
                ck("toy_binary_physical_endpoint",min(prefix[0],prefix[-1])<=f)
        # When all gaps <=1, no strictly decreasing step precedes a later increase.
        if all(a[i+1]-a[i]<=1 for i in range(k-1)):
            changes=[y-x for x,y in zip(prefix,prefix[1:])]
            ck("binary_peak_guard",not any(x<0 and y>0 for i,x in enumerate(changes) for y in changes[i+1:]))

def make_tree(S):
    m=len(S);q=m//3;b=2;k=2*m+6
    U=range(1,m+1)
    P=(1,2,3,k-2,k-1,k)
    def pair(e):
        j=3+e
        return (j,k+1-j)
    E=[];own=[];pend=[];con=[];banks=[];n=1
    def new():
        nonlocal n
        i=n;n+=1;return i
    def edge(u,v,ass):
        i=len(E);E.append((u,v));own.append(ass);return i
    def leaves(p,l):
        for _ in range(l):
            i=edge(p,new(),p);pend.append(i)
    for s in S:
        c=new();con.append(edge(0,c,0));leaves(c,b);sp=[]
        labels=list(range(4,k-2))+[j for e in s for j in pair(e)]
        ck("literal_spoke_bank_size",len(labels)==k)
        for j in sorted(labels):
            v=new();i=edge(c,v,v);leaves(v,b+j-1);sp.append((i,v))
        banks.append((c,sp))
    for j in P:
        for _ in range(q+1):
            c=new();con.append(edge(0,c,0));leaves(c,b+j)
    leaves(0,b+k+2)
    adj=adjacency(n,E)
    dist=distances(adj,0)
    ck("actual_tree_size_connectivity",len(E)==n-1 and len(dist)==n and len(set(tuple(sorted(e)) for e in E))==len(E))
    ck("literal_radius_three",max(dist.values())==3)
    ck("small_connector_degree",all(len(adj[E[i][1]])<=b+k+1 for i in con))
    return n,E,own,pend,con,banks

def random_case(q,want):
    U=list(range(1,3*q+1))
    for _ in range(50000):
        a=U*3;rng.shuffle(a)
        S=[tuple(sorted(a[i:i+3])) for i in range(0,len(a),3)]
        if any(len(set(s))<3 for s in S) or len(set(S))<len(S):continue
        yes=any(len(set(it.chain.from_iterable(A)))==3*q for A in it.combinations(S,q))
        if yes==want:return tuple(S)
    raise RuntimeError("no test set generated")

def rx_tree(S,expected):
    m=len(S);q=m//3;b=2;k=2*m+6;U=range(1,m+1)
    P={1,2,3,k-2,k-1,k}
    ck("literal_rx3c_input",len(S)==3*q and all(len(set(s))==3 for s in S) and all(sum(e in s for s in S)==3 for e in U))
    n,E,own0,pend,con,banks=make_tree(S)
    d0=given(n,E,own0);h0=check_h(d0);f0=F(d0);B=f0-3*q*q-3*q
    C=Counter(d0)
    for j in range(1,k+1):
        ck("mirror_exact_baseline",C[b+j]==(q+1 if j in P else m+3))
        ck("mirror_suffix_identity",h0[b+j]+h0[b+k+1-j]==2+sum(C[b+i] for i in range(1,k+1))+C[b+j])
    best=10**100;best_actual=10**100
    for bits in it.product((0,1),repeat=m):
        own=own0[:]
        for x,(c,sp) in zip(bits,banks):
            if x:
                for i,v in sp:own[i]=c
        d=given(n,E,own);h=check_h(d)
        t=sum(bits);ce=Counter(e for x,s in zip(bits,S) if x for e in s)
        f=F(d);pred=B+3*(t-q)**2+sum((ce[e]-1)**2 for e in U)
        ck("actual_full_tree_binary_square_equation", f==pred)
        for level in range(1,len(h0)):
            j=level-b
            el=(min(j,k+1-j)-3)
            de=t if j in P else (-ce[el] if 4<=j<=k-3 else 0)
            ck("physical_histogram_delta_all_levels",h[level]-h0[level]==de)
        a=sorted_cost(E,d)
        ck("actual_full_tree_sorted_order_debit",a<=f)
        best=min(best,f);best_actual=min(best_actual,a)
    ck("full_tree_exact_threshold", (best==B)==expected and best==best_actual and (expected or best>=B+1))
    # Start with fully arbitrary actual assignments and normalize.
    for _ in range(24):
        own=[e[rng.randrange(2)] for e in E]
        old=F(given(n,E,own))
        for i in pend:own[i]=own0[i]
        f=F(given(n,E,own));ck("normalization_private_leaves",f<=old);old=f
        for i in con:own[i]=0
        f=F(given(n,E,own));ck("normalization_root_connectors",f<=old);old=f
        for c,sp in banks:
            r=sum(own[i]==c for i,v in sp)
            for j,(i,v) in enumerate(sp):own[i]=c if j<r else v
            f=F(given(n,E,own));ck("normalization_prefix",f<=old);old=f
            for i,v in sp:own[i]=v
            f0=F(given(n,E,own))
            for i,v in sp:own[i]=c
            f1=F(given(n,E,own))
            if f0<=f1:
                for i,v in sp:own[i]=v
            f=F(given(n,E,own))
            ck("normalization_binary_endpoint", f==min(f0,f1) and f<=old);old=f
        ck("arbitrary_assignment_bound",old>=best)
    return {"sets":[list(s) for s in S],"vertices":n,"edges":len(E),"threshold":B,"optimum":best,"yes":expected}

small_trees()
transfer_and_toy()
cases=[
    (((1,2,3),)*3,True),
    (((1,2,3),(1,2,4),(1,2,5),(3,4,6),(3,5,6),(4,5,6)),True),
    (((1,2,3),(1,2,4),(1,5,6),(2,5,6),(3,4,5),(3,4,6)),False),
    (random_case(3,True),True),
    (random_case(3,False),False)
]
results=[rx_tree(S,x) for S,x in cases]
print(json.dumps({"checks":dict(sorted(checks.items())),"total_exact":sum(checks.values()),"full_instances":results},sort_keys=True,indent=2))
