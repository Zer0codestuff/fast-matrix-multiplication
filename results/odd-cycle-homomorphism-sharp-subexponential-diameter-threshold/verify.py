#!/usr/bin/env python3
"""Exact reproducibility controls for bounded-diameter odd-cycle Hom."""
from collections import Counter, deque
from itertools import product, combinations
import json, random

C=Counter()


def circ(a,b,q):
    z=(a-b)%q
    return min(z,q-z)


def walk_controls():
    for k in range(2,31):
        q=2*k+1; W=[{0}]
        for _ in range(q-1):
            W.append({(x+d)%q for x in W[-1] for d in (-1,1)})
        assert W[-1]==set(range(q))
        for r in range(1,k+1):
            # Even arc 0->2r; take c midway from 2r to 0 around odd complement.
            a,b,c=0,2*r,(2*r+k-r)%q
            for s in range(q):
                ok=(a-c)%q in W[s] and (b-c)%q in W[s]
                assert not ok or s>=k+r
                C['pairwise_midpoint_walk_controls']+=1
        for s in range(q):
            assert W[s]=={(-s+2*j)%q for j in range(s+1)}
            C['literal_cycle_walk_reachability']+=1


def short_lift(L,k):
    q=2*k+1;t=k-1
    if not L: return None
    a=min(L); Z=[]
    for b in sorted(L):
        h=(b-a)%q
        if h>k: h-=q
        if abs(h)>t: return None
        Z.append(a+h)
    Z.sort()
    return Z if Z[-1]-Z[0]<=t else None


def shifted_relation(U,V,q):
    allowed=[b-a for a in U for b in V if (2*(b-a))%q in (1,q-1)]
    if not allowed: return None
    lo=min(allowed); diffs=set(allowed)
    # Of the two neighboring integers in a single odd-shift interval,
    # either endpoint may be absent from the domain product.
    candidates=[]
    for l in (lo-1,lo):
        if (2*l+1)%q==0 and ((2*l+1)//q)%2:
            candidates.append(l)
    assert len(candidates)==1
    l=candidates[0]
    assert all((l<=b-a<=l+1)==((2*(b-a))%q in (1,q-1)) for a in U for b in V)
    return l,l+1


def local_controls():
    for k in range(2,9):
        q=2*k+1;t=k-1; allshort={}
        # Exhaust the short subsets (including holes), up to all rotations.
        for s in range(q):
            for m in range(1<<t):
                L=frozenset({s}|{(s+j+1)%q for j in range(t) if (m>>j)&1})
                Z=short_lift(L,k); assert Z is not None
                allshort[L]=Z
        for L,Z in allshort.items():
            P=sorted({(a+i)%q for a in L for i in (k,k+1)})
            for mask in range(1,1<<len(P)):
                T=[v for j,v in enumerate(P) if (mask>>j)&1]
                if all(circ(a,b,q)<=t for a,b in combinations(T,2)):
                    assert short_lift(T,k) is not None
                C['short_list_propagation_subsets']+=1
        # All short list edge pairs for k<=5, deterministic rotated sample for larger k.
        zs=list(allshort.values())
        pairset=product(zs,repeat=2) if k<=5 else ((zs[i],zs[(i*73+11*j)%len(zs)]) for i in range(len(zs)) for j in range(5))
        for A,B in pairset:
            for off in (-q,0,q):
                V=[v+off for v in B]
                rel=shifted_relation(A,V,q)
                for x,y in product(A,V):
                    actual=(2*(y-x))%q in (1,q-1)
                    pred=bool(rel and rel[0]<=y-x<=rel[1])
                    assert actual==pred
                    C['literal_shifted_edge_pair_values']+=1


def monotone(dom, cons):
    if any(not a for a in dom):return None
    x=[min(a) for a in dom]; it=0
    while True:
        changed=False
        for u,v,lo,hi in cons:
            if x[v]-x[u]<lo:
                j,lim=v,x[u]+lo
            elif x[v]-x[u]>hi:
                j,lim=u,x[v]-hi
            else: continue
            y=min((a for a in dom[j] if a>=lim),default=None)
            if y is None:return None
            assert y>x[j];x[j]=y;changed=True;it+=1
            assert it<=sum(len(a)-1 for a in dom)
        if not changed: return tuple(x)


def relaxation_controls():
    rr=random.Random(74131)
    for _ in range(2400):
        n=rr.randrange(2,6)
        dom=[sorted(rr.sample(range(-4,5),rr.randrange(1,5))) for _ in range(n)]
        cons=[]
        for u,v in combinations(range(n),2):
            if rr.randrange(2):
                lo=rr.randrange(-5,5);cons.append((u,v,lo,lo+rr.randrange(4)))
        x=monotone(dom,cons)
        y=next((z for z in product(*dom) if all(lo<=z[v]-z[u]<=hi for u,v,lo,hi in cons)),None)
        assert (x is None)==(y is None)
        if x is not None:
            assert all(x[i] in dom[i] for i in range(n))
            assert all(lo<=x[v]-x[u]<=hi for u,v,lo,hi in cons)
            assert all(a<=b for a,b in zip(x,y))  # y is a solution
        C['integer_relaxation_bruteforce_instances']+=1


def adjacency(n,edges):
    G=[set() for _ in range(n)]
    for u,v in edges:G[u].add(v);G[v].add(u)
    return G


def levels(G,r):
    n=len(G);d=[None]*n;p=[None]*n;d[r]=0;p[r]=r;q=deque([r])
    while q:
        u=q.popleft()
        for v in sorted(G[u]):
            if d[v] is None:d[v]=d[u]+1;p[v]=u;q.append(v)
    return d,p


def diameter(G):
    mx=0
    for u in range(len(G)):
        d,_=levels(G,u)
        if None in d:return None
        mx=max(mx,max(d))
    return mx


def brute(G,L,q):
    a={}
    def run():
        if len(a)==len(G): return tuple(a[i] for i in range(len(G)))
        v=min((i for i in range(len(G)) if i not in a),key=lambda j:(len(L[j]),-len(G[j]&a.keys()),-len(G[j]),j))
        for c in sorted(L[v]):
            if all((c-a[u])%q in (1,q-1) for u in G[v] if u in a):
                a[v]=c;x=run()
                if x is not None:return x
                del a[v]
        return None
    return run()


def exact_trial(G,orig,k,pins):
    q=2*k+1;n=len(G); L=[set(x) for x in orig]
    for v,a in pins.items():L[v]&={a}
    assert len(set(pins.values()))==q
    while True:
        old=sum(map(len,L))
        for u in range(n):
            for v in G[u]:L[u]&={(b+d)%q for b in L[v] for d in (-1,1)}
        if any(not s for s in L):return None
        if sum(map(len,L))==old:break
    inv=k+1; Z=[]
    for S in L:
        T={(a*inv)%q for a in S}
        assert all(circ(a,b,q)<=k-1 for a,b in combinations(T,2))
        z=short_lift(T,k); assert z is not None
        Z.append(z);C['surviving_list_lifts']+=1
    cons=[]
    for u in range(n):
        for v in G[u]:
            if u>=v:continue
            rel=shifted_relation(Z[u],Z[v],q)
            if rel is None:return None
            cons.append((u,v,*rel))
    x=monotone(Z,cons)
    return None if x is None else tuple(2*a%q for a in x)


def solve(G,L,k):
    q=2*k+1;n=len(G);d,p=levels(G,0)
    edges=[(u,v) for u in range(n) for v in G[u] if u<v]
    bad=next(((u,v) for u,v in edges if d[u]==d[v]),None)
    if bad is None:
        C['bipartite_full_solver_instances']+=1
        for c in L[0]:
            dom=[[a for a in range(c-d[v],c+d[v]+1,2) if a%q in L[v]] for v in range(n)]
            for u,v in edges:
                assert abs(d[u]-d[v])==1
                for a,b in product(dom[u],dom[v]):
                    assert ((a-b)%q in (1,q-1))==(abs(a-b)==1)
                    C['bipartite_exact_edge_lift_values']+=1
            x=monotone(dom,[(u,v,-1,1) for u,v in edges])
            if x is not None:return tuple(a%q for a in x)
        return None
    C['nonbipartite_full_solver_instances']+=1
    def rootpath(u):
        P=[u]
        while u!=0:u=p[u];P.append(u)
        return P
    u,v=bad; walk=rootpath(u)[::-1]+rootpath(v)
    ell=len(walk)-1; assert ell%2 and ell<2*q
    assert walk[0]==walk[-1]==0 and all(b in G[a] for a,b in zip(walk,walk[1:]))
    # If total steps below q, no odd closed target walk is possible.
    if ell<q:return None
    for ds in product((-1,1),repeat=ell):
        if sum(ds)%q:continue
        assert abs(sum(ds))==q
        for a in L[0]:
            pp={0:a};valid=True
            for u,s in zip(walk[1:],ds):
                a=(a+s)%q
                if a not in L[u] or (u in pp and pp[u]!=a):valid=False;break
                pp[u]=a
            if not valid:continue
            assert len(set(pp.values()))==q
            C['surjective_odd_walk_trials']+=1
            x=exact_trial(G,L,k,pp)
            if x is not None:return x
    return None


def check_instance(G,L,k):
    q=2*k+1
    a=solve(G,L,k); b=brute(G,L,q)
    assert (a is None)==(b is None)
    if a is not None:
        assert all(a[i] in L[i] for i in range(len(G)))
        assert all((a[u]-a[v])%q in (1,q-1) for u in range(len(G)) for v in G[u])
    C['whole_solver_vs_independent_brute']+=1


def graph_controls():
    R=random.Random(782311)
    for n in range(2,6):
        pairs=list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            ee=[e for i,e in enumerate(pairs) if (mask>>i)&1];G=adjacency(n,ee)
            d=diameter(G)
            if d is None:continue
            for k in (2,3):
                if d>2*k-1:continue
                q=2*k+1
                check_instance(G,[set(range(q)) for _ in G],k)
                check_instance(G,[set(R.sample(range(q),R.randrange(1,q+1))) for _ in G],k)
    # Nonbipartite graphs with genuine surjective target-walk candidates and
    # with additional unknown vertices; some deliberately impossible lists.
    for k in range(2,6):
        q=2*k+1
        for trial in range(100):
            n=q+R.randrange(0,4); ee=[(i,(i+1)%q) for i in range(q)]
            witness=list(range(q))
            for v in range(q,n):
                x=R.randrange(v);c=(witness[x]+R.choice((-1,1)))%q
                witness.append(c);ee.append((v,x))
                for y in range(v):
                    if (c-witness[y])%q in (1,q-1) and R.randrange(3)==0:ee.append((v,y))
            G=adjacency(n,ee);d=diameter(G)
            if d>2*k-1:continue
            if trial%3==0:L=[set(range(q)) for _ in G]
            elif trial%3==1:L=[{witness[i]}|set(R.sample(range(q),R.randrange(1,q+1))) for i in range(n)]
            else:L=[set(R.sample(range(q),R.randrange(1,q+1))) for _ in G]
            check_instance(G,L,k)
    # Bipartite examples close to the diameter ceiling; full variable lists.
    for k in range(2,10):
        q=2*k+1;n=2*k
        G=adjacency(n,[(i,i+1) for i in range(n-1)])
        for _ in range(30):
            # Independent brute remains inexpensive with lists of size <=3.
            L=[set(R.sample(range(q),R.randrange(1,4))) for _ in G]
            check_instance(G,L,k)




def t_short(L,k,t):
    q=2*k+1
    for a in sorted(L):
        Z=sorted(a+(b-a)%q for b in L)
        if Z[-1]-Z[0]<=t:return Z
    return None


def half_relation(A,B,q):
    diffs={b-a for a in A for b in B if 2*(b-a)%q in (1,q-1)}
    if not diffs:return ('empty',None)
    ls=set()
    for diff in diffs:
        l=next(l for l in (diff-1,diff) if (2*l+1)%q==0 and ((2*l+1)//q)%2)
        ls.add(l)
    assert len(ls)<=2
    if len(ls)==1:return ('unique',(min(ls),min(ls)+1))
    l=min(ls);k=(q-1)//2
    assert max(ls)==l+q and min(diffs)==l+1 and max(diffs)==l+q
    assert max(A)-min(A)==max(B)-min(B)==k and (min(B)-min(A))%q==0
    return ('ambiguous',None)


def sat_threshold(dom,unique,amb,q):
    # Literal convention (variable id, truth value), implication SCC via
    # elementary DFS. Threshold endpoints are actual domain indices.
    starts=[]; N=0
    for D in dom:starts.append(N);N+=len(D)+1
    adj=[[] for _ in range(2*N)]; rev=[[] for _ in range(2*N)]
    def edge(a,b):adj[a].append(b);rev[b].append(a)
    def clause(a,b):edge(a^1,b);edge(b^1,a)
    def pos(v,i):return 2*(starts[v]+i)+1
    for v,D in enumerate(dom):
        clause(pos(v,0),pos(v,0));clause(pos(v,len(D))^1,pos(v,len(D))^1)
        for i in range(len(D)):clause(pos(v,i+1)^1,pos(v,i))
    def lower(u,v,a):
        for i,x in enumerate(dom[u]):
            j=next((j for j,y in enumerate(dom[v]) if y>=x+a),len(dom[v]))
            clause(pos(u,i)^1,pos(v,j))
    for u,v,lo,hi in unique:lower(u,v,lo);lower(v,u,-hi)
    for u,v in amb:
        assert len(dom[u])==len(dom[v])==2
        for i,j in product(range(2),repeat=2):
            if 2*(dom[v][j]-dom[u][i])%q not in (1,q-1):
                clause(pos(u,1) if i==0 else pos(u,1)^1,pos(v,1) if j==0 else pos(v,1)^1)
    # iterative finishing order, followed by reverse components
    seen=set();order=[]
    for r in range(2*N):
        if r in seen:continue
        seen.add(r);st=[(r,0)]
        while st:
            u,i=st[-1]
            if i==len(adj[u]):order.append(u);st.pop();continue
            v=adj[u][i];st[-1]=(u,i+1)
            if v not in seen:seen.add(v);st.append((v,0))
    cp={};idx=0
    for r in reversed(order):
        if r in cp:continue
        cp[r]=idx;st=[r]
        while st:
            for v in rev[st.pop()]:
                if v not in cp:cp[v]=idx;st.append(v)
        idx+=1
    if any(cp[2*i]==cp[2*i+1] for i in range(N)):return None
    truth=[cp[2*i+1]>cp[2*i] for i in range(N)]
    x=[]
    for v,D in enumerate(dom):
        j=max(i for i in range(len(D)) if truth[starts[v]+i]);x.append(D[j])
    assert all(lo<=x[v]-x[u]<=hi for u,v,lo,hi in unique)
    assert all(2*(x[v]-x[u])%q in (1,q-1) for u,v in amb)
    return tuple(x)


def ac(G,L,q):
    L=[set(x) for x in L]
    while True:
        old=sum(map(len,L))
        for u in range(len(G)):
            for v in G[u]:L[u]&={(b+d)%q for b in L[v] for d in (-1,1)}
        if any(not a for a in L):return None
        if sum(map(len,L))==old:return L


def half_solve(G,L,k):
    q=2*k+1;Z=[t_short({a*(k+1)%q for a in S},k,k) for S in L]
    assert all(z is not None for z in Z)
    A=[];C0=[]
    for u in range(len(G)):
        for v in G[u]:
            if u>=v:continue
            kind,rel=half_relation(Z[u],Z[v],q)
            if kind=='empty':return None
            if kind=='unique':C0.append((u,v,*rel))
            else:
                assert len(Z[u])==len(Z[v])==2;A.append((u,v));C['actual_ambiguous_binary_edge']+=1
    x=sat_threshold(Z,C0,A,q)
    return None if x is None else tuple(2*a%q for a in x)


def half_circle_controls():
    R=random.Random(857321)
    for k in range(2,7):
        q=2*k+1; allz=[]
        for a in range(q):
            for m in range(1,1<<(k+1)):
                allz.append([a+i for i in range(k+1) if (m>>i)&1])
        for a in range(len(allz)):
            for b in range(8):
                U=allz[a];V=allz[(a*31+b*71)%len(allz)]
                for shift in (-q,0,q):
                    W=[x+shift for x in V];kind,rel=half_relation(U,W,q)
                    if kind=='unique':
                        assert all((rel[0]<=y-x<=rel[1])==(2*(y-x)%q in (1,q-1)) for x,y in product(U,W))
                    elif kind=='ambiguous':
                        assert {x for x in U if any(2*(y-x)%q in (1,q-1) for y in W)}=={min(U),max(U)}
                        assert {y for y in W if any(2*(y-x)%q in (1,q-1) for x in U)}=={min(W),max(W)}
                    C['half_circle_shift_cases']+=1
        # All ambiguous cycles, including parity contradictions, in actual graphs.
        for n in range(2,13):
            G=adjacency(n,[(i,(i+1)%n) for i in range(n)])
            L=[{0,2*k} for _ in G]
            ans=half_solve(G,L,k);assert (ans is not None)==(n%2==0)
            C['half_circle_ambiguous_cycles']+=1
        for _ in range(420):
            n=R.randrange(2,7);G=adjacency(n,[e for e in combinations(range(n),2) if R.randrange(2)])
            L=[{2*(a+R.randrange(q))%q for a in R.choice(allz)} for _ in G]
            # independent random rotation of each whole arc (not each color)
            L=[]
            for _v in G:
                off=R.randrange(q);L.append({2*(a+off)%q for a in R.choice(allz)})
            Q=ac(G,L,q);a=None if Q is None else half_solve(G,Q,k);b=brute(G,L,q)
            assert (a is None)==(b is None)
            C['half_circle_solver_vs_brute']+=1


def boundary_solve(G,L,k,d,D):
    q=2*k+1;n=len(G)
    def run(L):
        L=ac(G,L,q)
        if L is None:return None
        V={i for i,S in enumerate(L) if len(S)>1};P=set(range(n))-V
        assert P
        for v in sorted(V):
            if len(G[v]&V)<D:continue
            a=max(L[v],key=lambda a:sum(not L[u]<={(a-1)%q,(a+1)%q} for u in G[v]&V))
            shrink=sum(not L[u]<={(a-1)%q,(a+1)%q} for u in G[v]&V)
            assert 2*shrink>=len(G[v]&V)
            C['boundary_high_degree_branch_guards']+=1
            A=[set(x) for x in L];A[v]={a};x=run(A)
            if x is not None:return x
            A=[set(x) for x in L];A[v].remove(a);return run(A)
        dist=[min(levels(G,u)[0][p] for p in P) for u in range(n)]
        v=max(range(n),key=lambda u:dist[u])
        if dist[v]<=k:return half_solve(G,L,k)
        B={v}
        for _ in range(d-1):B|={y for x in B for y in G[x]&V}
        bs=sorted(B)
        for values in product(*(sorted(L[u]) for u in bs)):
            A=[set(x) for x in L]
            for u,a in zip(bs,values):A[u]={a}
            A=ac(G,A,q)
            if A is None:continue
            assert all(len(S)<=2 or dist[u]<=k for u,S in enumerate(A))
            C['boundary_ball_residual_guards']+=1
            C['boundary_residual_three_or_more_lists']+=sum(len(S)>=3 for S in A)
            x=half_solve(G,A,k)
            if x is not None:return x
        return None
    for a in L[0]:
        Q=[set(x) for x in L];Q[0]={a};x=run(Q)
        if x is not None:return x
    return None


def boundary_controls():
    R=random.Random(69313)
    for k in range(2,6):
        q=2*k+1
        # All full-list star fixtures force the high-degree branch after
        # pinning the leaf numbered 0.
        G=adjacency(q+6,[(1,i) for i in range(q+6) if i!=1])
        L=[set(range(q)) for _ in G]
        old=C['boundary_high_degree_branch_guards']
        assert boundary_solve(G,L,k,2*k,3) is not None
        assert C['boundary_high_degree_branch_guards']>old
        C['full_list_high_degree_stars']+=1
        for diam in (2*k,2*k+1):
            # Root at 0, paths of lengths k+1 and diam-k-1. The old
            # non-singleton graph has two components, so one ball pins
            # only the long arm; the other retains genuinely large lists.
            a=k+1;b=diam-a;n=1+a+b
            ee=[(0,1)]+[(i,i+1) for i in range(1,a)]
            if b:ee+=[(0,a+1)]+[(i,i+1) for i in range(a+1,a+b)]
            G=adjacency(n,ee);assert diameter(G)==diam
            L=[set(range(q)) for _ in G]
            old=C['boundary_ball_residual_guards']; oldbig=C['boundary_residual_three_or_more_lists']
            x=boundary_solve(G,L,k,diam,3); assert x is not None
            assert all((x[u]-x[v])%q in (1,q-1) for u,v in ee)
            assert C['boundary_ball_residual_guards']>old
            if b>=2:assert C['boundary_residual_three_or_more_lists']>oldbig
            C['full_list_two_arm_boundary_instances']+=1
            # paths at the diameter ceiling exercise the low-degree ball branch
            n=diam+1;G=adjacency(n,[(i,i+1) for i in range(n-1)])
            for _ in range(18):
                L=[set(R.sample(range(q),R.randrange(1,4))) for _ in G]
                x=boundary_solve(G,L,k,diam,3);y=brute(G,L,q);assert (x is None)==(y is None)
                C['boundary_end_to_end_brute']+=1
            for _ in range(45):
                n=R.randrange(3,8);ee=[(i,i+1) for i in range(n-1)]
                ee+=[e for e in combinations(range(n),2) if R.randrange(4)==0]
                G=adjacency(n,ee)
                if diameter(G)>diam:continue
                L=[set(R.sample(range(q),R.randrange(1,min(4,q)+1))) for _ in G]
                x=boundary_solve(G,L,k,diam,2);y=brute(G,L,q);assert (x is None)==(y is None)
                C['boundary_end_to_end_brute']+=1

if __name__=='__main__':
    walk_controls();local_controls();relaxation_controls();graph_controls();half_circle_controls();boundary_controls()
    print(json.dumps({'checks':dict(sorted(C.items())), 'total':sum(C.values())},sort_keys=True,indent=2))
