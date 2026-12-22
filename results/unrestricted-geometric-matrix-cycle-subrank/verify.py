#!/usr/bin/env python3
"""Finite exact replay for the weighted-graph permutation-sample obstruction."""
import itertools as it
import json
import math

def table(r):
    G=list(it.permutations(range(r)))
    idx={g:i for i,g in enumerate(G)}
    M=[[idx[tuple(a[b[i]] for i in range(r))] for b in G] for a in G]
    inv=[row.index(0) for row in M]
    return G,M,inv

def rank_mod(rows,p,g):
    piv={}
    if p==2:
        for x in rows:
            while x:
                k=x.bit_length()-1
                if k not in piv:piv[k]=x;break
                x^=piv[k]
        return len(piv)
    for x in rows:
        a=[(x>>j)&1 for j in range(g)]
        for j in range(g-1,-1,-1):
            if a[j]:
                f=piv.get(j)
                if f is None:
                    b=pow(a[j],-1,p)
                    piv[j]=[(b*c)%p for c in a[:j+1]]
                    break
                c=a[j]
                for i in range(j+1):a[i]=(a[i]-c*f[i])%p
    return len(piv)

census=[]
for r in range(2,6):
    G,_,_=table(r)
    for q in range(1,r+1):
        mats=set()
        for w in it.product(range(q),repeat=r):
            fibers={}
            for j,g in enumerate(G):
                u=tuple(w[i] for i in g)
                fibers[u]=fibers.get(u,0)|(1<<j)
            mats.update(fibers.values())
        def lds(g):
            L=[]
            for j,x in enumerate(g):
                L.append(1+max([L[i] for i in range(j) if g[i]>x],default=0))
            return max(L)
        want=sum(lds(g)<=q for g in G)
        actual=[rank_mod(sorted(mats),p,len(G)) for p in (2,3,5,7)]
        assert actual==[want]*4
        if q==r-1:assert want==len(G)-1
        census.append((r,q,len(mats),want))

G,M,I=table(3)
def gf2_cycle(L):
    rows=[]
    for h in it.product(range(6),repeat=L-1):
        prod=0
        for a in h:prod=M[prod][a]
        h=h+(I[prod],)
        S=[0]
        for x in h:
            S=[5*i+j for i in S for j in ((x-1,) if x else range(5))]
        rows.append(sum(1<<j for j in S))
    return rank_mod(rows,2,5**L)
ranks={L:gf2_cycle(L) for L in range(3,7)}
assert ranks=={3:36,4:216,5:1296,6:7760}

checks=0
cases=[(3,[(0,1),(1,2),(2,0)]),
       (4,[(0,1),(1,2),(2,3),(3,0)]),
       (4,[(0,1),(1,3),(0,2),(2,3),(3,0)])]
for n,edges in cases:
    incident=[[i for i,(l,r) in enumerate(edges) if v in (l,r)] for v in range(n)]
    def chart(v,b,idxs):
        tag=sum(x<<e for e,x in zip(incident[v],idxs))
        return ((b+2)*(tag+1)*(v+3)+tag*tag+2*b*v)%7-3
    tableT={}
    for b in it.product(range(3),repeat=n):
        tableT[b]=sum(math.prod(chart(v,b[v],[w[e] for e in incident[v]])
                 for v in range(n)) for w in it.product(range(2),repeat=len(edges)))
    for test,pi in enumerate(it.product(range(6),repeat=n-1)):
        if len(edges)>3 and test%17:continue
        pi=(0,)+pi
        h=tuple(M[pi[u]][I[pi[v]]] for u,v in edges)
        lhs=math.prod(tableT[tuple(G[pi[v]][a] for v in range(n))] for a in range(3))
        rhs=0
        for bank in it.product(it.product(range(2),repeat=3),repeat=len(edges)):
            vals=[]
            for v in range(n):
                w=[]
                for e in incident[v]:
                    u,z=edges[e]
                    w.append(tuple(bank[e][G[I[h[e]]][a]] for a in range(3))
                             if v==u else bank[e])
                vals.append(math.prod(chart(v,a,[word[a] for word in w]) for a in range(3)))
            rhs+=math.prod(vals)
        assert lhs==rhs
        checks+=1

onsets=[]
for q in range(1,8):
    g=math.factorial(q+1)
    lo,hi=1,g*(g-1).bit_length()
    if q<=6:
        while lo<hi:
            mid=(lo+hi)//2
            if (g-1)**mid<g**(mid-1):hi=mid
            else:lo=mid+1
        assert (g-1)**lo<g**(lo-1)
        if lo>1:assert (g-1)**(lo-1)>=g**(lo-2)
        onsets.append((q,g,lo))
    else:
        assert (g-1)**g*2<g**g
        onsets.append((q,g,g*(g-1).bit_length()))
print(json.dumps(dict(edge_spaces=census,cycle_binary_ranks=ranks,dense_graph_evaluations=checks,
                      integer_onsets=onsets),sort_keys=True))
