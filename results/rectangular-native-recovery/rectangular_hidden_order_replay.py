#!/usr/bin/env python3
"""Exact rank fences and exhaustive combinatorial edge discovery."""
from itertools import combinations
from fractions import Fraction

def rank(a):
    a=[list(map(Fraction,row)) for row in a]
    k=0
    for i in range(len(a[0])):
        x=next((j for j in range(k,len(a)) if a[j][i]),None)
        if x is None: continue
        a[x],a[k]=a[k],a[x]
        q=a[k][i]; a[k]=[v/q for v in a[k]]
        for j in range(k+1,len(a)):
            if a[j][i]:
                q=a[j][i]; a[j]=[v-q*w for v,w in zip(a[j],a[k])]
        k+=1
    return k

def unit(p,q,i,j):
    return [[int(a==i and b==j)for b in range(q)]for a in range(p)]

def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col))for col in zip(*b)]for row in a]

def path_sites(a,b,n):
    return [(a+i)%n for i in range(1,(b-a)%n)]

def path_prod(w,a,b,c,C):
    z=len(w); s=path_sites(a,b,z); ev=None
    if c in s:
        ev=next((i,j)for i,row in enumerate(C)for j,x in enumerate(row)if x)
    P=unit(w[a],w[a],0,0) if s else [[int(i==j)for j in range(w[a])]for i in range(w[a])]
    if not s: return P
    # At each unmarked site choose an edge path through the selected nonzero entry.
    edge={i:0 for i in range(z)}
    if ev is not None:edge[(c-1)%z],edge[c]=ev
    P=None
    for l in s:
        G=C if l==c else unit(w[(l-1)%z],w[l],edge[(l-1)%z],edge[l])
        P=G if P is None else mm(P,G)
    return P

def pair_rank(w,a,b,P,Q):
    n=len(w)
    e=[(i,j)for i in range(w[(a-1)%n])for j in range(w[a])]
    f=[(k,l)for k in range(w[(b-1)%n])for l in range(w[b])]
    return rank([[P[j][k]*Q[l][i]for k,l in f]for i,j in e])

def local_fixture():
    nn=ex=ed=0
    for w in [(2,2,2,2,2,2),(2,3,3,2,2,3,2),(3,2,2,3,2,3,2,2)]:
        z=len(w)
        for a,b in combinations(range(z),2):
            for c in set(range(z))-{a,b}:
                p=w[(c-1)%z];q=w[c]
                vals=[unit(p,q,p-1,q-1),
                      [[int(i==j) for j in range(q)]for i in range(p)],
                      [[int(j==q-1)+(i+2 if j==i else 0)for j in range(q)]for i in range(p)]]
                for C in vals:
                    P=path_prod(w,a,b,c,C); Q=path_prod(w,b,a,c,C)
                    h=pair_rank(w,a,b,P,Q)
                    if b-a in (1,z-1):
                        assert h>=2;ed+=1
                    elif [c] in (path_sites(a,b,z),path_sites(b,a,z)):
                        assert h==rank(C); ex+=h>1
                    else:
                        assert h==1;nn+=1
    print('exact clean separated endpoint rank-one witnesses',nn,
          'singleton higher-rank exceptions',ex,'adjacent rank>=2 controls',ed)

def graph_fixture():
    samples=paths=cycles=0
    def edge(x,y):return frozenset((x,y))
    for z in range(7,17):
        names=[(17*i+3)%19 for i in range(z)]
        assert len(set(names))==z
        E={edge(names[i],names[(i+1)%z])for i in range(z)}
        neighbors={b:{next(iter(e-{b}))for e in E if b in e}for b in names}
        chord={b:frozenset(neighbors[b])for b in names}
        def safe(p,c):return p in E and not p&(neighbors[c]|{c})
        def oracle(p,c,t):return safe(p,c) or (t and p==chord[c])
        for i,j in combinations(range(z),2):
            if min(j-i,z-(j-i))<3:continue
            B,C=names[i],names[j]
            for x,y in [(0,0),(0,1),(1,0),(1,1)]:
                tags={B:x,C:y}
                nb={a for a in names if a!=B and oracle(edge(a,B),C,y)}
                nc={a for a in names if a!=C and oracle(edge(a,C),B,x)}
                assert nb==neighbors[B] and nc==neighbors[C]
                H={edge(a,b) for a,b in combinations(names,2)
                   if any(c not in (a,b) and edge(a,b)!=f and oracle(edge(a,b),c,tags[c])
                          for c,f in [(B,frozenset(nb)),(C,frozenset(nc))])}
                assert H<=E and len(E-H)<=1
                if H!=E:
                    endpoints=[v for v in names if sum(v in e for e in H)==1]
                    assert len(endpoints)==2
                    H.add(frozenset(endpoints));paths+=1
                else:cycles+=1
                assert H==E;samples+=1
    print('exact scrambled graph controls',samples,'incomplete paths',paths,'full cycles',cycles)

if __name__=='__main__':
    local_fixture()
    graph_fixture()
