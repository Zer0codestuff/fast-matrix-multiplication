#!/usr/bin/env python3
"""Integer replay of the erasure-support construction and thin compiler."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt
from random import Random
import json


def code(D,h,intersect=False):
    words=[0]*(1<<h)
    pairs=list(combinations(range(1,1<<h),2)) if intersect else []
    messages=(1<<h)-1
    initial_B=len(pairs)*3**D
    # Multiplying B + W/(4 mu) by 4 mu and removing common factors
    # leaves a fixed weighted sum of the two prefix potentials.
    old=None
    for t in range(D):
        def key(v):
            nxt=[w|(((u&v).bit_count()&1)<<t) for u,w in enumerate(words)]
            W=sum(1<<(D-w.bit_count()) for w in nxt[1:])
            B=sum(not(nxt[u]&nxt[w]) for u,w in pairs)
            val=W*4**D+4*messages*3**D*(1<<D)*B if intersect else W
            return val,nxt
        new,words=min(map(key,range(1<<h)))
        if old is not None:assert 4*new<=3*old
        old=new
    W=sum(1<<(D-w.bit_count()) for w in words[1:])
    B=sum(not(words[u]&words[w]) for u,w in pairs)
    if intersect:
        assert B*4**D*4*messages*3**D*(1<<D)+W*4**(2*D) <= (4*messages*3**D*initial_B + messages*3**D*4**D)*(1<<D)
        assert B==0
    else:
        assert W*4**D<=messages*3**D*(1<<D)
    return words


def part(D,C,X):
    F=(1<<D)-1
    tag={}
    for diff in sorted({x^y for x,y in product(X,repeat=2)}):
        shifts=[p&diff for p in C]
        good=all(diff&c for c in C if c)
        assert good==(len(shifts)==len(set(shifts)))
        if good:tag[diff]=shifts
    ans=defaultdict(list)
    holes=set()
    for (a,x),(b,y) in product(enumerate(X),repeat=2):
        diff=x^y
        if diff not in tag:
            assert any(c and (F^diff)&c==c for c in C)
            holes.add((a,b))
            continue
        ans[(diff,x&y,min((x&diff)^v for v in tag[diff]))].append((a,b))
    for group in ans.values():
        assert len({x for x,y in group})==len({y for x,y in group})==len(group)
        assert all((a,d) in holes for (a,b),(c,d) in product(group,repeat=2) if a!=c)
        assert len(group)<=len(C)
    assert len(holes)+sum(map(len,ans.values()))==len(X)**2
    if len(X)==1<<D:
        assert all(len(group)==len(C) for group in ans.values())
        assert len(holes)<=sum(1<<(2*D-c.bit_count()) for c in C if c)
    return holes,list(ans.values())


def avg_prime(m,k):
    q=max(isqrt(m-1)+1,k-1,2)
    while any(q%a==0 for a in range(2,isqrt(q)+1)):q+=1
    return q


def tape(N,k,holes,groups,small_width=False):
    terms=[]
    def emit(A,B,out=()):
        terms.append((dict(A),dict(B),Counter(out)))
        return len(terms)-1
    correction={}
    for i,j in sorted(holes):
        if small_width:
            x,y=(i,0),(i,1); u,v=(j,0),(j,1)
            P=emit({x:1,y:1},{v:1})
            Q=emit({y:1},{v:1,u:-1},[(i,j)])
            emit({x:1,y:1},{u:1},[(i,j)])
            correction.update({(i,j,'P'):P,(i,j,'Q'):Q})
        else:
            for g,h in product(range(k),repeat=2):
                correction[(i,g,j,h)]=emit({(i,g):1},{(j,h):1},[(i,j)] if g==h else [])
    for edges in groups:
        if small_width:
            emit({(i,1):1 for i,j in edges},{(j,1):1 for i,j in edges},edges)
            for i,j in edges:
                A={(x,1):-1 for x,y in edges if x!=i}
                B={(y,1):1 for x,y in edges if y!=j}
                A[(i,0)]=B[(j,0)]=1
                emit(A,B,[(i,j)])
                for x,y in edges:
                    if x==i:continue
                    terms[correction[i,y,'P']][2][i,j]-=1
                    terms[correction[x,j,'Q']][2][i,j]-=1
            continue
        q=avg_prime(len(edges),k)
        slots=defaultdict(list)
        by_key={}
        for g,i in product(range(1,k),range(len(edges))):
            by_key[g,i]=key=(g,(i%q+g*(i//q))%q)
            slots[key].append(i)
        shared={}
        for (g,s),I in sorted(slots.items()):
            shared[g,s]=emit({(edges[i][0],g):1 for i in I},
                             {(edges[i][1],g):1 for i in I},[edges[i] for i in I])
        for j,(a,b) in enumerate(edges):
            A={(a,0):1};B={(b,0):1}
            use=[]
            for g in range(1,k):
                key=by_key[g,j]
                use.append(shared[key])
                for i in slots[key]:
                    if i==j:continue
                    x,y=edges[i]
                    assert all(p!=x for p,_ in A)
                    A[x,g]=-1; B[y,g]=1
            use.append(emit(A,B,[(a,b)]))
            residual=Counter({(a,g,b,g):-1 for g in range(k)})
            for t in use:
                A,B,_=terms[t]
                for ((i,g),e),((j,h),f) in product(A.items(),B.items()):
                    residual[i,g,j,h]+=e*f
            for v,s in residual.items():
                if s:terms[correction[v]][2][a,b]-=s
    if small_width:assert len(terms)==N*N+2*len(holes)+len(groups)
    return terms


def verify(N,k,terms,seed):
    coeff=defaultdict(Counter)
    ops=0
    for A,B,C in terms:
        assert all(v in (-1,1) for F in (A,B,C) for v in F.values())
        for (p,e),(q,f),(z,g) in product(A.items(),B.items(),C.items()):
            coeff[z][p,q]+=e*f*g
            ops+=1
    for i,j in product(range(N),repeat=2):
        assert +coeff[i,j]==Counter({((i,g),(j,g)):1 for g in range(k)})
        assert all(v>=0 for v in coeff[i,j].values())
    rng=Random(seed)
    A={x:[rng.randrange(-3,4) for a in range(4)] for x in product(range(N),range(k))}
    B={x:[rng.randrange(-3,4) for a in range(4)] for x in product(range(N),range(k))}
    mul=lambda a,b:[sum(a[2*i+l]*b[2*l+j] for l in (0,1)) for i,j in product(range(2),repeat=2)]
    lin=lambda F,X:[sum(s*X[z][i] for z,s in F.items()) for i in range(4)]
    C=defaultdict(lambda:[0,0,0,0])
    for X,Y,Z in terms:
        t=mul(lin(X,A),lin(Y,B))
        for z,s in Z.items():C[z]=[v+s*w for v,w in zip(C[z],t)]
    for i,j in product(range(N),repeat=2):
        assert C[i,j]==[sum(mul(A[i,g],B[j,g])[z] for g in range(k)) for z in range(4)]
    return N**4*k*k,ops,4*N*N


def main():
    assert 3**200<2**317
    cases=[]
    for D,h in [(3,1),(4,2),(5,2),(6,3),(7,3),(8,4)]:
        C=code(D,h)
        assert len(set(C))==1<<h
        E,M=part(D,C,list(range(1<<D)))
        cases.append([D,h,len(E),len(M),sum(1<<(D-w.bit_count()) for w in C[1:])])
    covers=[]
    for D,h in [(3,1),(5,2),(7,2),(9,2),(15,3),(24,4),(32,5)]:
        C=code(D,h,True)
        assert len(set(C))==1<<h
        assert all(x&y for x,y in combinations(C[1:],2))
        F=(1<<D)-1
        X=list(range(1<<D)) if D<=7 else Random(h+D).sample(range(1<<D),72)
        Y=sorted(set(X)|{y^F for y in X})
        S,J=part(D,C,Y)
        index={y:i for i,y in enumerate(Y)}
        want=set(product(X,repeat=2))
        G=[[],[]]
        for m in J:
            left=[(Y[a],Y[b]) for a,b in m if (Y[a],Y[b]) in want]
            right=[(Y[a],Y[b]^F) for a,b in m
                   if (Y[a],Y[b]^F) in want and (a,index[Y[b]^F]) in S]
            if left:G[0].append(left)
            if right:G[1].append(right)
        sets=[{e for m in bank for e in m} for bank in G]
        assert not sets[0]&sets[1] and sets[0]|sets[1]==want
        for bank,seen in zip(G,sets):
            for m in bank:
                assert len(m)<=len(C)
                assert all((a,d) not in seen for (a,b),(c,d) in product(m,repeat=2) if a!=c)
        covers.append([D,h,len(X),len(sets[1]),len(G[0]),len(G[1])])
    stats=[]
    for D,h,N,k,w2 in [(4,2,16,3,False),(5,2,27,2,True),(6,3,36,6,False),(7,3,44,4,False),(8,4,49,2,True),(8,4,39,7,False),(6,2,38,1,False)]:
        X=list(range(1<<D))
        Random(N).shuffle(X)
        S,J=part(D,code(D,h),X[:N])
        T=tape(N,k,S,J,w2)
        stats.append([D,h,N,k,int(w2),len(S),len(J),len(T),*verify(N,k,T,N)])
    print(json.dumps({'cover_cases':covers,'graph_cases':cases,'tape_cases':stats,'rational_inequality':'3^200 < 2^317'},sort_keys=True))

if __name__=='__main__':main()
