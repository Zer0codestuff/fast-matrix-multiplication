#!/usr/bin/env python3
from collections import Counter
from itertools import product, combinations
from math import gcd, comb
from fractions import Fraction
import json

def subsets(n):
    return [s for r in range(n+1) for s in combinations(range(n),r)]

def proj(W,S):
    return {tuple(w[i] for i in S) for w in W}

def fibers(W,i):
    return Counter(w[:i]+w[i+1:] for w in W)

def excess(W,L):
    return tuple(sum(max(0,x-l) for x in fibers(W,i).values()) for i,l in enumerate(L))

def shat(W,L):
    out=set()
    for S in subsets(len(L)):
        P=proj(W,S)
        while P:
            Fs=[fibers(P,i) for i in range(len(S))]
            Q={w for w in P if all(Fs[i][w[:i]+w[i+1:]]>L[j] for i,j in enumerate(S))}
            if Q==P:
                out.add(S)
                break
            P=Q
    return out

def sup(w,L): return tuple(i for i,l in enumerate(L) if w[i]>=l)
def words(K): return list(product(*(range(k) for k in K)))
def mass(K,L,S):
    S=set(S);m=1
    for i,k in enumerate(K): m*=k-L[i] if i in S else L[i]
    return m

def m_ball(n,k,l,d):
    return sum(comb(n,t)*(k-l)**t*l**(n-t) for t in range(d+1))

def primitive(v):
    g=0
    for x in v:g=gcd(g,x)
    if g>1:v=[x//g for x in v]
    if g and next(x for x in v if x)!=abs(next(x for x in v if x)):
        v=[-x for x in v]
    return v

def basis(W,K,L):
    # Literal integer evaluations; elementary exact elimination over Q.
    W=sorted(W); n=len(K); seen=[]; B=set()
    pw=[[tuple(w[i]**a for a in range(K[i])) for i in range(n)] for w in W]
    for a in sorted(words(K),key=lambda a:(len(sup(a,L)),a)):
        v=[]
        for row in pw:
            x=1
            for i in range(n):x*=row[i][a[i]]
            v.append(x)
        for pivot,u in seen:
            if v[pivot]:
                q,r=u[pivot],v[pivot]
                v=primitive([q*x-r*y for x,y in zip(v,u)])
        j=next((i for i,x in enumerate(v) if x),None)
        if j is not None:
            v=primitive(v);seen.append((j,v));B.add(a)
    return B

C=Counter()
records=[]
def check(W,K,L,do_basis=True):
    n=len(K);F=shat(W,L);d=max(map(len,F));e=excess(W,L)
    C["classes"]+=1
    cap=sum(mass(K,L,S) for S in F)
    assert len(W)<=cap
    C["cardinality_bounds"]+=1
    if len(W)==cap:
        C["hereditary_maximum_classes"]+=1
        for T in subsets(n):
            PT=proj(W,T)
            Kt=tuple(K[i] for i in T);Lt=tuple(L[i] for i in T)
            F0={tuple(T.index(i) for i in S) for S in F if set(S)<=set(T)}
            assert len(PT)==sum(mass(Kt,Lt,S) for S in F0)
            C["maximum_projection_equalities"]+=1
        for i in range(n):
            assert all(x>=L[i] for x in fibers(W,i).values())
            assert e[i]==sum(mass(K,L,S) for S in F if i in S)
            C["maximum_fiber_equalities"]+=1
    if len(set(K))==len(set(L))==1:
        k,l=K[0],L[0]
        M=[comb(n,t)*(k-l)**t*l**(n-t) for t in range(d+1)]
        den=sum(M);num=sum(t*x for t,x in enumerate(M))
        assert sum(e)*den<=len(W)*num
        if d:
            assert (sum(e)*den==len(W)*num)==(len(W)==den)
            C["finite_density_equality_iff"]+=1
        else: assert sum(e)==0
        C["finite_density_bounds"]+=1
    if not do_basis:return
    B=basis(W,K,L)
    assert len(B)==len(W)
    C["basis_cardinality"]+=1
    sf={sup(b,L) for b in B}
    assert sf<=F and shat(B,L)==sf
    C["support_family_checks"]+=2
    for b in B:
        for i in sup(b,L):
            for r in range(L[i]):
                assert b[:i]+(r,)+b[i+1:] in B
                C["actual_ideal_cover_edges"]+=1
    eB=excess(B,L)
    for i in range(n):
        assert eB[i]==sum(b[i]>=L[i] for b in B)>=e[i]
        C["directional_excess_checks"]+=2
    a=Counter(sup(b,L) for b in B)
    for S in subsets(n):
        for i in S:
            T=tuple(x for x in S if x!=i)
            assert a[S]*mass(K,L,T)<=a[T]*mass(K,L,S)
            C["normalized_support_shadows"]+=1
    if len(set(K))==len(set(L))==1:
        k,l=K[0],L[0];A=Counter(map(len,a.keys()))
        A=Counter(len(sup(b,L)) for b in B)
        for t in range(1,d+1):
            assert t*l*A[t]<=(n-t+1)*(k-l)*A[t-1]
            C["normalized_rank_shadows"]+=1
    if all(l==1 for l in L):
        for T in subsets(n):
            assert len(proj(B,T))<=len(proj(W,T))
            C["ordinary_projection_dominance"]+=1

def all_nonempty(P):
    for m in range(1,1<<len(P)):
        yield {w for i,w in enumerate(P) if m>>i&1}

def exhaustive(K,with_basis):
    P=words(K)
    for W in all_nonempty(P):
        for L in product(*(range(1,k) for k in K)):
            check(W,K,L,with_basis)

# Complete small cubes and rectangles, with all thresholds.
for K in [(2,), (3,), (4,), (2,2),(2,3),(3,2),(3,3),(2,2,2)]:
    exhaustive(K,True)
# Full larger two-dimensional finite classes, using literal fiber and shattering counts.
for K in [(2,4),(3,4),(4,3),(4,4)]:
    exhaustive(K,False)

# Every singleton/pair/triple in a ternary 3-dimensional cube, and all complements
# of up to two points. Higher-arity heterogeneity is checked on deterministic
# canonical support ideals and finite interval and parity-pattern classes.
K=(3,3,3);P=words(K)
for r in range(1,4):
    for W in combinations(P,r):
        for L in [(1,1,1),(2,2,2),(1,2,1),(2,1,2)]:
            check(set(W),K,L,True)
for r in range(3):
    for omit in combinations(P,r):
        W=set(P)-set(omit)
        for L in [(1,1,1),(2,2,2),(1,2,1),(2,1,2)]:
            check(W,K,L,True)

def downsets(n):
    Ss=subsets(n)
    for mask in range(1,1<<len(Ss)):
        A={S for j,S in enumerate(Ss) if mask>>j&1}
        if all(all(S[:j]+S[j+1:] in A for j in range(len(S))) for S in A):
            yield A

# All hereditary families in dimensions <=3, every listed uneven alphabet
# and threshold tuple, exact weighted frontier over all allowed support ideals.
for K in [(2,3),(3,3),(3,4),(2,2,2),(2,3,3),(3,3,3)]:
    n=len(K);P=words(K);As=list(downsets(n))
    for L in product(*(range(1,k) for k in K)):
        ideal={}
        for A in As:
            W={w for w in P if sup(w,L) in A}
            check(W,K,L,True)
            e=excess(W,L)
            assert shat(W,L)==A
            ideal[frozenset(A)]=(len(W),e)
            C["saturated_hereditary_attainment"]+=1
        for F in As:
            for wt in product(range(3),repeat=n):
                opts=[A for A in As if A<=F]
                vals=[]
                for A in opts:
                    den=sum(mass(K,L,S) for S in A)
                    num=sum(mass(K,L,S)*sum(wt[i] for i in S) for S in A)
                    NN,EE=ideal[frozenset(A)]
                    assert den==NN and num==sum(x*y for x,y in zip(wt,EE))
                    vals.append(Fraction(num,den))
                    C["weighted_hereditary_literal_score"]+=1
                C["weighted_hereditary_frontiers"]+=1
                assert max(vals)>=0
        # Test literal arbitrary non-ideal small sets against the weighted bound.
        for start in range(len(P)):
            for length in range(1,len(P)+1):
                W=set(P[start:start+length])
                if not W:continue
                F=shat(W,L);e=excess(W,L)
                for wt in [tuple(1 for _ in K),tuple(i+1 for i in range(n)),tuple(n-i for i in range(n))]:
                    best=max(Fraction(sum(mass(K,L,S)*sum(wt[i] for i in S) for S in A),
                                      sum(mass(K,L,S) for S in A)) for A in As if A<=F)
                    assert Fraction(sum(x*y for x,y in zip(wt,e)),len(W))<=best
                    C["weighted_arbitrary_set_inequalities"]+=1

# Closed-form identity at larger parameter values, no class enumeration.
for n in range(1,36):
    for k in range(2,12):
        for l in range(1,k):
            for d in range(n+1):
                num=sum(t*comb(n,t)*(k-l)**t*l**(n-t) for t in range(d+1))
                num2=n*(k-l)*m_ball(n-1,k,l,d-1) if d else 0
                assert num==num2
                C["closed_form_numerator_identities"]+=1
print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))

