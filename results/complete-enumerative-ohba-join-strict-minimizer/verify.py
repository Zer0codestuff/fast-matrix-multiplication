#!/usr/bin/env python3
"""Exact finite proof controls. No graph solver or input data."""
from itertools import combinations, product
from math import comb, factorial
from collections import Counter, defaultdict
from fractions import Fraction
import json

counts = Counter()

def fall(a, t):
    if t < 0 or a < t:
        return 0
    z = 1
    for j in range(t):
        z *= a-j
    return z

def all_subsets(u):
    return [frozenset(c) for s in range(len(u)+1) for c in combinations(u,s)]

def injections(rows):
    if any(not a for a in rows):
        return 0
    return sum(len(set(f)) == len(f) for f in product(*[sorted(a) for a in rows]))

def ext_count(rows, S, r):
    p=len(rows); q=p+r; s=len(S)
    residual=[a-S for a in rows]
    E=injections(residual)
    counts["literal_clique_extension_instances"] += 1
    counts["literal_clique_extension_candidate_tuples"] += __import__('math').prod(map(len,residual))
    if s <= r:
        k=sum(not S<=a for a in rows)
        B=fall(q-s,p)
        assert E>=B and E*(r-s+1)>=B*(r-s+1+k)
        counts["ordinary_and_bonus_product_checks"] += 2
    else:
        h=s-r
        k=sum(len(a&S)<=r for a in rows)
        if h<=p and k>=h:
            assert E*comb(p,h)>=factorial(p)*comb(k,h)
            counts["extra_color_product_checks"] += 1
        elif h==1:
            assert k==0
            counts["zero_good_row_checks"] += 1
    return E

# Actual short lists with all subsets of the used-color universe.
for q in range(1,5):
    u=tuple(range(q+2))
    pool=[frozenset(x) for x in combinations(u,q)]
    subsets=all_subsets(u)
    for p in range(1,q+1):
        r=q-p
        if q<=3:
            paths=product(pool,repeat=p)
        else:
            paths=([pool[(z*(i+3)+i*i+z//(i+1))%len(pool)] for i in range(p)]
                   for z in range(96))
        for rows in paths:
            for S in subsets:
                ext_count(rows,S,r)

def eq_partition(f):
    b=defaultdict(list)
    for i,c in enumerate(f):
        b[c].append(i)
    return tuple(sorted(tuple(v) for v in b.values()))

def partitions(n):
    if n==0:
        yield ()
        return
    for f in product(range(n),repeat=n):
        if f[0]!=0:
            continue
        if any(f[i]>max(f[:i])+1 for i in range(1,n)):
            continue
        yield eq_partition(f)

def independent_partition(pi,edges):
    block={v:j for j,b in enumerate(pi) for v in b}
    return all(block[u]!=block[v] for u,v in edges)

def proper(f,edges):
    return all(f[u]!=f[v] for u,v in edges)

def colorings(L,edges):
    return [f for f in product(*[sorted(a) for a in L]) if proper(f,edges)]

def intersection(L,B):
    return frozenset.intersection(*(L[v] for v in B))

# All small core graphs/list assignments, actual proper colorings with equality partitions.
# Count actual full joined assignments separately from summing extensions.
for n in range(1,4):
    pairs=list(combinations(range(n),2))
    all_pi=list(partitions(n))
    assert len(set(all_pi))==len(all_pi)
    for bits in range(1<<len(pairs)):
        edges=[e for j,e in enumerate(pairs) if bits>>j&1]
        pi0=[a for a in all_pi if independent_partition(a,edges)]
        chi=min(map(len,pi0))
        for q in (2,3):
            pool=[frozenset(p) for p in combinations(range(q+1),q)]
            for L in product(pool,repeat=n):
                literal=colorings(L,edges)
                family=Counter(map(eq_partition,literal))
                counts["physical_core_list_instances"]+=1
                counts["literal_core_candidate_tuples"]+=q**n
                for pi in pi0:
                    s=len(pi)
                    inter=[intersection(L,B) for B in pi]
                    N=injections(inter)
                    assert N==family[pi]
                    d=[q-len(a) for a in inter]
                    if s<=q and all(len(a)>=s for a in inter):
                        assert fall(q,s)-N <= sum(d)*q**(s-1)
                        counts["actual_partition_deficit_checks"]+=1
                    counts["literal_partition_count_checks"]+=1
                for p in range(1,q):
                    r=q-p
                    for rows in product(pool,repeat=p):
                        direct_edges=edges+[(u,n+i) for u in range(n) for i in range(p)]
                        direct_edges+=list(combinations(range(n,n+p),2))
                        A=sum(proper(c,direct_edges) for c in product(*[sorted(a) for a in (*L,*rows)]))
                        counts["literal_join_candidate_tuples"]+=q**(n+p)
                        E=0
                        for f in literal:
                            E+=ext_count(rows,frozenset(f),r)
                        assert A==E
                        counts["complete_join_double_counts"]+=1
                        if r>=chi:
                            pi_r=[pi for pi in pi0 if len(pi)<=r]
                            baseline=sum(fall(q-p,len(pi)) for pi in pi_r)
                            D0=all(len(intersection(L,B))==q for pi in pi_r for B in pi)
                            if D0:
                                assert E>=fall(q,p)*baseline
                                if len(set((*L,*rows)))!=1:
                                    assert E>fall(q,p)*baseline
                                    counts["strict_zero_deficit_join_checks"]+=1
                                else:
                                    assert E==fall(q,p)*baseline
                                    counts["constant_list_join_equalities"]+=1

# Actual split witnesses across near lists with varying rows, including literal duplicate check.
# All core graphs here can be taken edgeless; the independent partitions are physical.
def split_controls(n,q,L,pi,B,rows):
    s=len(pi); d=q-len(intersection(L,B))
    assert d>0 and len(B)>=2
    assert all(2*n*len(a-b)<q for a,b in combinations(L,2))
    U=frozenset.union(*(L[v] for v in B))
    F=set()
    # Full target family, no reference-row restriction.
    for v in B:
        blocks=[(v,),tuple(w for w in B if w!=v)]+[A for A in pi if A!=B]
        inter=[intersection(L,A) for A in blocks]
        for colors in product(*[sorted(a) for a in inter]):
            if len(set(colors))!=s+1:
                continue
            f=[None]*n
            for A,c in zip(blocks,colors):
                for w in A:
                    f[w]=c
            F.add(tuple(f))
    counts["literal_split_family_members"]+=len(F)
    K=0
    for C in rows:
        assert (len(B)-1)*len(U-C)>=d
        counts["actual_union_row_deficiency_guards"]+=1
        generated=Counter()
        for c in sorted(U-C):
            v=min(v for v in B if c in L[v])
            block2=[tuple(w for w in B if w!=v)]+[A for A in pi if A!=B]
            inter=[intersection(L,A)-{c} for A in block2]
            for labels in product(*[sorted(a) for a in inter]):
                if len(set(labels))!=s:
                    continue
                f=[None]*n; f[v]=c
                for A,a in zip(block2,labels):
                    for w in A:
                        f[w]=a
                generated[tuple(f)]+=1
        for f,mul in generated.items():
            assert mul<=2 and f in F and not frozenset(f)<=C
            counts["physical_split_witness_checks"]+=1
        G=sum(not frozenset(f)<=C for f in F)
        assert G>=len(generated)
        assert Fraction(G)>=Fraction(d,2*n)*Fraction(q,4)**s
        K+=G
        counts["split_per_row_incidence_checks"]+=2
    assert Fraction(K)>=len(rows)*Fraction(d,2*n*4**n)*q**s
    counts["split_aggregate_incidence_checks"]+=1

for n,q in [(2,12),(3,16),(4,18)]:
    A=frozenset(range(q))
    for mode in range(3):
        L=[]
        for v in range(n):
            if (v+mode)%3==0:
                L.append(frozenset((A-{(v+mode)%q})|{q+v}))
            else:
                L.append(A)
        rows=[A, frozenset((A-{0})|{q}),frozenset(range(q,2*q))]
        for pi in partitions(n):
            if len(pi)>3:
                continue
            for B in pi:
                if len(B)>=2 and len(intersection(L,B))<q:
                    split_controls(n,q,L,pi,B,rows)

# Actual far-mark rows: count all literal assignments to the split independent blocks.
# Clique row multiplicities allow direct incidence counts without enumerating large clique colorings.
def far_controls(n,q,L,p,r,rows_by_mult,pi):
    assert q==p+r and q>=8*n*n and n>=2
    assert any(2*n*len(a-b)>=q for a,b in combinations(L,2))
    by=defaultdict(list)
    for C,m in rows_by_mult:
        M=tuple(v for v in range(n) if 4*n*len(L[v]-C)>=q)
        assert M
        by[M].append((C,m))
    M,I=max(by.items(),key=lambda z:sum(m for _,m in z[1]))
    assert sum(m for _,m in I)*2**n>=p
    blocks=[(v,) for v in M]+[tuple(v for v in A if v not in M) for A in pi]
    blocks=[A for A in blocks if A]
    s=len(blocks); ell=len(M)
    inter=[intersection(L,A) for A in blocks]
    assert all(4*len(a)>=3*q for a in inter[ell:])
    b=Fraction(1,2*(16*n)**n)
    mass=0; good=0; total=0; individual=[0 for _ in I]
    for f in product(*[sorted(a) for a in inter]):
        if len(set(f))!=s:
            continue
        total+=1
        hits=[]
        for j,(C,m) in enumerate(I):
            yes=all(c not in C for c in f[:ell])
            if yes:
                individual[j]+=1
                hits.append(m)
            counts["literal_far_row_incidence_checks"]+=1
        k=sum(hits); mass+=k; good+=k>=b*p
    assert total<=q**s
    for c in individual:
        assert Fraction(c)>=Fraction(q,8*n)**s
        counts["far_per_row_count_guards"]+=1
    assert mass>=2*b*p*q**s and good>=b*q**s
    counts["far_aggregate_and_high_good_guards"]+=2
    counts["physical_far_block_colorings"]+=total

for n in (2,3,4):
    q=8*n*n; r=1; p=q-r
    A=frozenset(range(q)); B=frozenset(range(q,2*q))
    C=frozenset((A-{0,1})|{2*q,2*q+1})
    for mode in (0,1):
        # n4 remains two blocks, while n3 also tests multiple marked singletons.
        L=tuple(B if v==0 or (n==3 and mode==1 and v==1) else A for v in range(n))
        rows=[(A,p//2),(C,p-p//2)]
        if mode==1:
            rows=[(A,p//3),(C,p//3),(B,p-2*(p//3))]
        far_controls(n,q,L,p,r,rows,(tuple(range(n)),))

# Exact guards over a large range; no floating point.
for n in range(2,401):
    P=(100*n)**(6*n); R=8*n*n+2
    b=Fraction(1,2*(16*n)**n); c=Fraction(1,2*n*4**n)
    assert R<=9*n*n and b>=Fraction(1,(32*n)**n)
    assert P>R and P>=8*n*n and b*P>=2*n
    assert b*b*P/R>R**n and b*b*P/2>R**n
    assert P>2*2**n*n**(n+1)/c
    counts["explicit_integer_guard_checks"]+=8
# Factorial telescopes: actual scalar finite product comparisons for all regimes.
for p in range(1,25):
    for r in range(0,20):
        q=p+r
        for s in range(0,r+1):
            B=fall(q-s,p)
            assert B*fall(q,s)==fall(q,p)*fall(r,s)
            for k in range(p+1):
                prod=fall(q-s,p-k)*fall(q-s+1-(p-k),k)
                assert prod*(r-s+1)==B*(r-s+k+1)
                counts["exact_greedy_bonus_product_identities"]+=1
        for h in range(1,p+1):
            for k in range(h,p+1):
                prod=fall(p-h,p-k)*factorial(k)
                assert prod*comb(p,h)==factorial(p)*comb(k,h)
                counts["exact_extra_color_product_identities"]+=1
print(json.dumps({"result":"PASS","controls":dict(sorted(counts.items())),"total_recorded_controls":sum(counts.values())},
                 sort_keys=True,indent=2))
