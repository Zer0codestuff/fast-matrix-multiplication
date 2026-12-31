#!/usr/bin/env python3
import itertools as I
import json
from fractions import Fraction
from math import comb

counts = dict(pattern_edges=0, edge_intersections=0, role_neighbors=0, support_outers=0, support_checks=0, host_masks=0, shadow_pairs=0, tuple_events=0, probability_checks=0, constant_checks=0, power_guards=0)
def tick(k,n=1): counts[k]+=n

def make_F(r):
    A=[tuple((i,j) for j in range(1,i+1)) for i in range(1,r+1)]
    role=tuple((i,0) for i in range(1,r+1))
    P=[(role[i],)+A[i] for i in range(r)]
    E=frozenset(role)
    F={frozenset(t) for t in I.product(*P) if sum(v[1]==0 for v in t)<=1}|{E}
    return A,role,P,E,F

pattern=[]
for r in range(3,8):
    A,role,P,E,F=make_F(r)
    assert all(len(e)==r for e in F)
    tick('pattern_edges',len(F))
    local={}
    # Full E-versus-e intersections, and an actual distinct r-1 overlap
    # witness for every non-special edge. Distinct r-sets cannot exceed r-1.
    for e in F-{E}:
        k=len(e&E); assert k<=1; tick('edge_intersections')
        x=next(v for v in e if v[1]>0 and v[0]>=2)
        y=next(v for v in A[x[0]-1] if v!=x)
        witness=(e-{x})|{y}
        assert witness in F and witness!=e and len(witness&e)==r-1
        tick('edge_intersections')
        local[e]=r-1
    local[E]=max(len(e&E) for e in F-{E})
    assert local[E]==1 and min(local.values())==1
    assert all(local[e]==r-1 for e in F if e!=E)
    if r<=5:
        # Independent literal maximum over all pairs at small orders.
        check={e:0 for e in F}
        for a,b in I.combinations(F,2):
            k=len(a&b);check[a]=max(check[a],k);check[b]=max(check[b],k)
            tick('edge_intersections')
        assert local==check
    old=F-{E}
    shadow={frozenset(pair) for e in old for pair in I.combinations(e,2)}
    for i,part in enumerate(A):
        for x in part:
            for j,a in enumerate(role):
                assert (frozenset((x,a)) in shadow)==(i!=j)
                tick('role_neighbors')
    others=list(I.product(*A[1:]))
    for u in range(r+2):
        above=[('B',v) for v in range(u)]
        host={frozenset((v,)+t) for v in above for t in others}
        tick('support_outers',len(host))
        for v in above:
            assert all(frozenset((v,)+t) in host for t in others)
            tick('support_checks',len(others))
        if u>=r+1:
            # Map actual F classes of size 2,...,r to A_2,...,A_r,
            # and largest class of size r+1 to distinct support vertices.
            mapping={x:y for src,dst in zip(P,A[1:]+[tuple(above[:r+1])]) for x,y in zip(src,dst)}
            assert len(mapping)==sum(map(len,P)) and len(set(mapping.values()))==len(mapping)
            for edge in F:
                assert frozenset(mapping[v] for v in edge) in host
                tick('support_checks')
    pattern.append(dict(r=r, vertices=sum(map(len,P)), edges=len(F), L=sum(map(len,A[1:]))))
assert pattern[0]['vertices']==9 and pattern[0]['edges']==18 and pattern[0]['L']==5

# Actual small arbitrary hosts (not allegedly saturated) and finite event bounds.
n=5;r=3
allE=list(I.combinations(range(n),r)); pairs=list(I.combinations(range(n),2)); tapes=list(I.permutations(range(n),r))
for mask in range(1<<len(allE)):
    H={frozenset(e) for j,e in enumerate(allE) if mask>>j&1};m=len(H)
    adj=[set() for _ in range(n)]
    for x,y in pairs:
        if any(x in e and y in e for e in H):adj[x].add(y);adj[y].add(x)
        tick('shadow_pairs')
    deg=list(map(len,adj));assert sum(deg)<=r*(r-1)*m
    tick('host_masks')
    A=sum(any(y in adj[x] for x,y in I.combinations(t,2)) for t in tapes)
    assert Fraction(A,len(tapes))<=Fraction(comb(r,2)*sum(deg),n*(n-1));tick('probability_checks')
    tick('tuple_events',len(tapes))
    for D in (Fraction(1,2),Fraction(1),Fraction(3,2),Fraction(2),Fraction(3),Fraction(4),Fraction(5)):
        C={i for i,d in enumerate(deg) if d>D};low=set(range(n))-C
        assert len(C)*D<=sum(deg)
        B=sum(any((adj[x]&adj[y]&low) for x,y in I.combinations(t,2)) for t in tapes)
        exact=Fraction(comb(r,2)*sum(deg[x]*(deg[x]-1) for x in low),n*(n-1))
        assert Fraction(B,len(tapes))<=exact<=Fraction(comb(r,2)*sum(deg),n*(n-1))*D
        tick('probability_checks',3);tick('tuple_events',len(tapes))

for r in range(3,151):
    L=r*(r+1)//2-1
    c=Fraction(1,1000*r**6)
    A=r**4*c
    B=Fraction(1,100)
    C=r**2*(100*r**6*c*c)**L
    assert A==Fraction(1,1000*r*r) and C<=Fraction(1,10000) and A+B+C<1
    assert Fraction(1,2*L)<=1
    tick('constant_checks',5)
    for n in ((r,r+1,100,999,10000,1<<64) if r<=36 else (r,r+1)):
        if n<r:continue
        # m < c n^(1+1/(2L)) iff (m/c)^(2L)<n^(2L+1).
        # Test exact cancellation without computing any irrational powers.
        for m in (1,max(1,n//(1000*r**6)),max(1,n//(2000*r**6))):
            left=(m/c)**(2*L)
            right=n**(2*L+1)
            theta=Fraction(m,n)
            assert ((100*r**6*theta*theta)**L/n < (100*r**6*c*c)**L)==(left<right)
            tick('power_guards')
print(json.dumps(dict(patterns=pattern,checks=counts,total=sum(counts.values()),status='PASS'),sort_keys=True,indent=2))
