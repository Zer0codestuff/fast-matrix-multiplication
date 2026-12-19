#!/usr/bin/env python3
"""Replay exact certificates. Python 3.9+, only the standard library."""
from collections import Counter
from itertools import product, combinations
from math import comb
import json


def allocations(weights, caps, degree):
    states = {0: ()}
    for w, c in zip(weights, caps):
        nxt = {}
        for d, e in states.items():
            for j in range(min(c,(degree-d)//w)+1):
                nxt.setdefault(d+w*j,e+(j,))
        states = nxt
    return states.get(degree)


def certificate(a,b,targets):
    # Source MM(a,b,b); in this mode target s has axes (a_s,b_s,c_s).
    if not all(x>0 for shape in targets for x in shape) or min(a,b)<1:
        raise ValueError("positive dimensions required")
    T=sum(x*min(y,z) for x,y,z in targets)
    p=T-a*(b-1)
    if T>a*b:
        return dict(a=a,b=b, T=T,p=p,gate="max_slice_rank")
    if p<=0:
        return dict(a=a,b=b,T=T,p=p,gate="inapplicable")
    weights=[y for x,y,z in targets if y==z]
    caps=[x//p for x,y,z in targets if y==z]
    e=allocations(weights,caps,b)
    return dict(a=a,b=b,T=T,p=p,degrees=weights,
                max_exponents=caps, feasible_exponents=e,
                gate="determinant_divisor" if e is None else "not_excluded")


def exact_square_only(a,b,targets):
    # Additional test for an actual restriction, not a border restriction.
    cert=certificate(a,b,targets)
    if cert["gate"]!="not_excluded" or any(y!=z for x,y,z in targets):
        return None
    d=a*b-cert["T"]
    # The other two modes each have codimension d, so a deleted block
    # forces the source pencil singular exactly when x*y>d.
    required=[int(x*y>d) for x,y,z in targets]
    caps=cert["max_exponents"]
    residual=b-sum(y*t for (x,y,z),t in zip(targets,required))
    possible=None if residual<0 or any(c<r for c,r in zip(caps,required)) else allocations(
        cert["degrees"],[c-r for c,r in zip(caps,required)],residual)
    return dict(required=required,residual_degree=residual,
                gate="exact_only" if possible is None else "not_excluded")


def old_tests(m,k,n):
    # Complete ordinary slice rank INTERVAL; dimensions of bounded linear
    # families; projective dimensions in BOTH directions; rank-one forcing.
    d=n*n-k*m*m
    def dtarget(R):
        h,l=divmod(R,k)
        return k*m*m-((k-l)*(m-h)**2+l*(m-h-1)**2)
    return dict(concise=d>=0,
        rank_interval=all((m*r+n-1)//n <= (m*r+2*d)//n
                          for r in range(k*m+1)),
        bounded_linear=all(m*r <= min(n,(m*r+2*d)//n)*n
                           for r in range(k*m+1)),
        section_codimension=all(k*m*m-dtarget(min(k*m,n*q//m)) <= (n-q)**2
                                for q in range(n+1)),
        target_locus_dimension=all(dtarget(r)<=n*n-(n-min(n,(m*r+2*d)//n))**2
                                   for r in range(k*m+1)),
        rank_one_forced_by_small_slack=m+2*d<2*n)


def old_brute(m,k,n):
    # Independent exhaustive enumeration of all matrix rank tuples.
    d=n*n-k*m*m
    rs=list(product(range(m+1),repeat=k))
    cod=lambda v:sum((m-r)**2 for r in v)
    return dict(concise=d>=0,
        rank_interval=all(any(m*sum(v)<=n*q<=m*sum(v)+2*d for q in range(n+1)) for v in rs),
        bounded_linear=all(m*sum(v)<=n*min(n,(m*sum(v)+2*d)//n) for v in rs),
        section_codimension=all(min(cod(v) for v in rs if m*sum(v)<=n*q)<=(n-q)**2
                                for q in range(n+1)),
        target_locus_dimension=all(k*m*m-cod(v)<=n*n-(n-min(n,(m*sum(v)+2*d)//n))**2 for v in rs),
        rank_one_forced_by_small_slack=m+2*d<2*n)


def count_minor_patterns(a,b,s):
    # For every block row and column multidegree, the possible nonzero
    # minors have equal occupancies; within each block any pair is possible.
    hist=Counter()
    for block in product(range(b+1),repeat=a):
        if sum(block)==s:
            multiplicity=1
            for j in block: multiplicity*=comb(b,j)**2
            hist[block.count(b)]+=multiplicity
    return dict(sorted(hist.items()))


def determinant(M):
    # Exact fraction-free elimination; pivot on rows. No external algebra.
    A=[list(row) for row in M]; n=len(A); sign=1; last=1
    for i in range(n-1):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None: return 0
        if j!=i: A[i],A[j]=A[j],A[i]; sign=-sign
        for j in range(i+1,n):
            for l in range(i+1,n):
                num=A[j][l]*A[i][i]-A[j][i]*A[i][l]
                assert num%last==0
                A[j][l]=num//last
        last=A[i][i]
    return sign*A[-1][-1]


def small_oracle():
    # Verify the predicted common determinant power after *dense*
    # compression. This finite arithmetic check is distinct from the proof.
    from random import Random
    rng=Random(55019); cases=0; nonzero=0
    for a,b in [(2,2),(2,3),(3,2),(3,3),(2,4)]:
        for s in range(a*(b-1)+1,a*b+1):
            p=s-a*(b-1)
            for _ in range(12):
                X=[[rng.randint(-5,5) for _ in range(b)] for _ in range(b)]
                h=determinant(X)
                L=[[rng.randint(-3,3) for _ in range(a*b)] for _ in range(s)]
                R=[[rng.randint(-3,3) for _ in range(s)] for _ in range(a*b)]
                M=[[sum(L[i][g*b+u]*X[u][v]*R[g*b+v][j]
                         for g in range(a) for u in range(b) for v in range(b))
                    for j in range(s)] for i in range(s)]
                z=determinant(M)
                assert (z==0 if h==0 else z%(h**p)==0)
                nonzero+=int(h!=0 and z!=0); cases+=1
    return dict(compressions=cases,nonzero=nonzero)


def run():
    six=certificate(6,6,[(4,4,4)]*2)
    assert six["gate"]=="determinant_divisor"
    base=old_tests(4,2,6)
    assert old_brute(4,2,6)==base and not base["rank_one_forced_by_small_slack"]
    assert all(v for k,v in base.items() if not k.startswith("rank_one"))
    hist=count_minor_patterns(6,6,32)
    assert min(hist)==2 and sum(hist.values())<=comb(36,32)**2
    checks=small_oracle()
    # Cross-check complete rank profiles and the second, degree-based DP.
    oracle_cases=0
    for m in range(1,5):
        for k in range(1,5):
            for n in range(m,3*m+1):
                if n*n<k*m*m: continue
                assert old_tests(m,k,n)==old_brute(m,k,n)
                oracle_cases+=1
    dc=0
    for (x1,y1),(x2,y2),p,b in product(product(range(1,5),range(1,5)),
            product(range(1,5),range(1,5)),range(1,5),range(1,10)):
        cs=[x1//p,x2//p]
        brute=any(y1*i+y2*j==b for i in range(cs[0]+1) for j in range(cs[1]+1))
        assert (allocations([y1,y2],cs,b) is not None)==brute
        dc+=1
    examples={}
    for m,k,n in [(2,2,3),(4,2,6),(13,3,23),(3,5,7),(4,7,11)]:
        examples[f"{k}xMM{m}_in_MM{n}"]={"new_gate":certificate(n,n,[(m,m,m)]*k),
                                          "controls":old_tests(m,k,n)}
    # Positive exact block-diagonal restriction (u dimensions shared, v,w disjoint).
    assert certificate(5,5,[(2,2,2),(3,3,3)])["gate"]!="determinant_divisor"
    return dict(equation="sum_s b_s e_s=b,  0<=e_s<=floor(a_s/p), for square slice blocks only",
                main_example=six,main_minor_full_block_histogram=hist,main_controls=base,
                exact_dense_oracle=checks,rank_profile_oracle_cases=oracle_cases,
                knapsack_oracle_cases=dc,examples=examples)


if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
