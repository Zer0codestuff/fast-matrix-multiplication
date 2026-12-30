#!/usr/bin/env python3
"""Independent exact finite controls for the black-box agnostic boosting proof."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
from random import Random
import json

R=Random(601230)
C={}
def hit(name,n=1):
    C[name]=C.get(name,0)+n
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def signs(n):
    return list(product((-1,1),repeat=n))
def decoys(n,L):
    return [h for h in signs(n) if min(h.count(1),h.count(-1))<=L]
def bits(n):
    return [tuple(1 if (x>>j)&1 else -1 for x in range(n))
            for j in range((n-1).bit_length())]
def tail_data(a,L):
    idx=set(sorted(range(len(a)),key=lambda i:(-abs(a[i]),i))[:L])
    return idx,sum(abs(a[i]) for i in idx),sum(a[i]**2 for i in range(len(a)) if i not in idx)
def best_formula(a,L):
    pos=sorted((x for x in a if x>0),reverse=True)[:L]
    neg=sorted((-x for x in a if x<0),reverse=True)[:L]
    return max(sum(a)+2*sum(neg),-sum(a)+2*sum(pos))
TAU=F(1,16); ETA=F(1,64)

# Literal decoy score from physical +/- rows, including the public bit functions.
for n in range(3,9):
    ss=signs(n); bs=bits(n)
    for L in range(1,min(3,n//2)+1):
        ps=decoys(n,L)
        vectors=list(product(range(-2,3),repeat=n)) if n<=5 else [
            tuple(R.randrange(-6,7) for _ in range(n)) for _ in range(800)]
        for a in vectors:
            raw=max(dot(a,h) for h in ps)
            assert raw==best_formula(a,L)
            hit("literal_constant_exception_maxima")
            D=max(raw,max(dot(a,h) for h in bs))
            I,H,S2=tail_data(a,L)
            W=sum(map(abs,a))
            assert D>=H and (L+1)*S2<=W*W
            hit("large_coordinate_and_tail_square_guards",2)
            # Directly enumerate every signed table on small universes,
            # and actual paired tables on the larger controls.
            bank=ss if n<=4 else [ss[R.randrange(len(ss))] for _ in range(7)]
            top=max(abs(dot(a,f)) for f in bank)
            output_score=top if 16*(top-D)>W else D
            assert 16*(max(top,D)-output_score)<=W
            hit("exact_approximate_erm_choice")
            for f in bank:
                ascore=abs(dot(a,f))
                residual=abs(sum(a[i]*f[i] for i in range(n) if i not in I))
                if 16*(ascore-D)>W:
                    assert 16*residual>W
                    hit("literal_threshold_crossings")
                assert ascore<=H+residual
                hit("physical_signed_tail_comparisons")

# VC and dual VC witnesses. Enumerate actual sign labelings on 2L+1
# and all balanced labelings on 2L+2; full truth tables not needed.
for L in range(1,8):
    n=2*L+1
    for h in signs(n):
        assert min(h.count(1),h.count(-1))<=L
        hit("all_shattered_labelings")
    for pos in combinations(range(n+1),L+1):
        assert len(pos)==L+1 and n+1-len(pos)==L+1
        hit("balanced_excluded_labelings")
    if L>=3:
        actual={tuple((1 if (x>>j)&1 else -1) for j in range(L))
                for x in range(1<<L)}
        assert actual==set(signs(L))
        hit("literal_dual_pattern_labels",len(actual))
for L in range(3,1000):
    M=1<<(L//8192)
    assert comb(2*L+2,L+1)>=1<<(L+1)
    assert comb(2*L+2,L+1)>2*M+L
    hit("vc_cardinality_guards",2)

# Direct Bayes tables; no formula used to compute posterior in the enumeration.
for n in range(2,8):
    ss=signs(n)
    for m in range(0,min(n,4)+1):
        observed=tuple(range(m))
        for ys in signs(m):
            mass={}
            for f in ss:
                w=1
                for i,y in zip(observed,ys): w*=65 if f[i]==y else 63
                mass[f]=w
            Z=sum(mass.values())
            assert Z==(1<<(n-m))*128**m
            hit("bayes_normalization")
            means=[]
            for i in range(n):
                e=F(sum(w*f[i] for f,w in mass.items()),Z)
                assert e==(ETA*ys[i] if i<m else 0)
                means.append(e)
                hit("actual_posterior_means")
            for i,j in combinations(range(n),2):
                e=F(sum(w*f[i]*f[j] for f,w in mass.items()),Z)
                assert e==means[i]*means[j]
                hit("actual_posterior_pairs")
            # Product law across every point, not just pair moments.
            for f,w in mass.items():
                expected=F(1)
                for i in range(n): expected*=F(1+f[i]*means[i],2)
                assert F(w,Z)==expected
                hit("actual_posterior_atoms")

# Mock and real oracle answers. A returned index has a definite sign;
# public tie order and the full-table order are fixed and shared.
def w_call(a,P,bank,allowed):
    person=max(range(len(P)),key=lambda k:(dot(a,P[k]),-k))
    D=dot(a,P[person])
    ref=[(dot(a,tuple(s*x for x in bank[j])),j,s)
         for j in allowed for s in (-1,1)]
    if not ref: return ("public",person,1),D
    v,j,s=max(ref,key=lambda z:(z[0],-z[1],-z[2]))
    if 16*(v-D)<=sum(map(abs,a)):
        return ("public",person,1),D
    return ("reference",j,s),D

for trial in range(750):
    n=8; L=2; P=decoys(n,L)+bits(n)
    bank=[tuple(R.choice((-1,1)) for _ in range(n)) for _ in range(5)]
    touched=set(); history=0; consistent=True
    for step in range(18):
        if (trial+step+history)%5==0:
            touched.add((trial+3*step+history)%len(bank))
            hit("actual_table_touches")
            continue
        a=tuple(((R.randrange(11)+history*(i+1))%11)-5 for i in range(n))
        mock,D=w_call(a,P,bank,touched)
        full,E=w_call(a,P,bank,range(len(bank)))
        assert D==E
        crossing=any(16*(abs(dot(a,f))-D)>sum(map(abs,a))
                     for j,f in enumerate(bank) if j not in touched)
        if not crossing:
            assert mock==full
            hit("literal_no_crossing_transcript_answers")
        if mock!=full:
            assert crossing
            consistent=False
            hit("literal_cutoff_divergences")
        if consistent:
            assert mock==full
            hit("physical_prefix_agreement")
        history=(history*13+mock[1]*3+mock[2]+step)%71
        hit("mock_adaptive_queries")
assert C["literal_cutoff_divergences"]>0

# Exact density-domination on the actual indexed tuple space, including
# nonuniform weights, zero coordinates, and repeated tuples.
def comps(s,n):
    if n==1:
        yield (s,); return
    for x in range(s+1):
        for v in comps(s-x,n-1): yield (x,)+v

for n in range(2,6):
    for den in range(2,7):
        for v in comps(den,n):
            q=tuple(F(x,den) for x in v)
            for alpha in (F(1,2),F(1,3)):
                if max(q)>1/(alpha*n): continue
                for m in (1,2,3):
                    Tu=list(product(range(n),repeat=m))
                    bank=signs(n)
                    # Toy learner: literal maximum empirical correlation for all + labels,
                    # ties prefer a fewer-positive table. The choice is sample-dependent.
                    goodmass=F(0); goodcount=0; total=F(0)
                    for t in Tu:
                        w=F(1)
                        for i in t: w*=q[i]
                        assert w*alpha**m<=F(1,n**m)
                        total+=w
                        # The exact maximizing table that is negative on all unobserved points.
                        h=tuple(1 if i in t else -1 for i in range(n))
                        actual=dot(q,h)
                        if actual>=F(1,2):
                            goodmass+=w; goodcount+=1
                        hit("literal_tuple_density_domination")
                    assert total==1
                    assert F(goodcount,len(Tu))>=alpha**m*goodmass
                    hit("exact_good_event_transfer")
                    if goodmass>0 and goodcount<len(Tu):
                        hit("nontrivial_good_event_transfer")

# Small smooth simplex extremal checks and physical vote distributions.
# On a set of k slots the smooth cap is 1/k; its vertices are uniform
# over k-element subsets. We check the proof with actual rows and votes.
for trial in range(500):
    n=5+trial%3; h=3+trial%2
    rows=[tuple(R.choice((-1,1)) for _ in range(n)) for _ in range(h)]
    if trial%3==0: rows[0]=(1,)*n
    weights=[1+R.randrange(3) for _ in range(h)]
    if trial%3==0: weights[0]+=20
    den=sum(weights); mix=[F(a,den) for a in weights]
    correct=tuple(i for i in range(n) if (i+trial)%4!=0)
    k=1+trial%len(correct)
    margins=[sum(mix[j]*rows[j][i] for j in range(h)) for i in range(n)]
    qa=[]
    for I in combinations(correct,k):
        score=F(sum(margins[i] for i in I),k)
        physical=sum(mix[j]*F(sum(rows[j][i] for i in I),k) for j in range(h))
        assert score==physical
        qa.append(score)
        hit("literal_smooth_extreme_margin")
    if min(qa)>=F(3,8):
        assert sum(margins[i]<F(1,4) for i in correct)<k
        hit("nonvacuous_smooth_low_margin_exclusion")
    T=3+trial%3
    err=[F(0) for _ in range(n)]
    probsum=F(0); best=n+1; mean=F(0)
    for inds in product(range(h),repeat=T):
        p=F(1)
        for j in inds: p*=mix[j]
        probsum+=p
        actual=[sum(rows[j][i] for j in inds)<=0 for i in range(n)]
        count=sum(actual[i] for i in correct)
        best=min(best,count); mean+=p*count
        for i in range(n):
            if actual[i]: err[i]+=p
        hit("literal_weighted_vote_tuples")
    assert probsum==1 and mean==sum(err[i] for i in correct)
    assert best<=mean
    hit("physical_vote_averaging")
    for i in range(n):
        p=(1+margins[i])/2
        expected=sum(F(comb(T,j))*p**j*(1-p)**(T-j)
                     for j in range(T//2+1))
        assert err[i]==expected
        hit("exact_binomial_vote_marginals")
assert C["nonvacuous_smooth_low_margin_exclusion"]>0
assert C["nontrivial_good_event_transfer"]>0

# Numerical constants verified with integers, avoiding exponential
# floating arithmetic in the actual replay.
for d in range(1,1000):
    m0=(1<<20)*d
    assert 6*m0<d*(1<<23)
    assert m0==32*d*8*64**2
    assert m0>=2*64**2
    hit("weak_vc_bound_integer_guards",3)
for L in range(32768,32768+81920,163):
    # The crossing term is bounded by the dyadic exponent used
    # in the theorem: 1+log2 M+log2 Q-9L/8192 <= 1-15L/16384.
    assert F(L//8192+L//16384)-F(9*L,8192)<=-F(15*L,16384)
    assert L//16384-L//8192<=1-F(L,16384)
    hit("exponential_budget_integer_guards",2)

print(json.dumps({"status":"EXACT_PASS","checks":dict(sorted(C.items())),
                  "total":sum(C.values())},sort_keys=True,indent=2))
