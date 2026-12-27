#!/usr/bin/env python3
"""Finite exact checks supporting the analytic SparseStack proof."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import comb
import json, random

rng = random.Random(2612271341)
counts = Counter()


def ceil(x):
    return -(-x.numerator // x.denominator)


def physical(z, qs, eps, full=False):
    # Compact sparse integer columns BEFORE the common normalization sqrt(z).
    parents = [g for g,q in enumerate(qs) for _ in range(q)]
    d = len(parents)
    assert d > 0 and len(qs) == z
    rows = [defaultdict(dict) for _ in range(z)]
    phases = [[rng.choice((-1,1)) for _ in range(d+1)] for g in range(z)]
    orient = [1] + [phases[g][0]*phases[g][j] for j,g in enumerate(parents,1)]
    for g in range(z):
        rows[g][0][0] = phases[g][0]
        for j,h in enumerate(parents,1):
            rows[g][0 if h == g else j][j] = phases[g][j]
    gram = defaultdict(int)
    for bank in rows:
        for col in bank.values():
            for i,a in col.items():
                for j,b in col.items():
                    gram[i,j] += a*b
    for i in range(d+1):
        for j in range(d+1):
            want = z if i == j else int(i == 0 or j == 0 or parents[i-1] == parents[j-1])
            assert gram[i,j]*orient[i]*orient[j] == want
            counts['literal_oriented_gram_entries'] += 1
    # Root/unnormalized all-leaf indicator: exact rational compression congruence.
    ll = sum(gram[i,j]*orient[i]*orient[j] for i in range(1,d+1) for j in range(1,d+1))
    rl = sum(gram[0,j]*orient[j] for j in range(1,d+1))
    assert ll == d*z + sum(q*(q-1) for q in qs)
    assert rl == d
    det = eps*(F(ll,z) - d*(1-eps)) - F(rl,z)**2
    criterion = d > eps**2*z*z + eps*z*F(sum(q*(q-1) for q in qs), d)
    assert (det < 0) == criterion
    counts['literal_shifted_determinants'] += 1
    nonzero = set(q for q in qs if q)
    if len(nonzero) == 1:
        q = nonzero.pop()
        x = [F(1)] + [-F(orient[j],1)/(eps*z+q-1) for j in range(1,d+1)]
        sq_input = sum(t*t for t in x)
        sq_output = sum(sum(a*x[j] for j,a in col.items())**2 for bank in rows for col in bank.values())/z
        assert (sq_output < (1-eps)*sq_input) == criterion
        counts['literal_partial_rayleigh_witnesses'] += 1
        if full:
            assert all(qg == q for qg in qs)
            x = [F(1)] + [F(-orient[j],q) for j in range(1,d+1)]
            for bank in rows:
                assert sum(a*x[j] for j,a in bank[0].items()) == 0
            sq_input = sum(t*t for t in x)
            sq_output = sum(sum(a*x[j] for j,a in col.items())**2 for bank in rows for col in bank.values())/z
            assert sq_output/sq_input == F(z-1,z+q)
            counts['literal_full_rayleigh_witnesses'] += 1

# Variable branch geometries, partial equal-size stars and full-cancellation stars.
for z in range(1,13):
    for eps in (F(1,8), F(1,5), F(3,10), F(1,2), F(7,8)):
        qs = [rng.randrange(4) for _ in range(z)]
        if not any(qs): qs[0]=1
        physical(z, qs, eps)
        d = rng.randrange(1,z+1)
        q = rng.randrange(1,4)
        physical(z, [q]*d+[0]*(z-d), eps)
        alpha = 1-eps
        q = ceil(2*z/alpha)
        # Avoid a large dense Gram in the finite physical checker; exact larger
        # scalar guards below use the same algebraic witness.
        if z*q <= 120:
            physical(z, [q]*z, eps, True)
        assert F(z-1,z+q) < alpha
        counts['full_threshold_guards'] += 1

# Exact rational large-parameter guards, including both sides of the theta split.
for eps in (F(1,8),F(1,9),F(1,10),F(1,16),F(1,31),F(1,100),F(1,300),F(1,877),F(1,1024)):
    for z in range(1,1025):
        theta, h = eps*eps*z, eps*eps*z*z
        if theta >= F(1,16):
            q = ceil(16*theta)
            d = z*q
            assert d <= 32*h
            assert q*(1-eps) > theta
            assert d > h + eps*z*(q-1)
            counts['high_theta_exact_guards'] += 1
            if z<=40 and d<=80: physical(z,[q]*z,eps)
        else:
            d = ceil(16*h)
            assert d<=z and d<=16*h+1 and d>h
            if d>=2: assert d<=32*h
            else: assert h<=F(1,16)
            counts['low_theta_exact_guards'] += 1
            if z<=40 and d<=80: physical(z,[1]*d+[0]*(z-d),eps)

# Literal allocation count, binomial marginal, expectation of number of good buckets.
for N in range(2,8):
    for b in range(2,5):
        occ = Counter()
        good_tot = Counter()
        partitions = defaultdict(list)
        for hsh in product(range(b),repeat=N):
            c = tuple(hsh.count(i) for i in range(b))
            occ[c[0]] += 1
            partitions[c].append(hsh)
            for q in range(1,N+1):
                good_tot[q] += sum(t>=q for t in c)
            counts['literal_hash_allocations'] += 1
        for q in range(N+1):
            assert occ[q] == comb(N,q)*(b-1)**(N-q)
            counts['literal_binomial_marginals'] += 1
            if q:
                assert good_tot[q] == b*sum(occ[i] for i in range(q,N+1))
                counts['literal_good_bucket_expectations'] += 1
        # Every labelled assignment with this vector of counts is equiprobable.
        # A uniformly selected q-subset of root-bucket occupants has equal mass
        # on every q-subset of the entire reservoir; conditional reduced-count
        # identities check one external leaf and two external leaves.
        for c,hshs in partitions.items():
            U=max(c)
            for g in range(b):
                for q in range(1,min(c[g],N-2)+1):
                    mass = Counter(); pair = Counter(); root = Counter()
                    for hsh in hshs:
                        labels = tuple(i for i,t in enumerate(hsh) if t==g)
                        for L in combinations(labels,q):
                            # Since the number of occupant choices is the same
                            # under every hsh, raw integer counts suffice.
                            mass[L] += 1
                            ext = tuple(i for i in range(N) if i not in L)
                            pair[L] += hsh[ext[0]] == hsh[ext[1]]
                            root[L] += hsh[ext[0]] == g
                    assert len(mass)==comb(N,q)
                    assert len(set(mass.values()))==1
                    cp = list(c); cp[g]-=q
                    same = F(sum(v*(v-1) for v in cp),(N-q)*(N-q-1))
                    inroot = F(cp[g],N-q)
                    for L,w in mass.items():
                        assert F(pair[L],w) == same <= F(U-1,N-q-1)
                        assert F(root[L],w) == inroot <= F(U,N-q)
                        counts['conditional_partition_pair_and_root_cells'] += 1
                    counts['conditional_uniform_subset_checks'] += 1

# Independent uniform subsets and their exact duplicate probability bound.
for N in range(4,9):
    for q,r in product(range(1,4),repeat=2):
        if q+r>N: continue
        a=list(combinations(range(N),q)); b=list(combinations(range(N),r))
        bad = sum(bool(set(L)&set(M)) for L in a for M in b)
        assert F(bad,len(a)*len(b)) == 1-F(comb(N-q,r),comb(N,r))
        assert F(bad,len(a)*len(b)) <= F((q+r)**2,2*N)
        counts['independent_duplicate_bounds'] += 1

# Literal test-root selection from frozen good counts, without label information.
for z in range(1,7):
    for rep in range(6):
        b=3
        N=6
        bp = [tuple(rng.randrange(b) for _ in range(N)) for i in range(z)]
        q=rng.randrange(1,4)
        c=[tuple(v.count(j) for j in range(b)) for v in bp]
        f=[sum(v>=q for v in a) for a in c]
        for d in range(1,z+1):
            actual=sum(sum(c[g][h]>=q for g,h in enumerate(x))>=d for x in product(range(b),repeat=z))
            poly=[1]
            for a in f:
                nxt=[0]*(len(poly)+1)
                for i,v in enumerate(poly):
                    nxt[i]+=v*(b-a); nxt[i+1]+=v*a
                poly=nxt
            assert actual==sum(poly[d:])
            p=F(actual,b**z)
            # Exact no-success law for three independent roots, by independent
            # root-tape weights; first-success choices never look at labels.
            assert sum(p*(1-p)**t for t in range(3))==1-(1-p)**3
            counts['literal_root_success_and_independence_cells']+=1

for N in range(1,121):
    for q in range(1,N+1):
        assert comb(N,q)*q**q>=N**q
        counts['exact_binomial_coefficient_guards']+=1

print(json.dumps(dict(sorted(counts.items())),indent=2,sort_keys=True))
