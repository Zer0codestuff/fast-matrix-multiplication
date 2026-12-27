#!/usr/bin/env python3
"""Exact finite replays for PROOF.md. All arithmetic is integral or rational."""
import sys

if sys.flags.optimize != 0:
    raise SystemExit("Verification requires assertions. Run without -O or -OO.")

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, gcd, prod


def dot(x, y):
    assert len(x) == len(y)
    return sum(a * b for a, b in zip(x, y))


def scalar_replay():
    # Fixed-point units of 1/q for deficits and all costs.
    q = 4
    cases = difficult = 0
    for t in range(2, 6):
        n = t + 1
        spectra = [v[::-1] for v in combinations_with_replacement(range(5), n)]
        for ds in product(range(q + 1), repeat=n):
            if sum(ds) < 2 * q:
                continue
            x = sum(ds[:t])
            assert x >= q and q - ds[t] <= x - q
            for lam in spectra:
                a = lam[t - 1]
                T = sum(lam[t - 1:]) * q
                b = lam[t] * ds[t]
                F = dot(lam, ds)
                D = F - T
                h = max(lam[i] * ds[i] - (lam[i] - a) * q for i in range(t))
                assert T <= a * x + b
                assert D >= sum((lam[i] - a) * ds[i] for i in range(t)) >= 0
                assert h >= 0
                if a * x > t * h:
                    difficult += 1
                    assert max(ds[:t]) < q
                    assert D * (t * q - x) >= x * (a * x - t * h)
                assert a * x <= t * h + (t - 1) * D
                assert F <= t * (D + b + h)
                prices = [T + (lam[i] - a) * q + F - b - lam[i] * ds[i]
                          for i in range(t)]
                assert min(prices) == 2 * F - (D + b + h)
                assert t * min(prices) <= (2 * t - 1) * F
                cases += 1
    assert difficult > 0
    print("Scalar certificates", cases, "including strict Cauchy branch", difficult)


def rotation(n, seed):
    v = [((seed + 2) * (i + 1) + i * i) % 11 + 1 for i in range(n)]
    return [[int(i == j) - Q(2 * v[i] * v[j], dot(v, v))
             for j in range(n)] for i in range(n)]


def transpose(A):
    return list(zip(*A))


def mm(A, B):
    cols = transpose(B)
    return [[dot(row, col) for col in cols] for row in A]


def gram(A):
    return mm(A, transpose(A))


def energy(A):
    return sum(dot(row, row) for row in A)


def diff(A, B):
    return [[x - y for x, y in zip(u, v)] for u, v in zip(A, B)]


def diagonal(values):
    return [[v * int(i == j) for j in range(len(values))]
            for i, v in enumerate(values)]


def rotated_replay():
    # Shape (d, e, f). A rank-r row comparator lies in the retained
    # second-mode space because its right basis lives in that product.
    count = 0
    e, f, s = 3, 3, 2
    for seed in range(6):
        W = rotation(e * f, seed)
        V = rotation(e, seed + 1)[:s]
        K = gram(transpose(V))
        Kfull = [[K[i // f][j // f] * int(i % f == j % f)
                  for j in range(e * f)] for i in range(e * f)]
        for d in (4, 6, 9):
            sig = sorted([(seed + j * 7) % 6 for j in range(d)], reverse=True)
            M = mm(diagonal(sig), W[:d])
            lam = [a * a for a in sig]
            assert gram(M) == diagonal(lam)
            for r in range(1, min(d, s * f + 1)):
                t = r + 1
                basis = [[V[a][j] * int(k == l) for j in range(e) for k in range(f)]
                         for a in range(s) for l in range(f)]
                rows = mm(rotation(s * f, seed + d)[:r], basis)
                assert gram(rows) == diagonal([1] * r)
                projector = gram(transpose(rows))
                Z = mm(M, projector)
                assert mm(Z, Kfull) == Z
                residual = diff(M, Z)
                F = energy(residual)
                deficits = [1 - sum(dot(row, u) ** 2 for u in rows) if val else 1
                            for row, val in zip(W, lam)]
                assert sum(1 - h for h in deficits) <= r
                assert F == dot(lam, deficits)
                prices = []
                for i in range(t):
                    kept = [j for j in range(t) if i != j]
                    B = [M[j] for j in kept]
                    X = mm(B, Kfull)
                    first = energy(M) - energy(B)
                    second = energy(diff(B, X))
                    assert first == sum(lam[r:]) + lam[i] - lam[r]
                    assert first + second == energy(M) - energy(X)
                    assert second <= F - lam[i] * deficits[i] - dot(lam[t:], deficits[t:])
                    prices.append(first + second)
                assert t * min(prices) <= (2 * t - 1) * F
                count += 1
    print("Rotated two-cut certificates", count)


def tied_replay():
    # The projector dropping a normalized Hadamard row is rational.
    H = [[1]]
    for t in (2, 4, 8, 16):
        H = [row + row for row in H] + [row + [-v for v in row] for row in H]
        assert gram(H) == diagonal([t] * t)
        for h in H:
            U = [[int(i == j) - Q(h[i] * h[j], t) for j in range(t)]
                 for i in range(t)]
            assert gram(U) == U and energy(U) == t - 1
            # Second unfolding, second mode indexed by j and center by k.
            B = [[U[i][j] * int(k == j) for i in range(t) for k in range(t)]
                 for j in range(t)]
            assert gram(B) == diagonal([Q(t - 1, t)] * t)
            assert t - energy(B) + Q(t - 1, t) == 2 - Q(1, t)
    print("Sharp tied examples at t = 2, 4, 8, 16")


def graph_replay():
    # Exhaust different discarded k-sets per leaf, including k=2.
    count = 0
    for n, k, p, offsets in [(6, 2, 3, (1, -1)), (6, 3, 2, (2, -2)),
                              (8, 2, 2, (1, 2, 3, 4, 5, 6, 7)),
                              (5, 2, 4, (1, -1))]:
        G = [[(i + a) % n for a in offsets] for i in range(n)]
        D = len(offsets)
        sets = list(map(frozenset, combinations(range(n), k)))
        vals = {S: [sum(u in S for u in row) for row in G] for S in sets}
        mx = max(sum(vals[S][v] for v in S) for S in sets)
        # eta = mx/(D*k) in soundness. Work in integer counts.
        for S, T in product(sets, repeat=2):
            assert sum(vals[S][v] for v in T) <= 6 * mx
            assert dot(vals[S], vals[T]) <= 6 * D * mx
        samples = [u for row in G for u in product(row, repeat=p)]
        assert len(samples) == n * D ** p
        best = len(samples)
        for choice in product(sets, repeat=p):
            hits = sum(any(u[j] in choice[j] for j in range(p)) for u in samples)
            independent = sum(prod(D - vals[S][v] for S in choice) for v in range(n))
            assert hits == len(samples) - independent
            assert hits >= p * k * D ** p - 6 * comb(p, 2) * mx * D ** (p - 1)
            best = min(best, hits)
            count += 1
        assert best <= k * D ** p + p * (D * k - mx) * D ** (p - 1)
        # Independent dense orthogonal projectors on the leaves.
        keep = [gram(transpose(rotation(n, j)[:n-k])) for j in range(p)]
        ds = [[U[i][i] for i in range(n)] for U in keep]
        assert all(sum(a) == n-k and all(0 <= z <= 1 for z in a) for a in ds)
        def captured():
            return sum(prod(ds[j][u[j]] for j in range(p)) for u in samples)
        initial = captured()
        for j in range(p):
            prev = captured()
            score = [0] * n
            for u in samples:
                score[u[j]] += prod(ds[h][u[h]] for h in range(p) if h != j)
            chosen = sorted(range(n), key=score.__getitem__, reverse=True)[:n-k]
            ds[j] = [int(i in chosen) for i in range(n)]
            assert captured() >= prev
        assert initial <= captured() <= len(samples) - best
    print("Indexed-star union choices", count)


def tucker_replay():
    # q may be any modulus larger than M with all differences units.
    # Check the proof's formula and enumerate a smaller valid modulus too.
    p, M = 5, 4
    for q in (factorial(p) * M + 1, 7):
        assert q > M and all(gcd(j, q) == 1 for j in range(1, p))
    triples = list(combinations(range(p), 3))
    pairs = list(combinations(range(p), 2))
    seen = {key: set() for key in triples}
    samples = [(u,) * p for u in (1, 0, 3, 2)]
    entries = []
    for w in range(M):
        counts = {key: set() for key in pairs}
        for a, b in product(range(q), repeat=2):
            tags = tuple((a + b*j + w*j*j) % q for j in range(1, p + 1))
            for key in pairs:
                counts[key].add(tuple(tags[j] for j in key))
            for key in triples:
                seen[key].add(tuple(tags[j] for j in key))
            entries.append(tuple(q*samples[w][j]+tags[j] for j in range(p)))
        assert all(len(s) == q*q for s in counts.values())
    assert all(len(s) == M*q*q for s in seen.values())
    drops = [gram(transpose(rotation(M*q, j)[:2*q])) for j in range(p)]
    frac = [[sum(U[z][z] for z in range(u*q, (u+1)*q))/q for u in range(M)]
            for U in drops]
    assert all(sum(row) == 2 for row in frac)
    for i, j in pairs:
        assert len({tuple(v[h] for h in range(p) if h not in (i, j))
                    for v in entries}) == len(entries)
        val = sum(drops[i][v[i]][v[i]] * drops[j][v[j]][v[j]] for v in entries)
        assert val == q*q * sum(frac[i][s[i]] * frac[j][s[j]] for s in samples)
    for p in range(2, 101):
        for b in range(p+1):
            assert int(b > 0) >= b - comb(b, 2)
        eps = Q(1, 2)
        eta = eps/(8*p*p)
        assert (p-eps)*(1+p*eta) < p-6*comb(p, 2)*eta
    print("Tucker tags", len(entries), "positions, all pairs and triples")


def inverse_small(A):
    if len(A) == 1:
        return [[Q(1, A[0][0])]]
    (a, b), (c, d) = A
    det = a*d-b*c
    assert det
    return [[Q(d, det), Q(-b, det)], [Q(-c, det), Q(a, det)]]


def hss_replay():
    # k=1, rank-one ordered sibling blocks. Use independent columns of
    # the exact sample in place of its QR basis. This preserves the fit.
    n, L, k = 16, 3, 1
    s, u = 4*k+1, 8*k+3
    O = [[(i+1)**j for j in range(s)] for i in range(n)]
    P = [[(i+2)**j for j in range(u)] for i in range(n)]
    D = [[10**35*(1+i+3*j) if i//2 == j//2 else 0 for j in range(n)]
         for i in range(n)]
    def level(i, j):
        return L+2-(i ^ j).bit_length()
    def sketch(M, depth):
        h = n >> depth
        Y = mm(M, O)
        V = mm(transpose(P), M)
        out = [[0]*n for _ in range(n)]
        for group in range(1 << depth):
            i, j = group*h, (group ^ 1)*h
            width = 2 if h > 2 and M != H else 1
            B = [row[:width] for row in Y[i:i+h]]
            C = mm(transpose(P[i:i+h]), B)
            Cpinv = mm(inverse_small(gram(transpose(C))), transpose(C))
            fit = mm(mm(B, Cpinv), [row[j:j+h] for row in V])
            for z, row in enumerate(fit):
                out[i+z][j:j+h] = row
        return out
    for d in range(1, L+1):
        H = [[(i+1)*(j+3) if level(i, j) == d else 0 for j in range(n)]
             for i in range(n)]
        A = diff(H, diff(diagonal([0]*n), D))
        for a in range(1, 9):
            tags = [(i//2+1)**a for i in range(n)]
            C = diff(mm(diagonal(tags), A), mm(A, diagonal(tags)))
            assert C == [[(tags[i]-tags[j])*H[i][j] for j in range(n)]
                         for i in range(n)]
            assert energy(C) > 0
            assert sketch(C, d) == C
            for other in range(1, L+1):
                if other != d:
                    assert all(not C[i][j] for i,j in product(range(n), repeat=2)
                               if level(i, j) == other)
        assert sketch(H, d) == H
        Y = mm(diff(A, H), O)
        for i in range(0, n, 2):
            B = O[i:i+2]
            fit = mm(mm(Y[i:i+2], transpose(B)), inverse_small(gram(B)))
            assert fit == [row[i:i+2] for row in D[i:i+2]]
    # The all-ones matrix is exact HSS and uses more than one level.
    assert {level(i,j) for i,j in product(range(n), repeat=2) if i//2 != j//2} == {1,2,3}
    for k in range(1, 257):
        s, u = 4*k+1, 8*k+3
        assert Q(2*k, s-2*k-1) == Q(s, u-s-1) == 1
        assert 16*(s+u+8) + 2*(s+u) + s <= 421*k
    assert Q(80, 24) < 4
    assert 2*(32+2) == 68 and 2*(8*8+2)*2*(1+68) == 18216
    print("HSS exact sketches at all three depths, eight tag families")


def bit_replay():
    for a, b in product(range(-8, 9), repeat=2):
        x, y = Q(a, 8), Q(b, 8)
        def unit(z):
            return ((1-z*z)/(1+z*z), 2*z/(1+z*z))
        v, w = unit(x), unit(y)
        assert dot(v, v) == dot(w, w) == 1
        assert sum((u-z)**2 for u,z in zip(v,w)) <= 4*(x-y)**2
    for J in range(1, 301):
        assert Q(1, J) - Q(1, 16*J*J) >= Q(1, 2*J)
    assert 10*Q(3, 2)+25 == 40 and Q(40, 100) < Q(1, 2)
    print("Rational rotation and precision constants")


if __name__ == "__main__":
    scalar_replay()
    rotated_replay()
    tied_replay()
    graph_replay()
    tucker_replay()
    bit_replay()
    hss_replay()
    print("PASS")
