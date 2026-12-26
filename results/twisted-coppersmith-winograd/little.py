#!/usr/bin/env python3
"""Exact checks for the little-tensor formulas and the equality obstruction."""

import itertools
import json
import random
from collections import Counter

from skew import eye, inv, mat, minus, prod, rank, tr


def apply(A, x, p):
    return [prod(row, x, p) for row in A]


def subtract(x, y, p):
    return [(u - v) % p for u, v in zip(x, y)]


def scale(a, x, p):
    return [a * u % p for u in x]


def wedge(x, y, p):
    return [[(u * v - y[i] * x[j]) % p for j, v in enumerate(y)]
            for i, u in enumerate(x)]


def slices(R):
    q = len(R)
    M = eye(q + 1)
    M[0][0] = 0
    S = []
    for i in range(q):
        X = [[0] * (q + 1) for _ in range(q + 1)]
        X[0][i + 1] = 1
        for j in range(q):
            X[j + 1][0] = R[i][j]
        S.append(X)
    return M, S


def koszul(R, p):
    n = len(R) + 1
    M, S = slices(R)
    T = [M] + S
    pairs = list(itertools.combinations(range(n), 2))
    F = [[(int(u == j) * T[i][b][c] - int(u == i) * T[j][b][c]) % p
          for u in range(n) for b in range(n)]
         for i, j in pairs for c in range(n)]
    return rank(F, p)


def small(counts):
    for q, p in ((2, 2), (2, 3), (2, 5), (3, 2)):
        for digits in itertools.product(range(p), repeat=q * q):
            R = [list(digits[i:i + q]) for i in range(0, q * q, q)]
            d = rank(R, p)
            k = rank(minus(tr(R), R, p), p)
            assert k % 2 == 0 and k <= 2 * d
            m = k // 2
            bound = q + 1 + m + int(d > m)
            value = koszul(R, p)
            assert q * q + q + d <= value <= q * bound
            if q == 2:
                # The 9-by-9 matrix also detects the full rank-five case.
                assert (value == 9) == (bound == 5)
            counts["exhaustive_twists"] += 1
            counts["minimal_twists"] += int(d == m)


def physical(R, x, u, w, p, counts):
    q = len(R)
    Rx = apply(R, x, p)
    s = prod(x, Rx, p)
    M, S = slices(R)
    if not s:
        return
    for i, a in enumerate(x):
        for j in range(q + 1):
            for k in range(q + 1):
                M[j][k] = (M[j][k] + a * S[i][j][k]) % p
    N = inv(M, p)
    row = [1] + u
    col = [1] + subtract(Rx, scale(s, w, p), p)
    X = [apply(tr(A), row, p) for A in S]
    Y = [apply(N, apply(A, col, p), p) for A in S]
    P = mat(X, tr(Y), p)
    omega = minus(tr(R), R, p)
    v = subtract(apply(R, u, p), apply(tr(R), x, p), p)
    assert minus(P, tr(P), p) == minus(omega, wedge(w, v, p), p)
    counts["little_slices"] += 1
    counts["little_pair_entries"] += q * q


def transport(m, p, rng, counts):
    """Section 2 factorization, with no restriction to a CW tensor."""
    q = 2 * m
    n = q + 1
    r = n + m

    def vec(k):
        return [rng.randrange(p) for _ in range(k)]

    A = [vec(m) for _ in range(n)]
    B = [vec(n) for _ in range(m)]
    U = [e + a for e, a in zip(eye(n), A)]
    V = minus(eye(n), mat(A, B, p), p) + B
    P = [scale(-1, a, p) for a in A] + eye(m)
    Qt = [scale(-1, b, p) + e
          for b, e in zip(B, minus(eye(m), mat(B, A, p), p))]
    assert mat(U, V, p) == eye(n)
    assert mat(P, Qt, p) == minus(eye(r), mat(V, U, p), p)
    diag = [vec(r) for _ in range(q)]
    X = [mat(U, [scale(d, row, p) for d, row in zip(ds, V)], p)
         for ds in diag]
    w = vec(n)
    Vw = apply(V, w, p)
    G = [apply(Qt, [d * y % p for d, y in zip(ds, Vw)], p) for ds in diag]

    def evaluate(row):
        y = apply(tr(U), row, p)
        F = [apply(tr(P), [-d * z % p for d, z in zip(ds, y)], p)
             for ds in diag]
        C = mat([apply(tr(Z), row, p) for Z in X],
                tr([apply(Z, w, p) for Z in X]), p)
        K = minus(C, tr(C), p)
        assert K == minus(mat(F, tr(G), p), mat(G, tr(F), p), p)
        counts["compression_entries"] += q * q
        return F, K

    F, K = evaluate(vec(n))
    F2, K2 = evaluate(vec(n))
    N = inv(K, p)
    if N is not None:
        Z = mat(N, F, p)
        assert mat(tr(G), Z, p) == eye(m)
        assert minus(F2, mat(K2, Z, p), p) == mat(G, mat(tr(F2), Z, p), p)
        counts[f"transport_F{p}"] += 1


def eliminate(m, p, counts):
    """Check coefficient equations as polynomials, even over F2."""
    n = 2 * m
    # Unknown columns are f(v), f(v'). Keeping degree one and every
    # degree-two monomial in ell avoids evaluation on too few field points.
    for j in range(n):
        v = [(i + 2) % p for i in range(n)]
        vp = subtract(v, eye(n)[j], p)
        equations = []
        for i in range(n):
            equations.append(scale(-1, eye(n)[i], p) + eye(n)[i])
            for k in range(i, n):
                row = [0] * (2 * n)
                for a, b in {(i, k), (k, i)}:
                    row[a] -= vp[b]
                    row[n + a] += v[b]
                equations.append(row)
        assert rank(equations, p) == 2 * n
        counts["coefficient_systems"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for the replay.")
    rng = random.Random(261226)
    counts = Counter()
    small(counts)
    for p in (2, 3, 5, 101):
        for q in range(1, 10):
            for _ in range(32):
                data = [[rng.randrange(p) for _ in range(q)] for _ in range(q + 3)]
                physical(data[:q], *data[q:], p, counts)
        for m in (1, 2, 3, 4):
            eliminate(m, p, counts)
            for _ in range(50):
                transport(m, p, rng, counts)
        assert counts[f"transport_F{p}"] > 0
    print(json.dumps(counts, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
