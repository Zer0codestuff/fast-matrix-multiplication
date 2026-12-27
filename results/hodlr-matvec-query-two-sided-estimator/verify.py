#!/usr/bin/env python3
"""Deterministic checks for PROOF.md (RE-03 upper bound). Standard library only.

Exact checks: constants, coverage, mask probabilities. Numerical checks: the
deterministic lemma, the estimator, and the algorithm at experimental widths.
Numerical checks do not certify the expectation bounds; the proofs do.
"""
import sys

if sys.flags.optimize or not __debug__:
    sys.stderr.write("verify.py: refusing to run with -O or -OO (assertions disabled)\n")
    raise SystemExit(2)

import itertools
import math
import os
import random
from fractions import Fraction as F

C2 = 183000
BASE, ROUND_COEF = 2740, 2650


# ---------------------------------------------------------------- linear algebra
def zeros(m, n):
    return [[0.0] * n for _ in range(m)]


def tr(A):
    return [list(c) for c in zip(*A)]


def mul(A, B):
    if not A or not B or not B[0]:
        return zeros(len(A), len(B[0]) if B else 0)
    Bt = list(zip(*B))
    return [[sum(map(float.__mul__, r, c)) for c in Bt] for r in A]


def add(A, B, s=1.0):
    return [[x + s * y for x, y in zip(a, b)] for a, b in zip(A, B)]


def scale(A, s):
    return [[x * s for x in r] for r in A]


def sub(A, I, J):
    return [[A[i][j] for j in J] for i in I]


def fro2(A):
    return sum(x * x for r in A for x in r)


def gauss(rng, m, n):
    return [[rng.gauss(0.0, 1.0) for _ in range(n)] for _ in range(m)]


def svd(A):
    """One-sided Jacobi. Returns columns U_i, values s_i (descending), columns V_i."""
    m, n = len(A), len(A[0])
    if m < n:
        U, s, V = svd(tr(A))
        return V, s, U
    a = tr(A)
    v = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(60):
        done = True
        for p in range(n - 1):
            for q in range(p + 1, n):
                x, y = a[p], a[q]
                al, be = sum(map(float.__mul__, x, x)), sum(map(float.__mul__, y, y))
                ga = sum(map(float.__mul__, x, y))
                if ga == 0.0 or abs(ga) <= 1e-14 * math.sqrt(al * be):
                    continue
                done = False
                z = (be - al) / (2.0 * ga)
                t = math.copysign(1.0, z) / (abs(z) + math.sqrt(1.0 + z * z))
                c = 1.0 / math.sqrt(1.0 + t * t)
                sn = c * t
                a[p], a[q] = ([c * f - sn * g for f, g in zip(x, y)],
                              [sn * f + c * g for f, g in zip(x, y)])
                x, y = v[p], v[q]
                v[p], v[q] = ([c * f - sn * g for f, g in zip(x, y)],
                              [sn * f + c * g for f, g in zip(x, y)])
        if done:
            break
    s = [math.sqrt(sum(map(float.__mul__, c, c))) for c in a]
    order = sorted(range(n), key=lambda i: -s[i])
    top = s[order[0]] if n else 0.0
    U = [[x / s[i] for x in a[i]] if s[i] > 1e-13 * top and s[i] > 0 else [0.0] * m
         for i in order]
    return U, [s[i] if s[i] > 1e-13 * top else 0.0 for i in order], [v[i] for i in order]


def op(A):
    return svd(A)[1][0] if A and A[0] else 0.0


def trunc(A, k):
    if not A or not A[0]:
        return A
    U, s, V = svd(A)
    out = zeros(len(A), len(A[0]))
    for u, x, w in list(zip(U, s, V))[:k]:
        for i, ui in enumerate(u):
            f = ui * x
            if f:
                row = out[i]
                for j, wj in enumerate(w):
                    row[j] += f * wj
    return out


def tail2(A, k):
    return sum(x * x for x in svd(A)[1][k:]) if A and A[0] else 0.0


def orth(A):
    U, s, _ = svd(A)
    return tr([u for u, x in zip(U, s) if x > 0]) if s and s[0] > 0 else [[] for _ in A]


def lstsq(G, Y):
    """G^+ Y for full column rank G, by modified Gram-Schmidt."""
    q, Rm = [], []
    for c in tr(G):
        c, row = c[:], []
        for w in q:
            d = sum(map(float.__mul__, w, c))
            row.append(d)
            c = [x - d * y for x, y in zip(c, w)]
        nr = math.sqrt(sum(x * x for x in c))
        row.append(nr)
        q.append([x / nr for x in c])
        Rm.append(row)
    B = mul(q, Y)
    r = len(q)
    X = [None] * r
    for i in range(r - 1, -1, -1):
        x = B[i][:]
        for j in range(i + 1, r):
            f = Rm[j][i]
            x = [a - f * b for a, b in zip(x, X[j])]
        X[i] = [a / Rm[i][i] for a in x]
    return X


# ---------------------------------------------------------------- estimator (3.1)
def groups(Y, G):
    """Orthonormal column lists for the increments P_0, P_1-P_0, ..., P_G-P_{G-1}."""
    U, s, _ = svd(Y)
    U = [u for u, x in zip(U, s) if x > 0]
    cut = [0] + [2 ** g for g in range(G + 1)]
    return [U[cut[i]:cut[i + 1]] for i in range(G + 1)]


def left_proj(U, X):
    """U U' X with U a list of columns."""
    if not U:
        return zeros(len(X), len(X[0]))
    return mul(tr(U), mul(U, X))


def right_proj(X, V):
    return tr(left_proj(V, tr(X)))


def combine(DF, DB, gl, gr):
    """Estimator (3.1) in the group decomposition."""
    G = len(gl) - 1
    X = zeros(len(DF), len(DF[0]))
    for g in range(G + 1):
        upto = [u for q in gl[:g + 1] for u in q]
        X = add(X, right_proj(left_proj(upto, DB), gr[g]))
        if g:
            below = [v for q in gr[:g] for v in q]
            X = add(X, right_proj(left_proj(gl[g], DF), below))
    allL = [u for q in gl for u in q]
    allR = [v for q in gr for v in q]
    a = left_proj(allL, DB)
    X = add(X, add(a, right_proj(a, allR), -1.0))
    b = right_proj(DF, allR)
    return add(X, add(b, left_proj(allL, b), -1.0))


def estimate(sk, I, J, N):
    """sk holds the four sketches with rows indexed by position."""
    O0R, P0R, Om, OmR, Ps, PsR = sk
    G = int(math.floor(math.log2(N / 16)))
    gl = groups([O0R[i] for i in I], G)
    gr = groups([P0R[j] for j in J], G)
    DF = scale(mul([OmR[i] for i in I], tr([Om[j] for j in J])), 1.0 / N)
    DB = scale(mul([Ps[i] for i in I], tr([PsR[j] for j in J])), 1.0 / N)
    return combine(DF, DB, gl, gr), DF, DB


# ---------------------------------------------------------------- oracle and algorithm
class Oracle:
    def __init__(self, A):
        self._A, self._At, self.n, self.count = A, tr(A), len(A), 0

    def fwd(self, X):
        self.count += len(X[0])
        return mul(self._A, X)

    def bwd(self, X):
        self.count += len(X[0])
        return mul(self._At, X)


def blocks(n, level):
    m = n >> level
    out = []
    for p in range(0, n, 2 * m):
        a, b = list(range(p, p + m)), list(range(p + m, p + 2 * m))
        out += [(a, b), (b, a)]
    return out


def masked_gauss(rng, n, N, active):
    act = set(active)
    return [[rng.gauss(0, 1) for _ in range(N)] if i in act else [0.0] * N for i in range(n)]


def sketches(orc, H, rows, cols, N, rng):
    n, Ht = orc.n, tr(H)
    O0 = masked_gauss(rng, n, N, cols)
    O0R = add(orc.fwd(O0), mul(H, O0), -1.0)
    P0 = masked_gauss(rng, n, N, rows)
    P0R = add(orc.bwd(P0), mul(Ht, P0), -1.0)
    Om = masked_gauss(rng, n, N, cols)
    OmR = add(orc.fwd(Om), mul(H, Om), -1.0)
    Ps = masked_gauss(rng, n, N, rows)
    PsR = add(orc.bwd(Ps), mul(Ht, Ps), -1.0)
    return O0R, P0R, Om, OmR, Ps, PsR


def masked_round(orc, H, k, t0, t, N, rng):
    n = orc.n
    m = n >> t
    S = {i for p in range(0, n, m) if rng.random() < 0.5 for i in range(p, p + m)}
    Sc = [i for i in range(n) if i not in S]
    if not S or not Sc:
        return 1  # empty or full mask: nothing to query, round skipped
    sk = sketches(orc, H, Sc, sorted(S), N, rng)
    for l in range(t0 + 1, t + 1):
        for Ib, Jb in blocks(n, l):
            I, J = [i for i in Ib if i not in S], [j for j in Jb if j in S]
            if I and J:
                X, _, _ = estimate(sk, I, J, N)
                new = trunc(add(sub(H, I, J), X), k)
                for a, i in enumerate(I):
                    for b, j in enumerate(J):
                        H[i][j] = new[a][b]
    return 0


def new_level(orc, H, k, l, s, t, rng):
    n = orc.n
    Ht = tr(H)
    bl = blocks(n, l)
    for side in (0, 1):
        part = bl[side::2]
        Om = masked_gauss(rng, n, s, [j for _, J in part for j in J])
        Ps = masked_gauss(rng, n, t, [i for I, _ in part for i in I])
        Y = add(orc.fwd(Om), mul(H, Om), -1.0)
        Z = add(orc.bwd(Ps), mul(Ht, Ps), -1.0)
        for I, J in part:
            Q = orth([Y[i] for i in I])
            if not Q[0]:
                continue
            X = lstsq(mul(tr([Ps[i] for i in I]), Q), tr([Z[j] for j in J]))
            new = mul(Q, X)
            for a, i in enumerate(I):
                for b, j in enumerate(J):
                    H[i][j] = new[a][b]


def extend(orc, H, k, t0, w, par, rng):
    if w == 1:
        new_level(orc, H, k, t0 + 1, par["s"], par["t"], rng)
        return 0
    a = (w + 1) // 2
    skipped = extend(orc, H, k, t0, a, par, rng)
    skipped += extend(orc, H, k, t0 + a, w - a, par, rng)
    for _ in range(par["rounds"]):
        skipped += masked_round(orc, H, k, t0, t0 + w, par["N"], rng)
    return skipped


def cost_formula(h, k, par):
    def rounds(w):
        if w == 1:
            return 0
        a = (w + 1) // 2
        return rounds(a) + rounds(w - a) + par["rounds"]
    return h * 2 * (par["s"] + par["t"]) + 4 * par["N"] * rounds(h) + 4 * k + 1 + 4 * par["Nf"]


def opt2(A, k, h):
    return sum(tail2(sub(A, I, J), k) for l in range(1, h + 1) for I, J in blocks(len(A), l))


def run(A, k, L, par, rng):
    """Returns the pilot error, the proper output, and the count incl. skipped rounds."""
    n, h = len(A), L - 1
    orc = Oracle(A)
    H = zeros(n, n)
    skipped = extend(orc, H, k, 0, h, par, rng)
    off = sum(fro2(add(sub(A, I, J), sub(H, I, J), -1.0))
              for l in range(1, h + 1) for I, J in blocks(n, l))
    p = 4 * k + 1
    Om = gauss(rng, n, p)
    Y = add(orc.fwd(Om), mul(H, Om), -1.0)
    diag = [list(range(a, a + 2 * k)) for a in range(0, n, 2 * k)]
    for I in diag:
        D = tr(lstsq(tr([Om[i] for i in I]), tr([Y[i] for i in I])))
        for a, i in enumerate(I):
            for b, j in enumerate(I):
                H[i][j] = D[a][b]
    N = par["Nf"]
    sk = sketches(orc, H, range(n), range(n), N, rng)
    B = zeros(n, n)
    for l in range(1, h + 1):
        for I, J in blocks(n, l):
            X, _, _ = estimate(sk, I, J, N)
            new = trunc(add(sub(H, I, J), X), k)
            for a, i in enumerate(I):
                for b, j in enumerate(J):
                    B[i][j] = new[a][b]
    Om, OmR = sk[2], sk[3]
    for I in diag:
        D = scale(mul([OmR[i] for i in I], tr([Om[j] for j in I])), 1.0 / N)
        for a, i in enumerate(I):
            for b, j in enumerate(I):
                B[i][j] = H[i][j] + D[a][b]
    return off, B, orc.count + 4 * par["N"] * skipped


# ---------------------------------------------------------------- checks
def check_constants():
    # Lemma 3.2: 68*2 + 64/8 + 4/e < 146
    assert 32 * 2 + 2 + F(32, 16) == 68
    assert 2 * 68 + 8 + 4 / math.e < 146
    # Lemma 3.3 at d <= N/16, N >= 16
    for e in range(4, 14):
        N = 2 ** e
        for g in range(0, e - 3):
            d = 2 ** g
            assert F(2 * d + 8, N) <= F(10 * d, N)
            assert F(8 * d * d + 128, N * N) <= F(17, 2) * F(d, N)
            assert (math.sqrt(N) + math.sqrt(d)) ** 2 + 1 <= 1.625 * N + 1e-9
    assert 8 * 10 + 2 * F(17, 2) == 97
    assert 2 * 97 + 2 * F(29, 8) <= 208 and F(29, 8) == 2 + F(13, 8)
    # Proposition 3.1
    back = F(13, 2) + 208 * (1 + 2 * 146)
    fwd = F(13, 2) + 208 * 146
    bias = 146 * 32
    assert back == F(121901, 2) and fwd == F(60749, 2) and bias == 4672
    assert 3 * max(back, fwd + bias) <= C2
    # (2.1): 5xy <= x^2 + 6.25 y^2, then Lemma 4.1
    assert 7 + F(25, 4) == F(53, 4)
    assert F(53, 4) * 2 * C2 / F(ROUND_COEF * C2) <= F(1, 100)
    # Lemma 5.1
    al = be = F(1, 35)
    for k in (1, 2, 7, 100):
        s = 36 * k + 1
        t = 36 * s + 1
        assert F(k, s - k - 1) == al and F(s, t - s - 1) == be
        assert 2 * (s + t) == 2664 * k + 76 <= BASE * k
    assert (1 + al) * (1 + be) <= F(106, 100) and al * (1 + be) + be <= F(6, 100)
    # Proposition 6.1
    ka, th, q = F(9), F(6, 100), F(76, 100)
    geo = sum(q ** r for r in range(6))
    assert q ** 6 < F(1928, 10000) and geo < F(3364, 1000)
    assert q ** 6 * (1 + th) * ka + 2 * geo <= F(857, 100) <= ka
    assert q ** 6 * (2 * th + th * th) + geo / 100 <= F(575, 10000) <= th
    # negative control: five rounds do not close the recursion with these constants
    g5 = sum(q ** r for r in range(5))
    assert q ** 5 * (2 * th + th * th) + g5 / 100 > th
    # Section 7
    assert 24 * ROUND_COEF * C2 <= F(117, 10) * 10 ** 9
    K = F(25 * 10 ** 5) * C2
    assert K == 457500000000
    lead = 30 / math.sqrt(2.5e6)
    assert lead + 252 / 2.5e6 / 2 + 54 / float(K) <= 0.02
    print("constants: PASS (C2=%d, K=%d)" % (C2, K))


def check_cost():
    N1 = 24 * ROUND_COEF * C2

    def cost(w):
        if w == 1:
            return BASE
        a = (w + 1) // 2
        return cost(a) + cost(w - a) + N1 * w
    for h in range(1, 400):
        c = 0 if h == 1 else (h - 1).bit_length()
        assert 2 ** c >= h and (h == 1 or 2 ** (c - 1) < h)
        assert cost(h) <= BASE * h + 11700000000 * h * c
    for L in range(2, 300):
        h, c = L - 1, (L - 2).bit_length() if L > 2 else 0
        for ie in (2.0001, 3, 10, 1000):
            for k in (1, 5):
                Q = BASE * k * h + 1.17e10 * k * h * c + 4 * k + 1 \
                    + 4 * math.ceil(4.575e11 * k * L * ie * ie)
                assert Q <= 2e12 * (k * L * math.log2(L) + k * L * ie * ie)
                U = L * math.log2(L) + L * ie * ie
                V = L * ie + ie * ie
                assert U / V <= math.log2(L) / ie + min(L, ie) + 1e-9
    print("cost recursion and Corollary 2 ratio: PASS")


def check_truncation(rng):
    worst, count = 0.0, 0
    for trial in range(2500):
        r, m = rng.randint(1, 6), rng.randint(1, 6)
        p = min(r, m)
        k = rng.randint(1, p)
        U, _, V = svd(gauss(rng, r, m))
        kind = trial % 3
        if kind == 0:
            s = [10 ** rng.uniform(-3, 3) for _ in range(p)]
        elif kind == 1:
            s = [1 + 0.05 * rng.random() for _ in range(p)]
        else:
            s = [1e4] * (k - 1) + [1 + 0.02 * rng.random() for _ in range(p - k + 1)]
        s.sort(reverse=True)
        C = [[sum(U[q][i] * s[q] * V[q][j] for q in range(p)) for j in range(m)] for i in range(r)]
        E = gauss(rng, r, m)
        if rng.random() < 0.4:
            E = [[E[i][0] * E[0][j] for j in range(m)] for i in range(r)]
        E = scale(E, 10 ** rng.uniform(-3, 1))
        tau = math.sqrt(sum(x * x for x in s[k:]))
        g = math.sqrt(k) * op(E)
        lhs = fro2(add(C, trunc(add(C, E), k), -1.0)) - tau * tau
        rhs = 5 * tau * g + 7 * g * g
        assert lhs <= rhs + 1e-9 * (s[0] ** 2 + g * g)
        if rhs > 1e-9 * s[0] ** 2:
            worst = max(worst, lhs / rhs)
        count += 1
    assert worst > 0.1
    print("truncation lemma: PASS (%d instances, worst ratio %.3f)" % (count, worst))


def check_combinatorics(rng):
    for G in range(0, 8):
        inf = G + 1
        seen = {}
        for g in range(G + 1):
            for a in range(g + 1):
                seen[a, g] = seen.get((a, g), 0) + 1
        for a in range(G + 1):
            seen[a, inf] = seen.get((a, inf), 0) + 1
        for g in range(1, G + 1):
            for b in range(g):
                seen[g, b] = seen.get((g, b), 0) + 1
        for b in range(G + 1):
            seen[inf, b] = seen.get((inf, b), 0) + 1
        want = set(itertools.product(range(G + 2), repeat=2)) - {(inf, inf)}
        assert set(seen) == want and all(v == 1 for v in seen.values())
    for _ in range(2000):
        s = sorted((10 ** rng.uniform(-4, 4) for _ in range(rng.randint(1, 200))), reverse=True)
        tot = sum(2 ** g * s[2 ** g] for g in range(9) if 2 ** g < len(s))
        assert tot <= 2 * sum(s) * (1 + 1e-12)
    for t in (1, 2, 3):
        nodes = 2 ** t
        for u, v in itertools.permutations(range(nodes), 2):
            hit = sum(1 for m in range(2 ** nodes) if not m >> u & 1 and m >> v & 1)
            assert 4 * hit == 2 ** nodes
    for L in range(2, 7):
        n = 2 ** L
        hits = [[0] * n for _ in range(n)]
        for l in range(1, L + 1):
            rows = [i for I, _ in blocks(n, l) for i in I]
            cols = [j for _, J in blocks(n, l) for j in J]
            assert sorted(rows) == sorted(cols) == list(range(n))
            for I, J in blocks(n, l):
                for i in I:
                    for j in J:
                        hits[i][j] += 1
        assert all(hits[i][j] == (i != j) for i in range(n) for j in range(n))
    print("coverage, dyadic sums, mask probability, block partition: PASS")


def check_estimator(rng):
    n, N = 48, 64
    I, J = list(range(24)), list(range(24, 48))
    top = 0.0
    control = 0.0
    for name, rank in (("flat", None), ("rank-1", 1), ("rank-4", 4)):
        R = gauss(rng, n, n) if rank is None else mul(gauss(rng, n, rank), gauss(rng, rank, n))
        S = (fro2([R[i] for i in I]) + fro2(sub(R, range(n), J))) / N
        Rt, Rb = tr(R), sub(R, I, J)
        acc = [0.0, 0.0, 0.0]
        reps = 5
        for _ in range(reps):
            O0, P0, Om, Ps = (gauss(rng, n, N) for _ in range(4))
            sk = (mul(R, O0), mul(Rt, P0), Om, mul(R, Om), Ps, mul(Rt, Ps))
            for q, X in enumerate(estimate(sk, I, J, N)):
                acc[q] += op(add(X, Rb, -1.0)) ** 2 / S / reps
        print("  %-7s mean op error^2 / S: two-sided %.2f, forward %.2f, backward %.2f"
              % (name, acc[0], acc[1], acc[2]))
        top = max(top, acc[0])
        if rank == 1:
            control = min(acc[1], acc[2]) / acc[0]
    assert top <= 8.0          # far below the proved constant C2
    assert control >= 3.0      # one-sided estimators are much worse on coherent noise
    print("two-sided estimator: PASS")


def check_masking(rng):
    n, t = 32, 2
    m = n >> t
    A = gauss(rng, n, n)
    big = [r[:] for r in A]
    for p in range(0, n, m):
        for i in range(p, p + m):
            for j in range(p, p + m):
                big[i][j] = 1e6 * rng.gauss(0, 1)
    S = set(range(0, m)) | set(range(2 * m, 3 * m))
    x = masked_gauss(rng, n, 3, S)
    a, b = Oracle(A).fwd(x), Oracle(big).fwd(x)
    assert all(a[i] == b[i] for i in range(n) if i not in S)
    y = masked_gauss(rng, n, 3, [i for i in range(n) if i not in S])
    a, b = Oracle(A).bwd(y), Oracle(big).bwd(y)
    assert all(a[i] == b[i] for i in S)
    z = gauss(rng, n, 1)
    a, b = Oracle(A).fwd(z), Oracle(big).fwd(z)
    assert max(abs(p[0] - q[0]) for p, q in zip(a, b)) > 1e3
    print("masked queries ignore unknown diagonal blocks: PASS")


def instance(rng, n, k, L, sig, noise):
    """sig[l], noise[l]: Frobenius energies of rank-k signal and dense tail on level l."""
    A = zeros(n, n)
    for l in range(1, L):
        bl = blocks(n, l)
        for I, J in bl:
            m = len(I)
            for amp, X in ((sig[l], mul(gauss(rng, m, k), gauss(rng, k, m))),
                           (noise[l], gauss(rng, m, m))):
                f = math.sqrt(amp / len(bl) / fro2(X)) if amp else 0.0
                for a, i in enumerate(I):
                    for b, j in enumerate(J):
                        A[i][j] += f * X[a][b]
    for p in range(0, n, 2 * k):
        for i in range(p, p + 2 * k):
            for j in range(p, p + 2 * k):
                A[i][j] = rng.gauss(0, 1)
    return A


def check_algorithm(rng):
    k, L = 1, 5
    n, h = k * 2 ** L, L - 1
    par = {"s": 6, "t": 18, "N": 64, "rounds": 3, "Nf": 512}
    lv = range(L)
    cases = [
        ("balanced tails", [9.0] * L, [1.0] * L),
        ("large upper tail, tiny lower signal", [1e-3] * L, [0, 1.0, 0, 0, 0]),
        ("large upper tail, exact lower levels", [0, 0, 1.0, 1.0, 1.0], [0, 1.0, 0, 0, 0]),
        ("huge finer signal, small coarse tail", [10.0 ** (3 * l) for l in lv], [1.0] * L),
        ("huge coarse signal, small fine tail", [10.0 ** (12 - 3 * l) for l in lv],
         [0, 0, 0, 0, 1.0]),
        ("weak signals at the noise scale", [0.3] * L, [1.0, 1.0, 0.1, 0.1, 0.1]),
    ]
    for name, sig, noise in cases:
        A = instance(rng, n, k, L, sig, noise)
        O = opt2(A, k, h)
        off, B, cnt = run(A, k, L, par, rng)
        assert cnt == cost_formula(h, k, par)
        for l in range(1, h + 1):
            for I, J in blocks(n, l):
                X = sub(B, I, J)
                assert tail2(X, k) <= 1e-18 * fro2(X)
        e2 = fro2(add(A, B, -1.0))
        print("  %-38s pilot/OPT^2 %.3f   output/OPT^2 %.4f" % (name, off / O, e2 / O))
        assert off <= 9 * O and O * (1 - 1e-9) <= e2 <= 1.25 * O
    A = instance(rng, n, k, L, [10.0 ** (2 * l) for l in lv], [0.0] * L)
    off, B, _ = run(A, k, L, par, rng)
    assert fro2(add(A, B, -1.0)) <= 1e-16 * fro2(A)
    print("  exact HODLR input: recovered, relative error^2 %.1e"
          % (fro2(add(A, B, -1.0)) / fro2(A)))
    print("algorithm through a counting oracle (experimental widths): PASS")


def check_text():
    here = os.path.dirname(os.path.abspath(__file__))
    for name in ("PROOF.md", "verify.py"):
        with open(os.path.join(here, name), encoding="utf-8") as f:
            assert chr(0x2014) not in f.read(), name
    print("no em dashes: PASS")


def main():
    check_constants()
    check_cost()
    check_combinatorics(random.Random(11))
    check_truncation(random.Random(12))
    check_estimator(random.Random(13))
    check_masking(random.Random(14))
    check_algorithm(random.Random(15))
    check_text()
    print("ALL CHECKS PASSED (partial result: RE-03 remains open)")


if __name__ == "__main__":
    main()
