#!/usr/bin/env python3
"""Deterministic checks for PROOF.md (RE-03, universal two-sided split).

Standard library only, fixed seeds.  Run: python3 -IB verify.py
The numerical parts test identities and inequalities on finite instances.
They do not replace the proofs.
"""
import sys

if sys.flags.optimize or not __debug__:
    sys.stderr.write("refusing to run under -O or -OO\n")
    raise SystemExit(2)

import itertools
import math
import random
from fractions import Fraction as Fr

COUNT = 0


def check(cond, msg):
    global COUNT
    COUNT += 1
    if not cond:
        sys.stderr.write("FAIL: " + msg + "\n")
        raise SystemExit(1)


def done(name):
    print("ok  " + name, flush=True)


# ---------- small dense linear algebra ----------
def mul(A, B):
    Bt = list(zip(*B))
    return [[sum(map(lambda x, y: x * y, r, c)) for c in Bt] for r in A]


def tr(A):
    return [list(c) for c in zip(*A)]


def add(A, B, s=1.0):
    return [[x + s * y for x, y in zip(r, q)] for r, q in zip(A, B)]


def scale(A, s):
    return [[s * x for x in r] for r in A]


def fro2(A):
    return sum(x * x for r in A for x in r)


def eye(n):
    return [[float(i == j) for j in range(n)] for i in range(n)]


def gauss(rng, m, n):
    return [[rng.gauss(0, 1) for _ in range(n)] for _ in range(m)]


def orth(M):
    """Orthonormal basis of the column span (columns), modified Gram-Schmidt."""
    out = []
    for c in tr(M):
        v = list(c)
        for _ in range(2):
            for q in out:
                s = sum(x * y for x, y in zip(q, v))
                v = [x - s * y for x, y in zip(v, q)]
        nr = math.sqrt(sum(x * x for x in v))
        if nr > 1e-9:
            out.append([x / nr for x in v])
    return tr(out)


def eigh(S):
    """Jacobi. Returns eigenvalues (descending) and the matrix of eigenvectors."""
    n = len(S)
    A = [r[:] for r in S]
    V = eye(n)  # rows are eigenvectors
    scale2 = fro2(A) + 1e-300
    for _ in range(60):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(i))
        if off <= 1e-28 * scale2:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                if A[p][q] ** 2 <= 1e-34 * scale2:
                    continue
                th = (A[q][q] - A[p][p]) / (2 * A[p][q])
                t = (1 if th >= 0 else -1) / (abs(th) + math.sqrt(th * th + 1))
                c = 1 / math.sqrt(t * t + 1)
                s = t * c
                rp, rq = A[p], A[q]
                A[p] = [c * x - s * y for x, y in zip(rp, rq)]
                A[q] = [s * x + c * y for x, y in zip(rp, rq)]
                for r in A:
                    x, y = r[p], r[q]
                    r[p], r[q] = c * x - s * y, s * x + c * y
                vp, vq = V[p], V[q]
                V[p] = [c * x - s * y for x, y in zip(vp, vq)]
                V[q] = [s * x + c * y for x, y in zip(vp, vq)]
    order = sorted(range(n), key=lambda i: -A[i][i])
    return [A[i][i] for i in order], tr([V[i] for i in order])


def svals(M):
    if len(M) < len(M[0]):
        M = tr(M)
    return [math.sqrt(max(0.0, x)) for x in eigh(mul(tr(M), M))[0]]


def top_right(M, d):
    V = eigh(mul(tr(M), M))[1]
    return [r[:d] for r in V]


# ---------- the tree of blocks ----------
def tree_blocks(n, levels):
    out = []
    for l in range(1, levels + 1):
        m = n >> l
        for a in range(0, n, 2 * m):
            I, J = (a, a + m), (a + m, a + 2 * m)
            out += [(l, I, J), (l, J, I)]
    return out


def embed(B, lo, n):
    c = len(B[0])
    Z = [[0.0] * c for _ in range(n)]
    for i, r in enumerate(B):
        Z[lo + i] = r[:]
    return Z


def phi(d, x):
    return x * x if x <= d else 2 * d * x - d * d


# ---------- 1. constants ----------
def constants():
    check(math.sqrt(math.e ** (15 / 16) / 16) < 0.3996, "lower Chernoff")
    check(math.sqrt(2) * math.exp(-4) < 0.026, "upper Chernoff")
    low = (0.25 - math.sqrt(32) / 50) ** 2
    check(1 / low < 54, "learning constant 54")
    check(101 * 0.3996 ** 10 < 0.0106, "net bound")
    check(9 * 0.026 ** 10 < 1e-14, "upper net bound")
    for dl in range(4, 4000):
        check(4 * 0.0106 ** dl <= 0.05 / dl, "failure absorbed")
    check(4 * math.sqrt(12 * 109 + 324) < 162, "gain constant 162")
    check(12 * 109 == 1308, "1308")
    # Minkowski sum of Theorem 5.1
    top = math.sqrt(2916 / (2 ** 0.25 - 1))
    sm = sum(2 ** (-(2 ** (m - 1)) / 4) for m in range(1, 12)) + 1e-9
    f = lambda q: 2.0 ** (-(2 ** q)) if q else 1.0
    lab = 2 + sum(2 ** (q + 1) * math.sqrt(f(q)) for q in range(0, 9)) + 1e-9
    tot = top + math.sqrt(1458) * sm * lab + math.sqrt(18) * lab + math.sqrt(18)
    check(sm < 2.37 and lab < 9.13, "partial sums")
    check(tot * tot < 1e6, "C3 = 10^6")
    # label factor: y_{M-q}/y_M <= 2^{-2^q}
    for M in range(1, 9):
        for q in range(1, M):
            check(2 ** M - 2 ** (M - q) >= 2 ** (q + 1) - 2 >= 2 ** q, "f_q")
    # truncation constants
    r2 = math.sqrt(2)
    check((1 + r2) ** 2 + 1 < 7 and 2 * (1 + r2) < 5, "truncation 7, 5")
    check(math.sqrt(Fr(128, 9)) * 1.125 < 4.25 and r2 < 4.25, "4.25")
    check(9 * Fr(8, 3) == 24, "24")
    check(5 * 9 / 2 == 22.5 and 324 + 22.5 < 347 and 7 + 22.5 < 30, "347, 30")
    # final budget, in units of eps * O, worst case eps = 1/2
    K1, K2, C2, C3 = 1e15, 1e14, 183000, 1e6
    kap = 36 * C2 / K1
    ex = 347 * kap + 24 * math.sqrt(kap)
    ex += 30 * 4 * C3 * 18 / K2 + 21.25 * math.sqrt(18 * C3 / K2)
    ex += 54 * 0.5 / K2
    check(ex < 0.012, "final excess budget")
    ex2 = 347 * kap + 24 * math.sqrt(kap * 4.6875 / 18)
    ex2 += 30 * 4 * C3 * 4.6875 / K2 + 21.25 * math.sqrt(4.6875 * C3 / K2) + 1e-12
    check(1e-6 + 24 / 6000 + ex2 / 2 < 0.0075, "reduction budget")
    for i in range(1, 400):  # lg lg (4/eps) <= 1/eps
        e = 0.5 / i
        check(math.log2(math.log2(4 / e)) <= 1 / e, "stage count")
    done("constants of Sections 3 to 7")


# ---------- 2. scalar inequalities, exact ----------
def scalar():
    vals = [Fr(i, 3) for i in range(0, 25)]
    for d in (1, 2, 3):
        for a in vals:
            check(phi(d, a) <= 2 * d * a, "phi linear bound")
            for b in vals:
                check(phi(d, a + b) - phi(d, a) - phi(d, b)
                      >= min(Fr(d), a) * min(Fr(d), b), "superadditivity")
                for r in range(1, 7):
                    for c in range(1, 7):
                        if min(r, c) <= d:
                            check(min(Fr(r), a) * min(Fr(c), b) * d
                                  <= max(d, r, c) * min(Fr(d), a) * min(Fr(d), b),
                                  "weighted region")
    done("potential function and region weights (exact)")


# ---------- 3. tree inequality on measures ----------
def tree_measures(rng):
    worst = 0.0
    for L in (3, 6, 9):
        n = 2 ** L
        for trial in range(12):
            if trial % 3 == 0:
                mu = [rng.random() ** 8 * 4 for _ in range(n)]
            elif trial % 3 == 1:  # caterpillar
                mu = [0.0] * n
                for j in range(L):
                    mu[2 ** j] = 1.0
                mu[0] = 5.0
            else:
                mu = [float(rng.random() < 0.3) for _ in range(n)]
            for d in (1, 2, 5):
                s = 0.0
                cur = mu
                while len(cur) > 1:
                    s += sum(2 * min(d, cur[i]) * min(d, cur[i + 1])
                             for i in range(0, len(cur), 2))
                    cur = [cur[i] + cur[i + 1] for i in range(0, len(cur), 2)]
                check(s <= 2 * phi(d, cur[0]) + 1e-9, "tree inequality")
                if cur[0] > 0:
                    worst = max(worst, s / (d * cur[0]))
    check(worst <= 4, "constant 4")
    done("tree inequality, worst ratio %.3f <= 4" % worst)


# ---------- 4. coordinate case: bounded arboricity ----------
def arboricity(rng):
    for L in (6, 10):
        n = 2 ** L
        for mode in range(3):
            if mode == 0:  # nested representatives
                rep = lambda lo, hi: lo
                repc = rep
            elif mode == 1:
                rep = lambda lo, hi: lo
                repc = lambda lo, hi: hi - 1
            else:
                rep = lambda lo, hi: rng.randrange(lo, hi)
                repc = rep
            edges = set()
            for l, I, J in tree_blocks(n, L):
                edges.add((("r", rep(*I)), ("c", repc(*J))))
            adj = {}
            for a, b in edges:
                adj.setdefault(a, set()).add(b)
                adj.setdefault(b, set()).add(a)
            maxdeg = max(map(len, adj.values()))
            # peeling: every subgraph has fewer than 2|V| edges, so degeneracy <= 3
            buckets = {}
            for v in adj:
                buckets.setdefault(len(adj[v]), set()).add(v)
            degen = 0
            while adj:
                dmin = min(k for k in buckets if buckets[k])
                v = min(buckets[dmin])
                buckets[dmin].discard(v)
                degen = max(degen, dmin)
                for w in adj.pop(v):
                    buckets[len(adj[w])].discard(w)
                    adj[w].discard(v)
                    buckets.setdefault(len(adj[w]), set()).add(w)
            check(degen <= 3, "degeneracy")
            if mode < 2:
                check(maxdeg >= L, "one-sided cost is L")
    done("coordinate critical graph: degeneracy <= 3, one-sided degree >= L")


# ---------- 5. universal split by multiplicative weights ----------
def make_system(rng, n, levels, d, kind):
    sysm = []
    for idx, (l, I, J) in enumerate(tree_blocks(n, levels)):
        m = n >> l
        r, c = min(m, d), min(m, 2 * d)
        if idx % 4 >= 2:
            r, c = c, r

        def basis(q, seed):
            if kind == "coord":
                return [[float(i == j) for j in range(q)] for i in range(m)]
            if kind == "const":
                return [[float(i * q // m == j) * math.sqrt(q / m) for j in range(q)]
                        for i in range(m)]
            return orth(gauss(rng, m, q))
        A = embed(basis(r, 0), I[0], n)
        B = embed(basis(c, 1), J[0], n)
        sysm.append((A, B, 1.0 / max(d, r, c)))
    return sysm


def spectral_cost(sysm, x, P, y, Q):
    """Cost of the spectral split at (X,Y), X = P diag(x) P', Y = Q diag(y) Q'."""
    tot = 0.0
    for A, B, w in sysm:
        a2 = [sum(v * v for v in r) for r in mul(tr(P), A)]
        b2 = [sum(v * v for v in r) for r in mul(tr(Q), B)]
        tot += w * sum(a * b * min(p, q) for a, p in zip(a2, x) for b, q in zip(b2, y))
    return tot


def universal_split(sysm, n, T, eta):
    HX = [[0.0] * n for _ in range(n)]
    HY = [[0.0] * n for _ in range(n)]
    units = []
    for A, B, w in sysm:
        for a in tr(A):
            for b in tr(B):
                units.append((a, b, w))
    F = [[[0.0] * n for _ in range(n)] for _ in units]
    lower = 0.0
    for _ in range(T):
        x, P = eigh(HX)
        y, Q = eigh(HY)
        top = max(x[0], y[0])
        x = [math.exp(eta * (v - top)) for v in x]
        y = [math.exp(eta * (v - top)) for v in y]
        z = sum(x) + sum(y)
        x = [v / z for v in x]
        y = [v / z for v in y]
        lower = max(lower, spectral_cost(sysm, x, P, y, Q) / 2)
        W = [[yj / (xi + yj) for yj in y] for xi in x]
        Pt, Qt = tr(P), tr(Q)
        for u, (a, b, w) in enumerate(units):
            pa = [sum(map(lambda s, t: s * t, r, a)) for r in Pt]
            qb = [sum(map(lambda s, t: s * t, r, b)) for r in Qt]
            core = [[p * wij * q for wij, q in zip(row, qb)] for p, row in zip(pa, W)]
            f = mul(mul(P, core), Qt)
            F[u] = add(F[u], f, 1.0 / T)
            g = add([[p * q for q in b] for p in a], f, -1.0)
            HX = add(HX, mul(f, tr(f)), w)
            HY = add(HY, mul(tr(g), g), w)
    KX = [[0.0] * n for _ in range(n)]
    KY = [[0.0] * n for _ in range(n)]
    one = [[0.0] * n for _ in range(n)]
    for f, (a, b, w) in zip(F, units):
        g = add([[p * q for q in b] for p in a], f, -1.0)
        KX = add(KX, mul(f, tr(f)), w)
        KY = add(KY, mul(tr(g), g), w)
        one = add(one, [[p * q for q in a] for p in a], w)
    upper = max(eigh(KX)[0][0], eigh(KY)[0][0])
    return units, F, lower, upper, eigh(one)[0][0]


def split_checks(rng):
    # sup-inf bound for arbitrary PSD pairs
    for kind in ("coord", "const", "rand"):
        for d in (1, 2):
            s = make_system(rng, 16, 4, d, kind)
            for _ in range(3):
                P, Q = orth(gauss(rng, 16, 16)), orth(gauss(rng, 16, 16))
                if kind == "coord":
                    P = Q = eye(16)
                x = [rng.random() ** 6 for _ in range(16)]
                y = [rng.random() ** 6 for _ in range(16)]
                check(spectral_cost(s, x, P, y, Q) <= 4 * (sum(x) + sum(y)),
                      "sup-inf bound")
    out = None
    for kind, d in (("coord", 1), ("const", 1), ("rand", 1)):
        s = make_system(rng, 8, 3, d, kind)
        res = universal_split(s, 8, 40, 0.6)
        units, F, lo, up, one = res
        check(lo <= up + 1e-9 and up <= 4, "universal split certificate")
        check(up < one, "split beats one-sided")
        print("    %-5s game value in [%.3f, %.3f], one-sided %.3f" % (kind, lo, up, one))
        if kind == "const":
            out = res
    done("universal split constructed, both operator inequalities <= 4")
    return out


# growth with L for piecewise constant directions, closed form
def growth():
    for L in (10, 40, 160):
        t = L // 4
        # R spans the 2^t dimensional piecewise constant space, energy O = 1
        naive = sum(min(Fr(2) ** l, Fr(2) ** t) for l in range(1, L)) / Fr(2) ** t
        split = sum(Fr(2) ** l * min(Fr(1), Fr(2) ** (2 * (t - l)))
                    for l in range(1, L)) / Fr(2) ** t
        check(naive >= Fr(L, 2) and split < 3, "growth")
    done("piecewise constant family: one-sided cost >= L/2, split cost < 3")


# ---------- 6. estimator: unbiasedness and variance ----------
def isserlis_var(S):
    n = len(S)
    m = sum(S[i][i] for i in range(n))
    e2 = 0.0
    for i, j, k, l in itertools.product(range(n), repeat=4):
        g = (i == j) * (k == l) + (i == k) * (j == l) + (i == l) * (j == k)
        if g:
            e2 += S[i][j] * S[k][l] * g
    return e2 - m * m


class Oracle:
    def __init__(self, A):
        self.A, self.n = A, 0

    def right(self, X):
        self.n += len(X[0])
        return mul(self.A, X)

    def left(self, X):
        self.n += len(X[0])
        return mul(tr(self.A), X)


def estimator(rng, split):
    for _ in range(4):
        S = gauss(rng, 4, 4)
        v = isserlis_var(S)
        check(abs(v - fro2(S) - sum(S[i][j] * S[j][i] for i in range(4)
                                    for j in range(4))) < 1e-8, "variance identity")
        check(v <= 2 * fro2(S) + 1e-9, "variance bound")
    units, F, _, _, _ = split
    n, N, reps = 8, 8, 400
    R = gauss(rng, n, n)
    R = [[R[i // 2 * 2][j // 2 * 2] + 0.2 * rng.gauss(0, 1) for j in range(n)]
         for i in range(n)]
    G = [add([[p * q for q in b] for p in a], f, -1.0) for f, (a, b, _) in zip(F, units)]
    bound = sum(2 * w / N * (fro2(mul(tr(R), f)) + fro2(mul(R, tr(g))))
                for f, g, (_, _, w) in zip(F, G, units))
    check(bound <= 2 / N * 4 * 2 * fro2(R), "total noise bound")
    err = 0.0
    mean = [0.0] * len(units)
    truth = [sum(a[i] * R[i][j] * b[j] for i in range(n) for j in range(n))
             for a, b, _ in units]
    for _ in range(reps):
        o = Oracle(R)
        Om, Ps = gauss(rng, n, N), gauss(rng, n, N)
        DF = scale(mul(o.right(Om), tr(Om)), 1 / N)
        DB = scale(mul(Ps, tr(o.left(Ps))), 1 / N)
        check(o.n == 2 * N, "query count")
        for u, (f, g) in enumerate(zip(F, G)):
            e = sum(x * y for r, s in zip(DF, f) for x, y in zip(r, s))
            e += sum(x * y for r, s in zip(DB, g) for x, y in zip(r, s))
            mean[u] += e / reps
            err += units[u][2] * (e - truth[u]) ** 2 / reps
    check(err <= 1.15 * bound, "measured noise below bound")
    sd = math.sqrt(2 * fro2(R) * 2 / N / reps)
    check(max(abs(a - b) for a, b in zip(mean, truth)) < 6 * sd, "unbiased")
    done("two-sided estimator through a counting oracle, noise/bound = %.3f" % (err / bound))


# ---------- 7. fourth moment inequality, by enumeration ----------
def fourth_moment(rng):
    for _ in range(6):
        Y = [gauss(rng, 3, 2) for _ in range(3)]
        Y.append(scale(add(add(Y[0], Y[1]), Y[2]), -1.0))  # centered uniform law
        q = len(Y)
        for N in (2, 3, 4):
            lhs = 0.0
            for c in itertools.product(range(q), repeat=N):
                X = [[0.0] * 2 for _ in range(3)]
                for i in c:
                    X = add(X, Y[i], 1 / N)
                lhs += fro2(mul(X, tr(X))) / q ** N
            U = [[0.0] * 3 for _ in range(3)]
            V = [[0.0] * 2 for _ in range(2)]
            for y in Y:
                U = add(U, mul(y, tr(y)), 1 / q)
                V = add(V, mul(tr(y), y), 1 / q)
            four = sum(fro2(mul(y, tr(y))) for y in Y) / q
            check(lhs <= (fro2(U) + 2 * fro2(V)) / N ** 2 + four / N ** 3 + 1e-9,
                  "fourth moment")
    for _ in range(20):
        M = gauss(rng, 6, 5)
        s = [v * v for v in svals(M)]
        for k in (1, 2, 3):
            check(sum(s[:k]) <= math.sqrt(k * sum(v * v for v in s)) + 1e-9,
                  "(k) norm against Schatten 4")
    done("fourth moment inequality (exact enumeration) and norm comparison")


# ---------- 8. deterministic truncation lemmas ----------
def knorm2(M, k):
    return sum(v * v for v in svals(M)[:k])


def trunc_err(C, M, k):
    Q = top_right(M, k)
    return fro2(add(C, mul(mul(M, Q), tr(Q)), -1.0))


def random_C(rng, m, k, mode):
    U, V = orth(gauss(rng, m, m)), orth(gauss(rng, m, m))
    if mode == 0:
        s = [1.0] * m
    elif mode == 1:
        s = [1 + 0.05 * (i < k) for i in range(m)]
    elif mode == 2:
        s = [100.0 if i < 1 else 1 + 0.02 * rng.random() for i in range(m)]
    elif mode == 3:
        s = [3.0 ** (-i) for i in range(m)]
    else:
        s = [1.0] * (2 * k + 1) + [0.4] * (m - 2 * k - 1)
    return mul([[u * x for u, x in zip(r, s)] for r in U], tr(V))


def truncation(rng):
    w1 = w2 = 0.0
    m = 8
    for trial in range(60):
        k = 1 + trial % 2
        C = random_C(rng, m, k, trial % 5)
        E0 = gauss(rng, m, m)
        E = scale(E0, (10 ** rng.uniform(-2.5, -0.3)) / svals(E0)[0])
        s = svals(C)
        tau2 = sum(v * v for v in s[k:])
        z = math.sqrt(knorm2(E, k))
        v = min(math.sqrt(tau2), math.sqrt(k) * s[k])
        lhs = trunc_err(C, add(C, E), k) - tau2
        rhs = 7 * z * z + 5 * z * v
        check(lhs <= rhs + 1e-7, "Lemma 2.1")
        w1 = max(w1, lhs / rhs)
        # Lemma 2.2 with cap = 4k or m ; eps_eff from D - k >= k/eps
        M = add(C, E)
        sm = svals(M)
        eta = svals(E)[0]
        cap = 4 * k if m >= 4 * k else m
        cnt = sum(1 for x in sm if x >= sm[k - 1] / 2)
        D = min(cap, max(2 * k, cnt))
        V = top_right(M, D)
        U = top_right(tr(M), D)
        G = mul(mul(tr(U), C), V)
        sg = svals(G)
        S = sum(s[i] ** 2 - sg[i] ** 2 for i in range(k))
        eps = k / (cap - k)
        b = 324 * k * eta ** 2 + 24 * math.sqrt(k * eps * tau2) * eta
        check(S <= b + 1e-7, "Lemma 2.2")
        w2 = max(w2, S / b)
        if sm[k - 1] > 8 * eta:
            check(min(math.sqrt(max(0.0, sum(x * x for x in sg[k:]))), math.sqrt(k) * sg[k])
                  <= 4.25 * math.sqrt(tau2 * k / D) + 1e-7, "tail bound (2.4)")
        # complete per-block estimate with a fresh small perturbation
        Z = scale(gauss(rng, D, D), eta / (4 * D))
        Fm = add(G, Z)
        Qk = top_right(Fm, k)
        B = mul(mul(U, mul(mul(Fm, Qk), tr(Qk))), tr(V))
        zz = knorm2(Z, k)
        ex = fro2(add(C, B, -1.0)) - tau2
        check(ex >= -1e-7, "rank k competitor")
        check(ex <= 347 * k * eta ** 2 + 24 * math.sqrt(k * eps * tau2) * eta + 30 * zz
              + 21.25 * math.sqrt(tau2 * k / D * zz) + 1e-7, "Lemma 2.3")
    done("truncation and subspace lemmas, worst ratios %.3f, %.3f" % (w1, w2))


# ---------- 9. learned quadratic forms and peeling ----------
def peel_structure(rng):
    # exact partition of a rectangle and label bookkeeping of Section 5
    y = [2 ** (2 ** m) for m in range(5)]
    for D in (3, 4, 5, 16, 17, 40, 256, 257, 1000):
        M = max(m for m in range(5) if y[m] < D)
        j = max(i for i in range(12) if 2 ** i < D)
        check(y[M] >= 2 ** (j / 2) and y[M] <= 2 ** j, "tower level constant on class")
        area = 0
        regions = []
        e = y[M]
        area += (D - e) ** 2
        regions += [(M, e, D, None), (M, D - e, e, None)]
        leaves = 0
        while regions:
            m, r, c, last = regions.pop()
            check(min(r, c) <= y[m], "short side")
            lng = max(y[m], r, c)
            if last is None:
                check(lng <= D, "long side, no drop")
            else:
                check(lng <= y[last], "long side after drop")
                q = M - last
                if q:
                    check(Fr(lng, D) <= Fr(1, 2 ** (2 ** q)), "label factor")
            if m == 0:
                area += r * c
                leaves += 1
                continue
            e = y[m - 1]
            hr, hc = min(r, e), min(c, e)
            area += (r - hr) * (c - hc)
            rowshort = r <= y[m]
            regions.append((m - 1, hr, c, last if rowshort else m))
            regions.append((m - 1, r - hr, hc, m if rowshort else last))
        check(area == D * D and leaves <= 2 ** (M + 1), "partition")
    # light directions of a learned form
    for trial in range(6):
        r, e, Np = 6, 3, 60
        mats = [gauss(rng, r, 5) for _ in range(4)]
        Q = [[0.0] * r for _ in range(r)]
        for a in mats:
            Q = add(Q, mul(a, tr(a)))
        Qh = [[0.0] * r for _ in range(r)]
        for _ in range(Np):
            for a in mats:
                v = mul(a, gauss(rng, 5, 1))
                Qh = add(Qh, mul(v, tr(v)), 1 / Np)
        lam, W = eigh(Qh)
        light = [row[e:] for row in W]
        restr = eigh(mul(mul(tr(light), Q), light))[0][0]
        check(restr <= 54 * sum(lam) / e, "light part flat")
    done("peeling partition, label factors, learned light directions")


# ---------- 10. negative control for the Frobenius shortcut ----------
def frobenius_control():
    # U_b = V_b = everything, D_b = |I_b| = 2^j, j = 0..J-1, R flat on 2^J coordinates
    for J in (5, 20, 80):
        fro = sum(Fr(2) ** (J - j) * Fr(1, 2 ** j) * (Fr(2) ** j) ** 2 for j in range(J)) / 2 ** J
        kn = sum(Fr(2) ** (J - j) * Fr(1, 2 ** j) * Fr(2) ** j for j in range(J)) / 2 ** J
        check(fro == J and kn < 2, "Frobenius control")
    done("control: Frobenius summation loses lg(1/eps), the (k) norm does not")


def main():
    rng = random.Random(20261227)
    constants()
    scalar()
    tree_measures(rng)
    arboricity(rng)
    sp = split_checks(rng)
    growth()
    estimator(rng, sp)
    fourth_moment(rng)
    truncation(rng)
    peel_structure(rng)
    frobenius_control()
    print("ALL CHECKS PASSED (%d assertions)" % COUNT)


if __name__ == "__main__":
    main()
