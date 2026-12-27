#!/usr/bin/env python3
"""Deterministic verification for PROOF.md (Simons Problem 6.2, arXiv:2602.05394v3).

Pure standard library.  Exact checks use Gaussian rationals, the order check uses
400-digit decimals, everything else is IEEE double with a fixed seed.
Numerical checks illustrate the theorems; they are not part of the proofs.
"""
import sys

if not __debug__:
    sys.stderr.write("verify.py relies on assert statements; run it without -O/-OO\n")
    sys.exit(2)

import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

RNG = random.Random(620240)
OPS = {"field": 0, "linalg": 0}   # scalar multiply-add counters


def report(name, detail=""):
    print("PASS  %-46s %s" % (name, detail))
    sys.stdout.flush()


# ---------------------------------------------------------------------------
# 1. Exact arithmetic over Q(i)
# ---------------------------------------------------------------------------
class Q:
    __slots__ = ("r", "i")

    def __init__(self, r, i=0):
        self.r, self.i = Fr(r), Fr(i)

    def __add__(self, o):
        o = q(o)
        return Q(self.r + o.r, self.i + o.i)
    __radd__ = __add__

    def __neg__(self):
        return Q(-self.r, -self.i)

    def __sub__(self, o):
        return self + (-q(o))

    def __rsub__(self, o):
        return q(o) - self

    def __mul__(self, o):
        o = q(o)
        return Q(self.r * o.r - self.i * o.i, self.r * o.i + self.i * o.r)
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = q(o)
        s = o.r * o.r + o.i * o.i
        return self * Q(o.r / s, -o.i / s)

    def conj(self):
        return Q(self.r, -self.i)

    def __eq__(self, o):
        o = q(o)
        return self.r == o.r and self.i == o.i


def q(z):
    return z if isinstance(z, Q) else Q(z)


def qrand(k=4):
    return Q(Fr(RNG.randint(-k, k), RNG.randint(1, 3)), Fr(RNG.randint(-k, k), RNG.randint(1, 3)))


def qherm(n):
    A = [[None] * n for _ in range(n)]
    for a in range(n):
        A[a][a] = Q(qrand().r)
        for b in range(a):
            A[a][b] = qrand()
            A[b][a] = A[a][b].conj()
    return A


def qmv(A, x):
    return [sum((A[a][b] * x[b] for b in range(len(x))), Q(0)) for a in range(len(A))]


def qdot(x, y):
    return sum((a.conj() * b for a, b in zip(x, y)), Q(0))


def qmm(A, B):
    n = len(A)
    return [[sum((A[a][c] * B[c][b] for c in range(n)), Q(0)) for b in range(n)] for a in range(n)]


def qrank(M):
    M = [list(r) for r in M]
    rank, rows, cols = 0, len(M), len(M[0])
    for c in range(cols):
        p = next((r for r in range(rank, rows) if M[r][c] != 0), None)
        if p is None:
            continue
        M[rank], M[p] = M[p], M[rank]
        for r in range(rank + 1, rows):
            if M[r][c] != 0:
                t = M[r][c] / M[rank][c]
                M[r] = [a - t * b for a, b in zip(M[r], M[rank])]
        rank += 1
    return rank


class Jet:
    """Truncated polynomial a + b s + c t + e s t with rational coefficients."""
    __slots__ = ("c",)

    def __init__(self, *c):
        self.c = c

    def __add__(self, o):
        return Jet(*(a + b for a, b in zip(self.c, o.c)))

    def __mul__(self, o):
        a, b, c, e = self.c
        A, B, C, E_ = o.c
        return Jet(a * A, a * B + b * A, a * C + c * A, a * E_ + e * A + b * C + c * B)

    def inv(self):
        a, b, c, e = self.c
        return Jet(1 / a, -b / a**2, -c / a**2, -e / a**2 + 2 * b * c / a**3)


def qproblem(n, d, prob=1):
    F = [qherm(n) for _ in range(d)]
    E = [(i, j, qherm(n), qherm(n)) for i in range(d) for j in range(d) if i != j and RNG.random() <= prob]
    return F, E


def qphi(A, x):
    v = qdot(x, qmv(A, x)) / qdot(x, x)
    assert v.i == 0
    return v.r


def qfields(F, E, x):
    n = len(x[0])
    M = [[list(r) for r in A] for A in F]
    for (i, j, G, K) in E:
        g, k = qphi(G, x[i]), qphi(K, x[j])
        for a in range(n):
            for b in range(n):
                M[i][a][b] = M[i][a][b] + G[a][b] * k
                M[j][a][b] = M[j][a][b] + K[a][b] * g
    return M


def qenergy(F, E, x):
    return sum(qphi(A, xi) for A, xi in zip(F, x)) + sum(qphi(G, x[i]) * qphi(K, x[j]) for i, j, G, K in E)


def qjet_phi(A, x, u, v):
    # <A> on x + s u + t v, truncated at s t
    def form(B):
        def bl(y, z):
            return qdot(y, qmv(B, z)) if B is not None else qdot(y, z)
        return Jet(bl(x, x).r, 2 * bl(u, x).r, 2 * bl(v, x).r, 2 * bl(u, v).r)
    return form(A) * form(None).inv()


def horiz(x, u):
    c = qdot(x, u) / qdot(x, x)
    return [a - c * b for a, b in zip(u, x)]


def check_exact():
    # (a) Hessian and gradient formulas as rational identities, at NON critical points.
    for (n, d) in ((2, 2), (2, 3), (3, 3), (4, 2)):
        F, E = qproblem(n, d)
        x = [[qrand() for _ in range(n)] for _ in range(d)]
        for xi in x:
            xi[0] = xi[0] + 7
        u = [horiz(xi, [qrand() for _ in range(n)]) for xi in x]
        v = [horiz(xi, [qrand() for _ in range(n)]) for xi in x]
        tot = Jet(Fr(0), Fr(0), Fr(0), Fr(0))
        for i in range(d):
            tot = tot + qjet_phi(F[i], x[i], u[i], v[i])
        for (i, j, G, K) in E:
            tot = tot + qjet_phi(G, x[i], u[i], v[i]) * qjet_phi(K, x[j], u[j], v[j])
        M = qfields(F, E, x)
        c = [qdot(xi, xi).r for xi in x]
        grad = sum(2 * qdot(u[i], qmv(M[i], x[i])).r / c[i] for i in range(d))
        hess = Fr(0)
        for i in range(d):
            mu = qphi(M[i], x[i])
            hess += 2 * (qdot(u[i], qmv(M[i], v[i])).r - mu * qdot(u[i], v[i]).r) / c[i]
        for (i, j, G, K) in E:
            Gx, Kx = qmv(G, x[i]), qmv(K, x[j])
            for (p, r) in ((u, v), (v, u)):
                hess += 4 * qdot(p[i], Gx).r * qdot(r[j], Kx).r / (c[i] * c[j])
        assert tot.c[0] == qenergy(F, E, x) and tot.c[1] == grad and tot.c[3] == hess
    report("exact gradient and Hessian identities over Q(i)")

    # (b) off-diagonal blocks have real rank <= 2, and 2 is attained
    seen = set()
    for (n, d) in ((2, 2), (3, 3), (4, 2)):
        F, E = qproblem(n, d)
        x = [[qrand() for _ in range(n)] for _ in range(d)]
        for xi in x:
            xi[0] = xi[0] + 7
        basis = []
        for xi in x:
            B = []
            for a in range(1, n):
                for w in (Q(1), Q(0, 1)):
                    e = [Q(0)] * n
                    e[a] = w
                    B.append(horiz(xi, e))
            basis.append(B)
            assert len(B) == 2 * n - 2
        for i in range(d):
            for j in range(i + 1, d):
                blk = [[Fr(0)] * (2 * n - 2) for _ in range(2 * n - 2)]
                for (p, r, G, K) in E:
                    if {p, r} != {i, j}:
                        continue
                    A, B = (G, K) if p == i else (K, G)
                    Ax, Bx = qmv(A, x[i]), qmv(B, x[j])
                    for a, ua in enumerate(basis[i]):
                        for b, vb in enumerate(basis[j]):
                            blk[a][b] += 4 * qdot(ua, Ax).r * qdot(vb, Bx).r
                # compare one entry with the jet of the energy itself
                z = [[Q(0)] * n for _ in range(d)]
                uu, vv = [list(t) for t in z], [list(t) for t in z]
                uu[i], vv[j] = basis[i][0], basis[j][-1]
                s = Fr(0)
                for (p, r, G, K) in E:
                    s += (qjet_phi(G, x[p], uu[p], vv[p]) * qjet_phi(K, x[r], uu[r], vv[r])).c[3]
                assert s == blk[0][-1] / (qdot(x[i], x[i]).r * qdot(x[j], x[j]).r)
                rk = qrank(blk)
                assert rk <= 2
                seen.add(rk)
    assert max(seen) == 2
    report("exact real rank of off-diagonal blocks", "ranks seen %s" % sorted(seen))

    # (c) corrected NEPv: z^H A(z) z = f(x) z^H z identically; scaling invariance;
    #     block residual equals half the lifted gradient
    for (n, d) in ((2, 3), (3, 3)):
        F, E = qproblem(n, d)
        x = [[qrand() for _ in range(n)] for _ in range(d)]
        for xi in x:
            xi[0] = xi[0] + 7
        M, f = qfields(F, E, x), qenergy(F, E, x)
        num, den = Q(0), Q(0)
        for i in range(d):
            Ax = [a + (f - qphi(M[i], x[i])) * b for a, b in zip(qmv(M[i], x[i]), x[i])]
            num, den = num + qdot(x[i], Ax), den + qdot(x[i], x[i])
            res = [a - f * b for a, b in zip(Ax, x[i])]
            assert qdot(x[i], res) == 0
            assert res == horiz(x[i], qmv(M[i], x[i]))
        assert num == f * den
    report("exact Rayleigh identity of the corrected NEPv")

    # (d) defects of (18)-(20)
    X = [[Q(0), Q(1)], [Q(1), Q(0)]]
    Z = [[Q(1), Q(0)], [Q(0), Q(-1)]]
    XZ, ZX = qmm(X, Z), qmm(Z, X)
    assert any(XZ[a][b] != ZX[b][a].conj() or XZ[a][b] != ZX[a][b] for a in range(2) for b in range(2))
    y = [Q(1), Q(0, 1)]                      # sigma_y eigenvector: x^H X Z x is not real
    assert (qdot(y, qmv(XZ, y)) / qdot(y, y)).i != 0
    e1, e2 = [Q(1), Q(0)], [Q(0), Q(1)]
    # H = Z tensor Z (single ordered pair (1,2)), minimizer e1 tensor e2, f = -1
    # (20) gives A_1 = 2 <Z>_2 Z = -2 Z and A_2 = 0
    s = qphi(Z, e2)
    lam1 = 2 * s * Z[0][0].r
    assert s == -1 and lam1 == -2            # block 1 forces lambda = -2, block 2 forces 0
    # diagonal term G = K = X at e1: <XX> = 1 but <X><X> = 0
    assert qphi(qmm(X, X), e1) == 1 and qphi(X, e1) ** 2 == 0
    # corrected operator at the same minimizer
    M = qfields([[[Q(0)] * 2 for _ in range(2)]] * 2, [(0, 1, Z, Z)], [e1, e2])
    assert horiz(e1, qmv(M[0], e1)) == [0, 0] and horiz(e2, qmv(M[1], e2)) == [0, 0]
    # symmetrized reading (G_ij = K_ji): F_i = -X, 2c <Z><Z> with c = -5/6, minimizer Bloch (3/5, 0, 4/5)
    mX = [[-t for t in r] for r in X]
    cZ = [[Fr(-5, 6) * t for t in r] for r in Z]
    y = [Q(3), Q(1)]
    M = qfields([mX, mX], [(0, 1, Z, cZ), (1, 0, cZ, Z)], [y, y])
    assert horiz(y, qmv(M[0], y)) == [0, 0] and horiz(y, qmv(M[1], y)) == [0, 0]
    A1 = [[mX[a][b] + qphi(cZ, y) * Z[a][b] for b in range(2)] for a in range(2)]
    assert horiz(y, qmv(A1, y)) != [0, 0]
    # constants of the lower bound family (Theorem 7): theta = 1/200, a = 1, Delta <= theta, beta <= 1
    th = Fr(1, 200)
    assert th <= 1 / (4 * (8 + 32 * th) * (4 + 8 * th))
    assert 0.5 * math.atan(2 * float(th)) > 2 * float(th) / 3
    report("explicit counterexamples to (20) as printed")


# ---------------------------------------------------------------------------
# 2. Floating point kernels
# ---------------------------------------------------------------------------
def dot(x, y):
    return sum(a.conjugate() * b for a, b in zip(x, y))


def mv(A, x):
    return [sum(a * b for a, b in zip(row, x)) for row in A]


def rdot(a, b):
    return sum(sum(p.real * r.real + p.imag * r.imag for p, r in zip(x, y)) for x, y in zip(a, b))


def nrm(a):
    return math.sqrt(rdot(a, a))


def axpy(t, a, b):
    return [[t * p + r for p, r in zip(x, y)] for x, y in zip(a, b)]


def rand_vec(n):
    x = [complex(RNG.gauss(0, 1), RNG.gauss(0, 1)) for _ in range(n)]
    s = math.sqrt(dot(x, x).real)
    return [a / s for a in x]


def eigh(A):
    """Cyclic complex Jacobi. Returns eigenvalues ascending and eigenvectors (rows of V)."""
    n = len(A)
    A = [list(map(complex, r)) for r in A]
    V = [[complex(a == b) for b in range(n)] for a in range(n)]   # V[k] = k-th vector
    scale = max(1e-300, max(abs(t) for r in A for t in r))
    for _ in range(60):
        if n < 2 or max(abs(A[p][r]) for p in range(n) for r in range(p + 1, n)) <= 1e-17 * scale:
            break
        for p in range(n):
            for r in range(p + 1, n):
                h = A[p][r]
                if abs(h) <= 1e-18 * scale:
                    continue
                ph = h / abs(h)
                th = 0.5 * math.atan2(2 * abs(h), (A[r][r] - A[p][p]).real)
                c, s = math.cos(th), math.sin(th)
                for k in range(n):           # columns: p' = c p - s conj(ph) r ; r' = s ph p + c r
                    a, b = A[k][p], A[k][r]
                    A[k][p], A[k][r] = c * a - s * ph.conjugate() * b, s * ph * a + c * b
                for k in range(n):
                    a, b = A[p][k], A[r][k]
                    A[p][k], A[r][k] = c * a - s * ph * b, s * ph.conjugate() * a + c * b
                for k in range(n):
                    a, b = V[p][k], V[r][k]
                    V[p][k], V[r][k] = c * a - s * ph.conjugate() * b, s * ph * a + c * b
    order = sorted(range(n), key=lambda k: A[k][k].real)
    return [A[k][k].real for k in order], [V[k] for k in order]


def opnorm(A):
    w, _ = eigh(A)
    return max(abs(w[0]), abs(w[-1]))


def rand_herm(n, norm=1.0):
    A = [[0j] * n for _ in range(n)]
    for a in range(n):
        A[a][a] = complex(RNG.gauss(0, 1))
        for b in range(a):
            A[a][b] = complex(RNG.gauss(0, 1), RNG.gauss(0, 1)) / math.sqrt(2)
            A[b][a] = A[a][b].conjugate()
    s = norm / opnorm(A)
    return [[t * s for t in r] for r in A]


def complement(x):
    """Orthonormal basis (n-1 vectors) of x^perp by a Householder reflector."""
    n = len(x)
    ph = x[0] / abs(x[0]) if abs(x[0]) > 0 else 1 + 0j
    w = list(x)
    w[0] += ph
    s = dot(w, w).real
    return [[(1.0 if a == k else 0.0) - 2 * w[a] * w[k].conjugate() / s for a in range(n)] for k in range(1, n)]


# ---------------------------------------------------------------------------
# 3. Hamiltonians: sparse pair list, and separable (low coupling rank)
# ---------------------------------------------------------------------------
class PairH:
    """f = sum <F_i> + sum_{(i,j) in E} <G>_i <K>_j, i != j."""

    def __init__(self, F, E):
        self.F, self.E, self.d, self.n = F, E, len(F), len(F[0])
        self.nF = [opnorm(A) for A in F]
        wt = [opnorm(G) * opnorm(K) for _, _, G, K in E]
        deg = [0.0] * self.d
        for (i, j, _, _), w in zip(E, wt):
            deg[i] += w
            deg[j] += w
        self.a, self.Delta = max(self.nF), max(deg)
        self.L1, self.L = 4 * self.a + 8 * self.Delta, 8 * self.a + 32 * self.Delta

    def moments(self, x):
        n = self.n
        OPS["field"] += len(self.E) * 2 * (n * n + n)
        out = []
        for (i, j, G, K) in self.E:
            Gx, Kx = mv(G, x[i]), mv(K, x[j])
            out.append((dot(x[i], Gx).real, dot(x[j], Kx).real, Gx, Kx))
        return out

    def fields(self, mom):
        n = self.n
        OPS["field"] += len(self.E) * 2 * n * n
        M = [[list(r) for r in A] for A in self.F]
        for (i, j, G, K), (g, k, _, _) in zip(self.E, mom):
            Mi, Mj = M[i], M[j]
            for a in range(n):
                for b in range(n):
                    Mi[a][b] += k * G[a][b]
                    Mj[a][b] += g * K[a][b]
        return M

    def energy(self, x, mom=None):
        mom = mom or self.moments(x)
        return sum(dot(xi, mv(A, xi)).real for A, xi in zip(self.F, x)) + sum(m[0] * m[1] for m in mom)

    def second_order(self, m0, m1):
        return sum((b[0] - a[0]) * (b[1] - a[1]) for a, b in zip(m0, m1))

    def tangent_vectors(self, Qb, mom):
        OPS["field"] += len(self.E) * 2 * self.n * (self.n - 1)
        return [([dot(b, m[2]) for b in Qb[i]], [dot(b, m[3]) for b in Qb[j]])
                for (i, j, _, _), m in zip(self.E, mom)]

    def offdiag(self, tv, c):
        """(O c): one linearized mean-field evaluation, O(|E| n)."""
        OPS["linalg"] += len(self.E) * 8 * (self.n - 1)
        out = [[0j] * (self.n - 1) for _ in range(self.d)]
        for (i, j, _, _), (g, k) in zip(self.E, tv):
            sj = 4 * dot(k, c[j]).real
            si = 4 * dot(g, c[i]).real
            oi, oj = out[i], out[j]
            for a in range(self.n - 1):
                oi[a] += sj * g[a]
                oj[a] += si * k[a]
        return out


class RankH:
    """f = sum <F_i> + sum_l s_l sum_{i<j} z_il z_jl <O_i^l> <O_j^l>: every pair interacts."""

    def __init__(self, F, O, z, s):
        self.F, self.O, self.z, self.s = F, O, z, s
        self.d, self.n, self.R = len(F), len(F[0]), len(s)
        nO = [[opnorm(O[i][l]) for l in range(self.R)] for i in range(self.d)]
        tot = [sum(abs(z[i][l]) * nO[i][l] for i in range(self.d)) for l in range(self.R)]
        self.a = max(opnorm(A) for A in F)
        self.Delta = max(sum(abs(s[l] * z[i][l]) * nO[i][l] * (tot[l] - abs(z[i][l]) * nO[i][l])
                             for l in range(self.R)) for i in range(self.d))
        self.L1, self.L = 4 * self.a + 8 * self.Delta, 8 * self.a + 32 * self.Delta

    def moments(self, x):
        OPS["field"] += self.d * self.R * (self.n ** 2 + self.n)
        out = []
        for i in range(self.d):
            row = []
            for l in range(self.R):
                v = mv(self.O[i][l], x[i])
                row.append((dot(x[i], v).real, v))
            out.append(row)
        return out

    def fields(self, mom):
        OPS["field"] += self.d * self.R * self.n ** 2
        T = [sum(self.z[i][l] * mom[i][l][0] for i in range(self.d)) for l in range(self.R)]
        M = [[list(r) for r in A] for A in self.F]
        for i in range(self.d):
            for l in range(self.R):
                c = self.s[l] * self.z[i][l] * (T[l] - self.z[i][l] * mom[i][l][0])
                for a in range(self.n):
                    for b in range(self.n):
                        M[i][a][b] += c * self.O[i][l][a][b]
        return M

    def _pairs(self, v):
        t = 0.0
        for l in range(self.R):
            w = [self.z[i][l] * v[i][l] for i in range(self.d)]
            t += 0.5 * self.s[l] * (sum(w) ** 2 - sum(p * p for p in w))
        return t

    def energy(self, x, mom=None):
        mom = mom or self.moments(x)
        return (sum(dot(xi, mv(A, xi)).real for A, xi in zip(self.F, x))
                + self._pairs([[m[0] for m in r] for r in mom]))

    def second_order(self, m0, m1):
        return self._pairs([[b[0] - a[0] for a, b in zip(p, r)] for p, r in zip(m0, m1)])

    def tangent_vectors(self, Qb, mom):
        OPS["field"] += self.d * self.R * self.n * (self.n - 1)
        return [[[self.z[i][l] * dot(b, mom[i][l][1]) for b in Qb[i]] for l in range(self.R)]
                for i in range(self.d)]

    def offdiag(self, tv, c):
        OPS["linalg"] += self.d * self.R * 4 * (self.n - 1)
        p = [[dot(tv[i][l], c[i]).real for l in range(self.R)] for i in range(self.d)]
        T = [sum(r[l] for r in p) for l in range(self.R)]
        return [[sum(4 * self.s[l] * (T[l] - p[i][l]) * tv[i][l][a] for l in range(self.R))
                 for a in range(self.n - 1)] for i in range(self.d)]


# ---------------------------------------------------------------------------
# 4. Riemannian linearization at x, in orthonormal horizontal coordinates
# ---------------------------------------------------------------------------
class Lin:
    def __init__(self, P, x, mom=None):
        self.P, self.x = P, x
        d, n = P.d, P.n
        self.mom = mom or P.moments(x)
        self.M = P.fields(self.mom)
        OPS["linalg"] += d * 6 * n ** 3
        self.Qb = [complement(xi) for xi in x]
        self.g, self.B, self.mu = [], [], []
        for i in range(d):
            Mx = mv(self.M[i], x[i])
            mu = dot(x[i], Mx).real
            self.mu.append(mu)
            self.g.append([2 * dot(b, Mx) for b in self.Qb[i]])
            MQ = [mv(self.M[i], b) for b in self.Qb[i]]
            self.B.append([[2 * (dot(p, r) - (mu if a == b else 0)) for b, r in enumerate(MQ)]
                           for a, p in enumerate(self.Qb[i])])
        self.tv = P.tangent_vectors(self.Qb, self.mom)

    def eig_diag(self):
        if not hasattr(self, "ed"):
            OPS["linalg"] += self.P.d * 10 * self.P.n ** 3
            self.ed = [eigh(B) for B in self.B]
        return self.ed

    def diag(self, c):
        OPS["linalg"] += self.P.d * (self.P.n - 1) ** 2
        return [mv(B, ci) for B, ci in zip(self.B, c)]

    def hess(self, c):
        return axpy(1.0, self.diag(c), self.P.offdiag(self.tv, c))

    def prec(self, r, floor):
        OPS["linalg"] += self.P.d * 2 * (self.P.n - 1) ** 2
        out = []
        for (w, V), ri in zip(self.eig_diag(), r):
            co = [dot(v, ri) / max(abs(t), floor) for t, v in zip(w, V)]
            out.append([sum(co[k] * V[k][a] for k in range(len(w))) for a in range(len(ri))])
        return out

    def lift(self, c):
        n = self.P.n
        return [[sum(ci[k] * b[k][a] for k in range(n - 1)) for a in range(n)] for ci, b in zip(c, self.Qb)]


def expmap(x, u):
    out = []
    for xi, ui in zip(x, u):
        t = math.sqrt(dot(ui, ui).real)
        s = math.sin(t) / t if t > 0 else 1.0
        y = [math.cos(t) * a + s * b for a, b in zip(xi, ui)]
        r = math.sqrt(dot(y, y).real)
        out.append([a / r for a in y])
    return out


def dist(x, y, p=2):
    ds = []
    for a, b in zip(x, y):
        c = dot(b, a)
        w = [s - c * t for s, t in zip(a, b)]
        ds.append(math.atan2(math.sqrt(dot(w, w).real), abs(c)))
    return max(ds) if p == math.inf else math.sqrt(sum(t * t for t in ds))


def energy_change(lin, u, y, mom1):
    """Exact identity f(y)-f(x) = sum tr(M_i dRho_i) + second order part (no cancellation of f)."""
    s = 0.0
    for i, ui in enumerate(u):
        t2 = dot(ui, ui).real
        if t2 == 0.0:
            continue
        t = math.sqrt(t2)
        Mu = mv(lin.M[i], ui)
        s += math.sin(t) ** 2 * (dot(ui, Mu).real / t2 - lin.mu[i])
        s += math.sin(2 * t) / t * dot(lin.x[i], Mu).real
    return s + lin.P.second_order(lin.mom, mom1)


def pcg(lin, eta, floor, qmax=100000):
    b = [[-t for t in r] for r in lin.g]
    g0 = nrm(b)
    c = [[0j] * len(r) for r in b]
    r, k = b, 0
    z = lin.prec(r, floor)
    p, rz = z, rdot(r, z)
    while nrm(r) > eta * g0 and k < qmax:
        Hp = lin.hess(p)
        curv = rdot(p, Hp)
        OPS["linalg"] += lin.P.d * 12 * (lin.P.n - 1)
        if curv <= 0:
            break
        al = rz / curv
        c, r = axpy(al, p, c), axpy(-al, Hp, r)
        z = lin.prec(r, floor)
        rz1 = rdot(r, z)
        p, rz, k = axpy(rz1 / rz, p, z), rz1, k + 1
    return c, k


# --- direct solvers ---------------------------------------------------------
def to_real(v):
    return [t for z in v for t in (z.real, z.imag)]


def to_cplx(v):
    return [complex(v[2 * a], v[2 * a + 1]) for a in range(len(v) // 2)]


def real_block(B):
    m = len(B)
    out = [[0.0] * (2 * m) for _ in range(2 * m)]
    for a in range(m):
        for b in range(m):
            z = B[a][b]
            out[2 * a][2 * b] = out[2 * a + 1][2 * b + 1] = z.real
            out[2 * a][2 * b + 1], out[2 * a + 1][2 * b] = -z.imag, z.imag
    return out


def real_hessian_blocks(lin):
    """Dictionary of real (2n-2) blocks of the Riemannian Hessian (PairH only)."""
    H = {(i, i): real_block(B) for i, B in enumerate(lin.B)}
    N = 2 * lin.P.n - 2
    for (i, j, _, _), (g, k) in zip(lin.P.E, lin.tv):
        g, k = to_real(g), to_real(k)
        for key, u, v in (((i, j), g, k), ((j, i), k, g)):
            blk = H.setdefault(key, [[0.0] * N for _ in range(N)])
            for a in range(N):
                for b in range(N):
                    blk[a][b] += 4 * u[a] * v[b]
    return H


def lu_solve(A, Bs):
    """Partial pivoting; Bs is a list of rows (multiple right hand sides)."""
    n = len(A)
    A = [list(a) + list(b) for a, b in zip(A, Bs)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(A[r][c]))
        A[c], A[p] = A[p], A[c]
        for r in range(c + 1, n):
            t = A[r][c] / A[c][c]
            if t:
                A[r] = [u - t * v for u, v in zip(A[r], A[c])]
    for c in reversed(range(n)):
        A[c] = [t / A[c][c] for t in A[c]]
        for r in range(c):
            t = A[r][c]
            if t:
                A[r] = [u - t * v for u, v in zip(A[r], A[c])]
    return [r[n:] for r in A]


def tree_newton(lin, order):
    """Exact Newton by sparse block elimination along `order` (cost d w^2 n^3)."""
    H = real_hessian_blocks(lin)
    rhs = [[-t for t in to_real(r)] for r in lin.g]
    d, N = lin.P.d, 2 * lin.P.n - 2
    nb = [set() for _ in range(d)]
    for (i, j) in H:
        if i != j:
            nb[i].add(j)
    pos = {v: k for k, v in enumerate(order)}
    fac, width = {}, 0
    for v in order:
        later = sorted(w for w in nb[v] if pos[w] > pos[v])
        width = max(width, len(later))
        aug = [sum((H[(v, w)][a] for w in later), []) + [rhs[v][a]] for a in range(N)]
        S = lu_solve(H[(v, v)], aug)               # D_v^{-1} [H_vw ... | rhs]
        OPS["linalg"] += N ** 3 + N ** 2 * (len(later) * N + 1)
        fac[v] = (later, S)
        for w in later:
            Hw = H[(w, v)]
            for iu, u in enumerate(later):
                blk = H.setdefault((w, u), [[0.0] * N for _ in range(N)])
                if u != w:
                    nb[w].add(u)
                for a in range(N):
                    for b in range(N):
                        blk[a][b] -= sum(Hw[a][k] * S[k][iu * N + b] for k in range(N))
                OPS["linalg"] += N ** 3
            for a in range(N):
                rhs[w][a] -= sum(Hw[a][k] * S[k][-1] for k in range(N))
    sol = [None] * d
    for v in reversed(order):
        later, S = fac[v]
        sol[v] = [S[a][-1] - sum(S[a][iu * N + b] * sol[u][b] for iu, u in enumerate(later) for b in range(N))
                  for a in range(N)]
    return [to_cplx(s) for s in sol], width


def rank_newton(lin):
    """Exact Newton for RankH: banded system of Theorem 6(b), GEPP inside the band."""
    P, N, R = lin.P, 2 * lin.P.n - 2, lin.P.R
    b = N + 2 * R
    size, bw = P.d * b, 2 * b
    rows = []
    for i in range(P.d):
        W = [to_real(w) for w in lin.tv[i]]
        D = real_block(lin.B[i])
        for l in range(R):
            for p in range(N):
                for r in range(N):
                    D[p][r] -= 4 * P.s[l] * W[l][p] * W[l][r]
        o = i * b
        g = to_real(lin.g[i])
        for p in range(N):                                   # D^ u_i + 4 W S t_i = -g_i
            row = {o + r: D[p][r] for r in range(N)}
            for l in range(R):
                row[o + N + R + l] = 4 * P.s[l] * W[l][p]
            rows.append((row, -g[p]))
        for l in range(R):                                   # s_i = s_{i-1} + W_i^T u_i
            row = {o + r: -W[l][r] for r in range(N)}
            row[o + N + l] = 1.0
            if i:
                row[o - b + N + l] = -1.0
            rows.append((row, 0.0))
        for l in range(R):                                   # t_i = t_{i+1}, t_d = s_d
            row = {o + N + R + l: 1.0}
            row[(o + b + N + R + l) if i + 1 < P.d else (o + N + l)] = -1.0
            rows.append((row, 0.0))
    A = [r for r, _ in rows]
    y = [t for _, t in rows]
    for c in range(size):
        hi = min(size, c + bw)
        p = max(range(c, hi), key=lambda r: abs(A[r].get(c, 0.0)))
        A[c], A[p], y[c], y[p] = A[p], A[c], y[p], y[c]
        piv = A[c][c]
        for r in range(c + 1, hi):
            t = A[r].pop(c, 0.0)
            if t:
                t /= piv
                for k, v in A[c].items():
                    if k > c:
                        A[r][k] = A[r].get(k, 0.0) - t * v
                y[r] -= t * y[c]
                OPS["linalg"] += len(A[c])
    sol = [0.0] * size
    for c in reversed(range(size)):
        sol[c] = (y[c] - sum(v * sol[k] for k, v in A[c].items() if k > c)) / A[c][c]
    return [to_cplx(sol[i * b:i * b + N]) for i in range(P.d)]


# ---------------------------------------------------------------------------
# 5. Algorithm 1 of PROOF.md
# ---------------------------------------------------------------------------
def algorithm1(P, x, solver="pcg", tol=1e-12, order=None, forcing=None, halvings=6, maxit=3000, rel_floor=1e-2):
    floor = rel_floor * P.L1
    forcing = forcing or (lambda k, g: min(0.5, g / P.L1))
    hist, mom = [], None
    for k in range(maxit):
        o0 = dict(OPS)
        lin = Lin(P, x, mom)
        g = nrm(lin.g)
        rec = {"g": g, "x": x, "inner": 0, "kind": "stop"}
        hist.append(rec)
        if g <= tol:
            return x, hist
        accepted = False
        for method in ((solver,) if solver == "pcg" else (solver, "pcg")):
            if method == "pcg":
                c, rec["inner"] = pcg(lin, forcing(k, g), floor)
            elif method == "tree":
                c, rec["width"] = tree_newton(lin, order)
            else:
                c = rank_newton(lin)
            for h in range(halvings + 1):
                u = lin.lift([[t * 0.5 ** h for t in r] for r in c])
                y = expmap(x, u)
                m1 = P.moments(y)
                df = energy_change(lin, u, y, m1)
                if df <= -floor / (4 * P.L1 ** 2) * g * g:
                    accepted, rec["kind"], rec["by"] = True, "newton" if h == 0 else "damped", method
                    break
            if accepted:
                break
        if not accepted:
            u = lin.lift([[-t / P.L1 for t in r] for r in lin.g])
            y = expmap(x, u)
            m1 = P.moments(y)
            df = energy_change(lin, u, y, m1)
            rec["kind"] = "gradient"
            assert df <= -g * g / (2 * P.L1) * (1 - 1e-6)
        rec["df"], x, mom = df, y, m1
        rec["ops"] = {t: OPS[t] - o0[t] for t in OPS}
    raise AssertionError("no convergence")


# ---------------------------------------------------------------------------
# 6. Checks in floating point
# ---------------------------------------------------------------------------
def cycle_plus_matching(d):
    e = [(i, (i + 1) % d) for i in range(d)]
    if d >= 6:
        while True:
            p = list(range(d))
            RNG.shuffle(p)
            m = [(p[2 * a], p[2 * a + 1]) for a in range(d // 2)]
            if all((abs(a - b) % d) not in (1, d - 1) for a, b in m):
                return e + m
    return e


def pair_problem(n, d, edges, coupling=1.0, field=1.0):
    return PairH([rand_herm(n, field) for _ in range(d)],
                 [(i, j, rand_herm(n), rand_herm(n, coupling)) for i, j in edges])


def dense_hessian(lin):
    d, m = lin.P.d, lin.P.n - 1
    cols = []
    for i in range(d):
        for a in range(m):
            for w in (1.0, 1j):
                c = [[0j] * m for _ in range(d)]
                c[i][a] = w
                cols.append([t for r in lin.hess(c) for t in to_real(r)])
    return cols


def check_calculus():
    worst_g = worst_h = worst_t = 0.0
    ratio3 = ratio1 = 0.0
    for (n, d) in ((2, 3), (3, 4), (4, 3)):
        P = pair_problem(n, d, [(i, j) for i in range(d) for j in range(d) if i != j])
        for _ in range(4):
            x = [rand_vec(n) for _ in range(d)]
            lin = Lin(P, x)
            c = [[complex(RNG.gauss(0, 1), RNG.gauss(0, 1)) for _ in range(n - 1)] for _ in range(d)]
            s = nrm(c)
            c = [[t / s for t in r] for r in c]
            u = lin.lift(c)
            e = lambda t: P.energy(expmap(x, [[t * a for a in r] for r in u]))
            h = 1e-3
            fd1 = (8 * (e(h) - e(-h)) - (e(2 * h) - e(-2 * h))) / (12 * h)
            h = 1e-2
            fd2 = (-e(2 * h) + 16 * e(h) - 30 * e(0) + 16 * e(-h) - e(-2 * h)) / (12 * h * h)
            worst_g = max(worst_g, abs(fd1 - rdot(lin.g, c)))
            worst_h = max(worst_h, abs(fd2 - rdot(c, lin.hess(c))))
            # exact energy change identity
            y = expmap(x, u)
            worst_t = max(worst_t, abs(energy_change(lin, u, y, P.moments(y)) - (P.energy(y) - P.energy(x))))
            # covariant derivative of the Hessian along v versus the bound L |v|_inf |w|^2
            v = [[complex(RNG.gauss(0, 1), RNG.gauss(0, 1)) for _ in range(n - 1)] for _ in range(d)]
            vl = lin.lift(v)
            wv = [math.sqrt(dot(r, r).real) for r in vl]
            vl = [[a / t for a in r] for r, t in zip(vl, wv)]          # |v_i| = 1, |v|_inf = 1

            def transported(t):
                xx, ww = [], []
                for xi, vi, ui in zip(x, vl, u):
                    al = dot(vi, ui)
                    xx.append([math.cos(t) * a + math.sin(t) * b for a, b in zip(xi, vi)])
                    dx = [-math.sin(t) * a + math.cos(t) * b for a, b in zip(xi, vi)]
                    ww.append([p - al * b + al * q_ for p, b, q_ in zip(ui, vi, dx)])
                l2 = Lin(P, xx)
                cc = [[dot(b, wi) for b in Qi] for Qi, wi in zip(l2.Qb, ww)]
                return rdot(cc, l2.hess(cc))
            d3 = (transported(1e-4) - transported(-1e-4)) / 2e-4
            ratio3 = max(ratio3, abs(d3) / P.L)
            ratio1 = max(ratio1, abs(rdot(c, lin.hess(c))) / P.L1)
    assert worst_g < 1e-9 and worst_h < 1e-6 and worst_t < 1e-13
    assert ratio3 <= 1 and ratio1 <= 1
    report("gradient/Hessian vs finite differences", "err %.1e / %.1e" % (worst_g, worst_h))
    report("bounds L1 and L (covariant 3rd derivative)", "max ratios %.3f / %.3f" % (ratio1, ratio3))


def order_text(h):
    g = [r["g"] for r in h]
    return " ".join("%.1e" % t for t in g[-6:])


def check_superlinear(hist, label):
    """After the last non-Newton step the ratios g_{k+1}/g_k must drop towards 0."""
    last = max([k for k, r in enumerate(hist) if r["kind"] in ("damped", "gradient")], default=-1)
    g = [r["g"] for r in hist[last + 1:]]
    tail = [t for t in g if t < 0.5]
    rat = [b / a for a, b in zip(tail, tail[1:]) if b > 1e-13]
    assert len(rat) >= 2 and rat[-1] < 2e-2 and rat[-1] < rat[0], (label, tail)


def check_pcg_scaling():
    print("\n  Newton-PCG, random cubic graphs (cycle + matching), n = 3, random starts")
    print("     d   |E|  outer  max inner   field ops/(it d)  linalg ops/(inner d)   last |grad|")
    lin_ops, fld = [], []
    for d in (8, 16, 32, 64, 128):
        P = pair_problem(3, d, cycle_plus_matching(d), coupling=0.5)
        x, h = algorithm1(P, [rand_vec(3) for _ in range(d)], tol=1e-11)
        check_superlinear(h, d)
        loc = [r for r in h if r["g"] < 1e-1 and "ops" in r]
        full = [r for r in h[1:] if r["kind"] == "newton"]     # h[0] also pays the initial moments
        nf, ni = sum(r["ops"]["field"] for r in full), len(full)
        lo = sum(r["ops"]["linalg"] for r in loc) / (d * sum(r["inner"] + 1 for r in loc))
        lin_ops.append(lo)
        fld.append(nf / (ni * d))
        print("  %4d  %4d  %5d  %9d   %16.1f  %20.1f   %s" % (
            d, len(P.E), len(h) - 1, max(r["inner"] for r in loc), nf / (ni * d), lo, order_text(h)))
        # aufbau: at the limit every x_i is the simple ground state of its mean field
        lin = Lin(P, x)
        assert min(w[0] for w, _ in lin.eig_diag()) > 0
    assert max(fld) / min(fld) < 1.05 and max(lin_ops) / min(lin_ops) < 1.5
    report("linear-in-d cost, sparse graphs, Newton-PCG")


def check_tree():
    print("\n  Exact Newton by block elimination, ladders (treewidth 2), n = 3")
    print("     d   outer  width   linalg ops/(step d)  last |grad|")
    per = []
    for m in (4, 8, 16, 32):
        d = 2 * m
        edges = [(2 * a, 2 * a + 1) for a in range(m)] + [(2 * a + s, 2 * a + 2 + s) for a in range(m - 1) for s in (0, 1)]
        P = pair_problem(3, d, edges, coupling=0.5)
        x, h = algorithm1(P, [rand_vec(3) for _ in range(d)], "tree", tol=1e-11, order=list(range(d)))
        check_superlinear(h, d)
        w = max(r.get("width", 0) for r in h)
        ex = [r["ops"]["linalg"] for r in h if r["kind"] == "newton" and r["by"] != "pcg"]   # pure exact steps
        per.append(sum(ex) / (len(ex) * d))
        print("  %4d  %5d  %5d   %17.1f   %s" % (d, len(h) - 1, w, per[-1], order_text(h)))
        assert w <= 2
        if d == 8:                               # against a dense solve
            y = expmap(x, [[0.05 * (a - dot(p, r) * b) for a, b in zip(r, p)] for p, r in
                           zip(x, [rand_vec(3) for _ in x])])
            lin = Lin(P, y)
            c, _ = tree_newton(lin, list(range(d)))
            res = axpy(1.0, lin.hess(c), lin.g)
            assert nrm(res) < 1e-10 * nrm(lin.g)
            Hd = dense_hessian(lin)
            assert max(abs(Hd[a][b] - Hd[b][a]) for a in range(len(Hd)) for b in range(a)) < 1e-13
    assert max(per) / min(per) < 1.3
    report("exact Newton, bounded treewidth")


def check_rank():
    print("\n  Exact Newton, ALL pairs coupled with coupling rank R = 2, n = 3")
    print("     d   pairs  outer   total ops/(step d)  last |grad|")
    per = []
    for d in (8, 16, 32, 64):
        F = [rand_herm(3) for _ in range(d)]
        O = [[rand_herm(3) for _ in range(2)] for _ in range(d)]
        z = [[RNG.choice((-1, 1)) * RNG.uniform(0.5, 1) / math.sqrt(d) for _ in range(2)] for _ in range(d)]
        P = RankH(F, O, z, [1.0, -0.7])
        x, h = algorithm1(P, [rand_vec(3) for _ in range(d)], "rank", tol=1e-11)
        check_superlinear(h, d)
        ex = [sum(r["ops"].values()) for r in h if r["kind"] == "newton" and r["by"] != "pcg"]
        per.append(sum(ex) / (len(ex) * d))
        print("  %4d  %6d  %5d   %16.1f   %s" % (d, d * (d - 1) // 2, len(h) - 1, per[-1], order_text(h)))
        lin = Lin(P, expmap(x, [[0.1 * t for t in r] for r in Lin(P, x).lift([rand_vec(2) for _ in range(d)])]))
        c = rank_newton(lin)
        assert nrm(axpy(1.0, lin.hess(c), lin.g)) < 1e-9 * nrm(lin.g)
        if d == 8:                               # RankH agrees with the explicit pair list
            E = [(i, j, [[P.s[l] * z[i][l] * z[j][l] * t for t in r] for r in O[i][l]], O[j][l])
                 for l in range(2) for i in range(d) for j in range(i + 1, d)]
            P2 = PairH(F, E)
            l2 = Lin(P2, lin.x)
            assert abs(P2.energy(lin.x) - P.energy(lin.x)) < 1e-12
            assert nrm(axpy(-1.0, l2.g, lin.g)) < 1e-12
            assert nrm(axpy(-1.0, l2.hess(c), lin.hess(c))) < 1e-11 * (1 + nrm(lin.hess(c)))
    assert max(per) / min(per) < 1.3
    report("exact Newton, dense graph of bounded rank")


def ground(M):
    return eigh(M)[1][0]


def scf_jacobi(P, x):
    return [ground(M) for M in P.fields(P.moments(x))]


def check_scf():
    X = [[0j, 1 + 0j], [1 + 0j, 0j]]
    Z = [[1 + 0j, 0j], [0j, -1 + 0j]]
    s = 1 / math.sqrt(2)
    print("\n  Frustrated example F_i = -X, J sum_{i<j} Z_i Z_j; minimizer |+>^d")
    for d, J in ((3, 0.4), (3, 0.6), (8, 0.5), (24, 0.5)):
        P = PairH([[[-t for t in r] for r in X]] * d,
                  [(i, j, [[J * t for t in r] for r in Z], Z) for i in range(d) for j in range(i + 1, d)])
        xs = [[s + 0j, s + 0j] for _ in range(d)]
        l0 = Lin(P, xs)
        w = eigh(dense_hessian(l0))[0]
        assert abs(w[0] - 4 * (1 - J)) < 1e-10 and abs(w[-1] - max(4, 4 * (1 + (d - 1) * J))) < 1e-10
        u = l0.lift([[complex(0.01 * (1 + 0.1 * math.sin(i)), 0.004)] for i in range(d)])
        x0 = expmap(xs, u)
        y, dd = x0, [dist(x0, xs)]
        for _ in range(40):
            y = scf_jacobi(P, y)
            dd.append(dist(y, xs))
        x, h = algorithm1(P, x0, tol=1e-12, rel_floor=1e-3)
        err = dist(x, xs)
        assert err < 1e-10 and max(r["inner"] for r in h) <= 3
        assert (dd[-1] > 0.1) == ((d - 1) * J > 1)
        print("    d=%2d J=%.1f  SCF factor (d-1)J=%.2f: dist %.1e -> %.1e | Newton-PCG: %d its, dist %.1e" % (
            d, J, (d - 1) * J, dd[0], dd[-1], len(h) - 1, err))
    report("SCF diverges at a strict global minimizer; Newton converges")

    # observed Jacobi SCF rate equals rho(D^{-1} O)
    P = pair_problem(3, 6, cycle_plus_matching(6), coupling=0.5)
    x, h = algorithm1(P, [rand_vec(3) for _ in range(6)], tol=1e-12)
    lin = Lin(P, x)
    c = [rand_vec(2) for _ in range(6)]
    for _ in range(400):
        c = lin.prec(P.offdiag(lin.tv, c), 0.0)
        c = lin.prec(P.offdiag(lin.tv, c), 0.0)
        t = nrm(c)
        c = [[a / t for a in r] for r in c]
    rho = math.sqrt(t)
    y = expmap(x, [[1e-3 * a for a in r] for r in lin.lift([rand_vec(2) for _ in range(6)])])
    e = [dist(y, x)]
    for _ in range(12):
        y = scf_jacobi(P, y)
        e.append(dist(y, x))
    obs = (e[12] / e[6]) ** (1 / 6)
    assert abs(obs - rho) < 0.12 * rho + 0.02
    report("Jacobi SCF is only linear", "rate %.4f, rho(D^-1 O) = %.4f" % (obs, rho))


def check_theorem_constants():
    """Newton recursion g+ <= (eta + 9/8 beta^2 L g) g and the PCG count of Theorem 5."""
    for d in (6, 12):
        edges = cycle_plus_matching(d)
        P = pair_problem(2, d, edges, coupling=0.25)
        x, _ = algorithm1(P, [rand_vec(2) for _ in range(d)], tol=1e-13)
        lin = Lin(P, x)
        w, _ = eigh(dense_hessian(lin))
        m = w[0]
        assert m > 0 and w[-1] <= P.L1
        beta = 2 / m
        r0 = 1 / (4 * beta ** 2 * P.L)
        # preconditioned spectrum: lambda_max <= chromatic number (<= 4 here), lambda_min = nu
        ed = lin.eig_diag()
        cols = []
        for i in range(d):
            for wv in (1.0, 1j):
                c = [[0j] for _ in range(d)]
                c[i][0] = wv / math.sqrt(ed[i][0][0])
                hc = lin.hess(c)
                cols.append([t for j, r in enumerate(hc) for t in to_real([r[0] / math.sqrt(ed[j][0][0])])])
        lam, _ = eigh(cols)
        assert lam[0] > 0 and lam[-1] <= 4 + 1e-9
        for eta in (0.5, 0.1, 1e-3, 0.0):
            c = [rand_vec(1) for _ in range(d)]
            # largest perturbation whose gradient is within the theorem radius
            t = 0.9 * r0 / P.L1 / math.sqrt(d)
            y = expmap(x, [[t * a for a in r] for r in lin.lift(c)])
            l1 = Lin(P, y)
            g = nrm(l1.g)
            assert g <= r0
            floor = 1e-6
            cc, k = pcg(l1, max(eta, 1e-9), floor)
            y1 = expmap(y, l1.lift(cc))
            g1 = nrm(Lin(P, y1).g)
            assert g1 <= (max(eta, 1e-9) + 9 / 8 * beta ** 2 * P.L * g) * g * (1 + 1e-6) + 1e-14
            if eta > 0:
                kap = 1.05 * lam[-1] / lam[0]
                assert k <= math.ceil(math.sqrt(kap) / 2 * math.log(2 * math.sqrt(2 * P.L1 / m) / eta))
    report("explicit constants of Theorems 4 and 5")


def check_uniform_basin():
    """Site-wise (max-norm) radius: fixed per-site perturbation, growing d."""
    its = []
    for d in (8, 32, 128):
        P = pair_problem(2, d, [(i, i + 1) for i in range(d - 1)], coupling=0.1)
        # F_i = -Z like: gap 2, so the block diagonal dominates
        P = PairH([[[-1 + 0j, 0j], [0j, 1 + 0j]] for _ in range(d)], P.E)
        x, _ = algorithm1(P, [[1 + 0j, 0j]] * d, tol=1e-13)
        lin = Lin(P, x)
        y = expmap(x, [[0.3 * a for a in r] for r in lin.lift([rand_vec(1) for _ in range(d)])])
        _, h = algorithm1(P, y, "tree", tol=1e-12 * math.sqrt(d), order=list(range(d)))
        assert all(r["kind"] in ("newton", "stop") for r in h)
        its.append(len(h) - 1)
    assert max(its) - min(its) <= 1
    report("site-wise basin independent of d", "per-site error 0.3, iterations %s" % its)


def check_slow_inner():
    """Q-superlinear with a prescribed, slowly growing number of inner steps."""
    P = pair_problem(3, 24, cycle_plus_matching(24), coupling=0.5)
    x = [rand_vec(3) for _ in range(24)]
    x, _ = algorithm1(P, x, tol=1e-2)
    floor = 1e-2 * P.L1
    g = []
    for k in range(40):
        lin = Lin(P, x)
        g.append(nrm(lin.g))
        if g[-1] < 1e-11:
            break
        c, _ = pcg(lin, 0.0, floor, qmax=2 + 2 * k)
        x = expmap(x, lin.lift(c))
    rat = [b / a for a, b in zip(g, g[1:]) if b > 1e-12]
    assert rat[-1] < 0.1 * rat[0]
    report("superlinear with inner steps 2+2k", "ratios " + " ".join("%.0e" % t for t in rat))


# --- 400 digit confirmation of the order ------------------------------------
def dcossin(t2):
    """cos(sqrt t2), sin(sqrt t2)/sqrt t2 by Taylor series."""
    c = s = term_c = term_s = Decimal(1)
    k = 0
    while abs(term_c) + abs(term_s) > Decimal(10) ** (-getcontext().prec - 5):
        k += 1
        term_c = -term_c * t2 / ((2 * k - 1) * (2 * k))
        term_s = -term_s * t2 / ((2 * k) * (2 * k + 1))
        c, s = c + term_c, s + term_s
    return c, s


def check_order():
    getcontext().prec = 400
    n, d = 3, 4
    D = Decimal

    def sym(scale):
        A = [[D(0)] * n for _ in range(n)]
        for a in range(n):
            for b in range(a + 1):
                A[a][b] = A[b][a] = D(RNG.randint(-99, 99)) / 100 * D(scale)
        return A
    F = [[[(D(a) if a == b else D(0)) + t for b, t in enumerate(r)] for a, r in enumerate(sym("0.2"))] for _ in range(d)]
    E = [(i, (i + 1) % d, sym("0.3"), sym("0.5")) for i in range(d)]
    ip = lambda a, b: sum((p * r for p, r in zip(a, b)), D(0))
    ap = lambda A, v: [ip(r, v) for r in A]

    def assemble(x):
        M = [[list(r) for r in A] for A in F]
        vec = []
        for (i, j, G, K) in E:
            Gx, Kx = ap(G, x[i]), ap(K, x[j])
            g, k = ip(x[i], Gx), ip(x[j], Kx)
            vec.append((Gx, Kx))
            for a in range(n):
                for b in range(n):
                    M[i][a][b] += k * G[a][b]
                    M[j][a][b] += g * K[a][b]
        B = []
        for xi in x:                                    # Householder basis
            s = D(1) if xi[0] >= 0 else D(-1)
            w = [xi[0] + s] + list(xi[1:])
            nn = ip(w, w)
            B.append([[(D(1) if a == k else D(0)) - 2 * w[a] * w[k] / nn for a in range(n)] for k in range(1, n)])
        N = d * (n - 1)
        H = [[D(0)] * N for _ in range(N)]
        gr = []
        for i in range(d):
            Mx = ap(M[i], x[i])
            mu = ip(x[i], Mx)
            gr += [2 * ip(b, Mx) for b in B[i]]
            for a in range(n - 1):
                Mb = ap(M[i], B[i][a])
                for b in range(n - 1):
                    H[i * (n - 1) + a][i * (n - 1) + b] += 2 * (ip(B[i][b], Mb) - (mu if a == b else 0))
        for (i, j, _, _), (Gx, Kx) in zip(E, vec):
            for a in range(n - 1):
                for b in range(n - 1):
                    t = 4 * ip(B[i][a], Gx) * ip(B[j][b], Kx)
                    H[i * (n - 1) + a][j * (n - 1) + b] += t
                    H[j * (n - 1) + b][i * (n - 1) + a] += t
        return gr, H, B

    def run(theta):
        x = [[D(1), D("0.05") * (i + 1), D("-0.04")] for i in range(d)]
        x = [[t / ip(v, v).sqrt() for t in v] for v in x]
        out = []
        for _ in range(12):
            gr, H, B = assemble(x)
            g = ip(gr, gr).sqrt()
            out.append(g)
            if g < D(10) ** -150:
                break
            c = [r[0] for r in lu_solve(H, [[-t] for t in gr])]
            if theta is not None:                       # inexact step with residual |g|^(1+theta)/20
                pert = [r[0] for r in lu_solve(H, [[(g ** (1 + theta) / 20) if k == 0 else D(0)] for k in range(len(gr))])]
                c = [a + b for a, b in zip(c, pert)]
            y = []
            for i in range(d):
                u = [sum((c[i * (n - 1) + k] * B[i][k][a] for k in range(n - 1)), D(0)) for a in range(n)]
                cs, sn = dcossin(ip(u, u))
                v = [cs * p + sn * r for p, r in zip(x[i], u)]
                s = ip(v, v).sqrt()
                y.append([t / s for t in v])
            x = y
        lg = [float(t.log10()) for t in out]
        return lg, lg[-1] / lg[-2]
    lg, o = run(None)
    assert 1.85 < o < 2.2, (lg, o)
    lg2, o2 = run(D("0.5"))
    assert 1.4 < o2 < 1.6, (lg2, o2)
    report("order 2 (exact Newton), 400 digits", "log10|g|: " + " ".join("%.1f" % t for t in lg))
    report("order 1.5 (forcing |g|^0.5/20), 400 digits", "log10|g|: " + " ".join("%.1f" % t for t in lg2))


def main():
    check_exact()
    check_calculus()
    check_theorem_constants()
    check_pcg_scaling()
    check_tree()
    check_rank()
    check_scf()
    check_uniform_basin()
    check_slow_inner()
    check_order()
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
