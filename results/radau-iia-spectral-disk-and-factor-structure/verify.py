#!/usr/bin/env python3
"""Deterministic standard-library verifier for PROOF.md (IE-27, Radau IIA disk).

What is proved by running this file (see PROOF.md, Section 6):
  for every stage number q in the requested range (default 2..200) and every
  real mu > 0,   rho((I + mu L_q^{-1})^{-1} (U_q - I)) <= ||U_q - I||_2 < 1.

Trust base: Python integers, and IEEE-754 binary64 arithmetic with rounding to
nearest.  Every floating-point step is covered by an explicit a priori error
bound.  Eigenvectors computed here are only candidates: nothing relies on them
being accurate, because the residual of the candidate square root is bounded.

Usage:  python3 -IB verify.py [--min-q A] [--max-q B] [--jobs J]
"""
import sys

if sys.flags.optimize or not __debug__:
    sys.stderr.write("verify.py: refusing to run with -O or -OO\n")
    raise SystemExit(2)

import math
import os
import time
from fractions import Fraction as Fr
from operator import mul

U = 2.0 ** -53          # unit roundoff of binary64
SAFE = 1.0 + 1e-9       # inflation for the short scalar computations on bounds
TINY = 1e-250           # crude cover for underflow in products


class Reject(Exception):
    """A certificate condition failed."""


def need(cond, msg):
    if not cond:
        raise Reject(msg)


# ---------------------------------------------------------------------------
# 1.  Radau nodes with exact integer sign checks, and the exact Cauchy form.
# ---------------------------------------------------------------------------

def node_poly(q):
    """Integer coefficients (ascending) of P_q(2t-1) - P_{q-1}(2t-1)."""
    def leg(n):
        return [(-1) ** (n + k) * math.comb(n, k) * math.comb(n + k, k)
                for k in range(n + 1)]
    a, b = leg(q), leg(q - 1) + [0]
    return [x - y for x, y in zip(a, b)]


def sign_at(coef, m, bits):
    """Exact sign of sum coef[k] t^k at the dyadic t = m / 2^bits."""
    acc, sh = coef[-1], 0
    for a in reversed(coef[:-1]):
        sh += bits
        acc = acc * m + (a << sh)
    return (acc > 0) - (acc < 0)


def nodes(q, bits):
    """Integers m_i with |c_i - m_i/2^bits| <= 2^(8-bits); the last is exact."""
    one = 1 << bits
    out = []
    for m in range(q - 1, 0, -1):
        t = int((1.0 + math.cos((m + 0.25) * math.pi / q)) / 2 * 2 ** 60) << (bits - 60)
        for _ in range(60):
            x = 2 * t - one
            p0, p1 = one, x
            for k in range(1, q):
                p0, p1 = p1, (((2 * k + 1) * x * p1 >> bits) - k * p0) // (k + 1)
            # derivative in t of P_q - P_{q-1}, from the Legendre relations
            den = x * x - one * one                       # scale 2^(2 bits)
            pm = ((2 * q - 1) * (x * p0 >> bits) - q * p1) // (q - 1)
            dq = q * (x * p1 - p0 * one) * one // den
            dq1 = (q - 1) * (x * p0 - pm * one) * one // den
            step = (p1 - p0) * one // (2 * (dq - dq1))
            t -= step
            if abs(step) < 16:
                break
        out.append(t)
    out.append(one)
    coef = node_poly(q)
    need(sum(coef) == 0, "t = 1 is not a root")
    err = 1 << 8
    prev = 0
    for t in out[:-1]:
        need(t - err > prev and t + err < one, "node brackets overlap")
        need(sign_at(coef, t - err, bits) * sign_at(coef, t + err, bits) < 0,
             "node bracket has no sign change")
        prev = t + err
    return out, err


def cauchy_int(c, q, bits):
    """Rounded C = V^{-1} A^{-1} V, scale 2^bits (formula (2.1) of PROOF.md)."""
    sq = 1 << (2 * bits)
    C = [[sq // (c[i] - c[j]) if i != j else 0 for j in range(q)] for i in range(q)]
    for i in range(q - 1):
        C[i][i] = sq // (2 * c[i])
    C[q - 1][q - 1] = (q * q + 1) << (bits - 1)
    return C


def lu_int(C, q, bits):
    """Fixed point Crout LU: C ~ L W, W unit upper triangular."""
    A = [row[:] for row in C]
    L = [[0] * q for _ in range(q)]
    W = [[0] * q for _ in range(q)]
    for k in range(q):
        piv = A[k][k]
        need(piv > 0, "nonpositive pivot")
        for i in range(k, q):
            L[i][k] = A[i][k]
        W[k] = [0] * k + [(x << bits) // piv for x in A[k][k:]]
        tail = W[k][k + 1:]
        for i in range(k + 1, q):
            f = A[i][k]
            A[i][k + 1:] = [x - (f * y >> bits) for x, y in zip(A[i][k + 1:], tail)]
    return L, W


def lbig2(n):
    return n.bit_length()


def factors(q):
    """Floats Lf, Nf with |Lf - L| <= 2U|Lf| + e0 and |Nf - N| <= 2U|Nf| + e0."""
    bits = 288
    c, err = nodes(q, bits)
    one = 1 << bits
    gap = min(min(c[i + 1] - c[i] for i in range(q - 1)), c[0])
    C = cauchy_int(c, q, bits)
    Lc, Wc = lu_int(C, q, bits)
    # exact residual of the fixed point factorization, scale 2^(2 bits)
    res = 0
    Wt = [[Wc[i][j] for i in range(q)] for j in range(q)]
    for i in range(q):
        Li = Lc[i]
        for j in range(q):
            m = min(i, j) + 1
            d = (C[i][j] << bits) - sum(map(mul, Li[:m], Wt[j][:m]))
            if abs(d) > res:
                res = abs(d)
    # Sign pattern (Theorem 3.1) and stochasticity (Theorem 2.2), as checks.
    for i in range(q):
        need(all(x > 0 for x in Lc[i][:i + 1]), "sign pattern of L")
        need(all(x < 0 for x in Wc[i][i + 1:]), "sign pattern of U")
        target = one if i == q - 1 else 0
        need(abs(sum(Wc[i]) - target) < one >> 120, "row sums of U")
    need(abs(Lc[q - 1][q - 1] - q * q * one) < one >> 120, "L_qq = q^2")
    # log2 upper bounds.  |C - Ctilde| <= 4 err/gap^2 (nodes) + 1 ulp (rounding).
    e_nodes = 2 + lbig2(err) - bits + 2 * (bits - lbig2(gap) + 1)
    e_res = lbig2(res) - 2 * bits
    logE = max(e_nodes, 1 - bits, e_res) + 2 + lbig2(q)          # Frobenius
    # W = I - P with P >= 0 strictly upper and row sums <= 1 + 2^-120, hence
    # 0 <= (W^{-1})_ij <= (1 + 2^-120)^q < 2 and ||W^{-1}||_F <= 2q.
    log_inv_W = lbig2(q) + 1
    # ||L^{-1}|| from a float inverse X with a bounded residual ||I - L X|| < 1/2.
    Lx = [[a / one for a in r[:i + 1]] for i, r in enumerate(Lc)]
    X = lower_inverse(Lx)
    resid = lower_residual(Lx, X)
    fLx = SAFE * math.sqrt(sum(dot(r, r) for r in Lx))
    fX = fro(X)
    need(resid + gam(q + 6) * fLx * fX + 4 * U * q < 0.5, "inverse of L")
    log_inv_L = math.log2(2 * fX) + 0.01
    logF = logE + log_inv_W + log_inv_L + 1
    need(logF < -100, "LU residual too large")
    logL = max(lbig2(max(r)) for r in Lc) - bits + lbig2(q)
    # Node products v_i = c_i prod_{j != i} (c_i - c_j), kept to `bits` bits.
    v = []
    for i in range(q):
        m, s = c[i], 0
        for j in range(q):
            if j != i:
                m *= c[i] - c[j]
                x = max(0, m.bit_length() - bits)
                m = (m >> x) if m >= 0 else -((-m) >> x)
                s += x
        v.append((m, s))
    smin = min(s for _, s in v)
    v = [m << (s - smin) for m, s in v]
    vb = [abs(x).bit_length() for x in v]
    logkap = max(vb) - min(vb) + 1
    # relative error of v: q factors, each perturbed by <= 2 err/gap + 2^(2-bits)
    logv = lbig2(q) + 3 + max(lbig2(err) - lbig2(gap) + 2, 2 - bits)
    need(logv < -100, "node products too inaccurate")
    loge0 = 6 + 2 * logkap + max(logL, 1) + max(logF, logv)
    need(loge0 < -80, "conversion error too large")
    def conv(M):
        # true division of integers is correctly rounded
        return [[(M[i][j] * v[i]) / (v[j] << bits) if M[i][j] else 0.0
                 for j in range(q)] for i in range(q)]
    Lf, Uf = conv(Lc), conv(Wc)
    for i in range(q):
        need(Uf[i][i] == 1.0, "unit diagonal")
        Uf[i][i] = 0.0
    return Lf, Uf, 2.0 ** -80


# ---------------------------------------------------------------------------
# 2.  Floating-point linear algebra with a priori error bounds.
# ---------------------------------------------------------------------------

def gam(n):
    return SAFE * n * U / (1 - n * U)


def dot(x, y):
    return sum(map(mul, x, y))


def xdot(x, y):
    """Correctly rounded sum of rounded products: error <= XU sum |x_i y_i|."""
    return math.fsum(map(mul, x, y))


XU = 2.01 * U


def fro(M):
    return SAFE * math.sqrt(sum(dot(r, r) for r in M))


def transpose(M):
    return [list(r) for r in zip(*M)]


def gram(M):
    """fl(M M^T) with xdot, symmetric by construction."""
    n = len(M)
    G = [[0.0] * n for _ in range(n)]
    for i in range(n):
        Mi = M[i]
        for j in range(i + 1):
            G[i][j] = G[j][i] = xdot(Mi, M[j])
    return G


def lower_inverse(T):
    """Float inverse of a lower triangular matrix given by truncated rows."""
    q = len(T)
    B = []
    for i in range(q):
        row = [0.0] * q
        for k in range(i):
            f = T[i][k]
            row[:k + 1] = [a - f * b for a, b in zip(row, B[k][:k + 1])]
        row[i] += 1.0
        B.append([w / T[i][i] for w in row])
    return B


def lower_residual(T, B):
    """Computed Frobenius norm of T B - I (rounding is accounted by callers)."""
    Bt = transpose(B)
    return fro([[dot(T[i], Bt[j][:i + 1]) - (1.0 if i == j else 0.0)
                 for j in range(len(T))] for i in range(len(T))])


def cholesky_ok(A):
    """True if floating-point Cholesky of the symmetric A runs to completion."""
    n = len(A)
    R = []
    for i in range(n):
        Ai, row = A[i], []
        for j in range(i):
            Rj = R[j]
            row.append((Ai[j] - dot(row, Rj[:j])) / Rj[j])
        d = Ai[i] - dot(row, row)
        if not d > 0.0:
            return False
        row.append(math.sqrt(d))
        R.append(row)
    return True


def sym_eig(A):
    """Householder tridiagonalization and implicit QL.  Candidate only."""
    n = len(A)
    A = [r[:] for r in A]
    refl = []
    for k in range(n - 2):
        x = A[k][k + 1:]
        s = math.sqrt(dot(x, x))
        if s == 0.0:
            continue
        x[0] += math.copysign(s, x[0])
        nx = math.sqrt(dot(x, x))
        x = [t / nx for t in x]
        rows = [r[k + 1:] for r in A[k + 1:]]
        p = [dot(r, x) for r in rows]
        h = dot(p, x)
        w = [a - h * b for a, b in zip(p, x)]
        for i, r in enumerate(rows):
            xi, wi = 2 * x[i], 2 * w[i]
            A[k + 1 + i][k + 1:] = [t - xi * b - wi * a for t, a, b in zip(r, x, w)]
        a = A[k][k + 1:]
        f = 2 * dot(a, x)
        a = [t - f * y for t, y in zip(a, x)]
        A[k][k + 1:] = a
        for i in range(k + 1, n):
            A[i][k] = a[i - k - 1]
        refl.append((k + 1, x))
    d = [A[i][i] for i in range(n)]
    e = [A[i][i + 1] for i in range(n - 1)] + [0.0]
    Z = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for l in range(n):
        for _ in range(200):
            m = l
            while m < n - 1 and abs(e[m]) > 1e-17 * (abs(d[m]) + abs(d[m + 1])):
                m += 1
            if m == l:
                break
            g = (d[l + 1] - d[l]) / (2 * e[l])
            r = math.hypot(g, 1.0)
            g = d[m] - d[l] + e[l] / (g + math.copysign(r, g))
            s = c = 1.0
            p = 0.0
            done = True
            for i in range(m - 1, l - 1, -1):
                f, b = s * e[i], c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    done = False
                    break
                s, c = f / r, g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
                a1, a0 = Z[i + 1], Z[i]
                Z[i + 1] = [s * y + c * x for x, y in zip(a1, a0)]
                Z[i] = [c * y - s * x for x, y in zip(a1, a0)]
            if done:
                d[l] -= p
                e[l] = g
                e[m] = 0.0
    for off, x in reversed(refl):
        for z in Z:
            f = 2 * dot(z[off:], x)
            z[off:] = [t - f * y for t, y in zip(z[off:], x)]
    return d, Z


# ---------------------------------------------------------------------------
# 3.  The one-inequality certificate for all mu > 0 (Theorem 5.2).
# ---------------------------------------------------------------------------

def certify(L, N, e0, delta=0.5):
    """Certify rho((I + mu L^{-1})^{-1} N) <= ||N||_2 for all mu > 0.

    L, N are float matrices approximating the true factors with entrywise
    error <= 2U|x| + e0.  Raises Reject if any condition fails.
    """
    q = len(L)
    g = gam(q + 4)
    fL, fN = fro(L), fro(N)
    dL = SAFE * (2 * U * fL + q * e0)
    dN = SAFE * (2 * U * fN + q * e0)
    Nt = transpose(N)
    aN = [[abs(x) for x in r] for r in N]
    aNt = [[abs(x) for x in r] for r in Nt]
    sgn = [(-1.0) ** i for i in range(q)]
    # (a) lower bound t <= ||N||_2^2 from a trial vector v
    x = [1.0] * q
    for _ in range(400):
        y = [dot(r, x) for r in aNt]
        x = [dot(r, y) for r in aN]
        s = math.sqrt(dot(x, x))
        x = [t / s for t in x]
    v = [a * b for a, b in zip(x, sgn)]
    y = [dot(r, v) for r in Nt]
    nv, ny = math.sqrt(dot(v, v)), math.sqrt(dot(y, y))
    r_lo = (ny * (1 - 1e-13) - (g * fN + dN) * nv * SAFE) / (nv * (1 + 1e-13))
    need(r_lo > 0, "no positive lower bound for r")
    t = r_lo * r_lo * (1 - 1e-15)
    # upper bound for r by the Schur test with a positive vector
    z = [w + 1e-3 / q for w in x]
    y = [dot(r, z) for r in aNt]
    x2 = [dot(r, y) for r in aN]
    r_hi = math.sqrt(max(a / b for a, b in zip(x2, z)) * (1 + 1e-10)) + dN
    # (b) K = L (I - N N^T / t) L^T and a candidate square root R
    Lr = [r[:i + 1] for i, r in enumerate(L)]
    E = [[xdot(Lr[i], Nt[j][:i + 1]) for j in range(q)] for i in range(q)]
    fE = fro(E)
    dE = SAFE * (XU * fL * fN + dL * (fN + dN) + fL * dN)
    G1, G2 = gram(L), gram(E)
    K = [[a - b / t for a, b in zip(r, s)] for r, s in zip(G1, G2)]
    fE0 = fE + dE
    dK = SAFE * (XU * fL ** 2 + 2 * fL * dL + dL ** 2
                 + (XU * fE ** 2 + 2 * fE * dE + dE ** 2) / t
                 + 4 * U * (fL ** 2 + fE0 ** 2 / t))
    lam, Z = sym_eig(K)
    W = [[w * math.sqrt(math.sqrt(l)) for w in z] for l, z in zip(lam, Z) if l > 0]
    R = gram(transpose(W))
    fR = fro(R)
    RR = gram(R)
    eps = SAFE * (fro([[a - b for a, b in zip(r, s)] for r, s in zip(K, RR)])
                  + dK + XU * fR ** 2 + 4 * U * (fro(K) + fR ** 2)) + TINY
    # (c) L + L^T + 2R - delta I is positive definite
    S = [[L[i][j] + L[j][i] + 2 * R[i][j] for j in range(q)] for i in range(q)]
    fS = fro(S)
    for i in range(q):
        for j in range(i):
            S[i][j] = S[j][i]
        S[i][i] -= delta
    need(cholesky_ok(S), "L + L^T + 2R - delta I failed Cholesky")
    trace = SAFE * sum(abs(S[i][i]) for i in range(q))
    loss = SAFE * (gam(q + 6) * trace * 1.01 + 2 * dL + 8 * U * (2 * fL + 2 * fR + fS + q * delta))
    d_true = (delta - loss) * (1 - 1e-12)
    need(d_true > 0, "positive definiteness margin lost")
    # (d) ||L^{-1}|| bound; the small-shift range must overlap
    B = lower_inverse(Lr)
    fB = fro(B)
    resid = lower_residual(Lr, B)
    eta = SAFE * (resid + g * fL * fB + dL * fB + 4 * U * q)
    need(eta < 0.5, "inverse residual")
    normB = SAFE * fB / (1 - eta)
    mu_small = (1 - 1e-12) / (q * normB)
    mu_cert = eps / d_true * SAFE
    need(mu_cert < mu_small, "shift ranges do not overlap")
    return r_lo, r_hi, mu_cert, mu_small


def stage(q):
    t0 = time.time()
    try:
        L, N, e0 = factors(q)
        lo, hi, a, b = certify(L, N, e0)
        need(hi < 1.0, "norm of U - I not certified < 1")
        need(hi - lo < 1e-3, "loose enclosure of r")
        return q, True, (lo, hi, a, b, time.time() - t0)
    except Reject as ex:
        return q, False, str(ex)


# ---------------------------------------------------------------------------
# 4.  Exact checks of the algebra, from the definition of the Butcher matrix.
# ---------------------------------------------------------------------------

class Q6:
    """Exact arithmetic in Q(sqrt 6), for the two and three stage methods."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    @staticmethod
    def of(x):
        return x if isinstance(x, Q6) else Q6(x)

    def __add__(self, o):
        o = Q6.of(o)
        return Q6(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __neg__(self):
        return Q6(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-Q6.of(o))

    def __rsub__(self, o):
        return Q6.of(o) - self

    def __mul__(self, o):
        o = Q6.of(o)
        return Q6(self.a * o.a + 6 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Q6.of(o)
        n = o.a * o.a - 6 * o.b * o.b
        return self * Q6(o.a / n, -o.b / n)

    def __rtruediv__(self, o):
        return Q6.of(o) / self

    def __eq__(self, o):
        o = Q6.of(o)
        return self.a == o.a and self.b == o.b

    def sign(self):
        a, b = self.a, self.b
        sa, sb = (a > 0) - (a < 0), (b > 0) - (b < 0)
        if sa == sb or sb == 0:
            return sa
        if sa == 0:
            return sb
        return sa if a * a > 6 * b * b else sb


def pmul(p, r):
    out = [Q6(0)] * (len(p) + len(r) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(r):
            out[i + j] = out[i + j] + a * b
    return out


def pval(p, t):
    acc = Q6(0)
    for a in reversed(p):
        acc = acc * t + a
    return acc


def solve_exact(M, rhs):
    n = len(M)
    A = [list(map(Q6.of, M[i])) + [Q6.of(x) for x in rhs[i]] for i in range(n)]
    for k in range(n):
        p = next(i for i in range(k, n) if A[i][k].sign() != 0)
        A[k], A[p] = A[p], A[k]
        A[k] = [x / A[k][k] for x in A[k]]
        for i in range(n):
            if i != k:
                f = A[i][k]
                A[i] = [x - f * y for x, y in zip(A[i], A[k])]
    return [r[n:] for r in A]


def exact_small_cases():
    cases = {2: [Q6(Fr(1, 3)), Q6(1)],
             3: [Q6(Fr(4, 10), Fr(-1, 10)), Q6(Fr(4, 10), Fr(1, 10)), Q6(1)]}
    for q, c in cases.items():
        coef = [Q6(x) for x in node_poly(q)]
        assert all(pval(coef, t) == 0 for t in c)
        # Butcher matrix from its definition
        A = [[None] * q for _ in range(q)]
        for j in range(q):
            p = [Q6(1)]
            for k in range(q):
                if k != j:
                    d = c[j] - c[k]
                    p = pmul(p, [-c[k] / d, 1 / d])
            P = [Q6(0)] + [a / (n + 1) for n, a in enumerate(p)]
            for i in range(q):
                A[i][j] = pval(P, c[i])
        I = [[1 if i == j else 0 for j in range(q)] for i in range(q)]
        D = solve_exact(A, I)
        v = []
        for i in range(q):
            t = c[i]
            for j in range(q):
                if j != i:
                    t = t * (c[i] - c[j])
            v.append(t)
        # formula (2.1) and Theorem 2.2
        for i in range(q):
            row = Q6(0)
            for j in range(q):
                cij = D[i][j] * v[j] / v[i]
                want = (1 / (c[i] - c[j]) if i != j else
                        (1 / (2 * c[i]) if i < q - 1 else Q6(Fr(q * q + 1, 2))))
                assert cij == want
                row = row + cij
            assert row == (q * q if i == q - 1 else 0)
        # weights: w_i v_i^2 = c_i v_q^2 / q^2
        for i in range(q):
            assert A[q - 1][i] * v[i] * v[i] == c[i] * v[q - 1] * v[q - 1] / (q * q)
        # Crout LU, sign pattern, quadrature form of U
        L = [[Q6(0)] * q for _ in range(q)]
        W = [[Q6(int(i == j)) for j in range(q)] for i in range(q)]
        for k in range(q):
            for i in range(k, q):
                L[i][k] = D[i][k] - sum((L[i][m] * W[m][k] for m in range(k)), Q6(0))
            for j in range(k + 1, q):
                W[k][j] = (D[k][j] - sum((L[k][m] * W[m][j] for m in range(k)), Q6(0))) / L[k][k]
        assert L[q - 1][q - 1] == q * q
        for i in range(q):
            for j in range(q):
                if i >= j:
                    assert L[i][j].sign() == (-1) ** (i - j)
                if j > i:
                    assert W[i][j].sign() == (-1) ** (j - i - 1)
        if q == 2:
            assert W[0][1] == Fr(1, 3) and L[0][0] == Fr(3, 2)
        if q == 3:
            assert W[0][1] == Q6(Fr(-53, 25), Fr(76, 75))
            assert W[0][2] == Q6(Fr(16, 25), Fr(-22, 75))
            assert W[1][2] == Q6(Fr(2, 25), Fr(3, 25))
    print("exact: q = 2, 3 from the definition of A_q: Cauchy form, Stieltjes row sums,")
    print("       weights, L_qq = q^2, checkerboard signs  OK")


def exact_diagonal_identities():
    """D_qq = (q^2+1)/2 and (t R')' = 0 at the interior nodes, for q <= 40.

    With f = P_q - P_{q-1} in the variable t, the polynomial (t f')' is
    divisible by f/(t-1); both facts are integer polynomial identities."""
    for q in range(2, 41):
        f = node_poly(q)
        f1 = [k * a for k, a in enumerate(f)][1:]
        f2 = [k * a for k, a in enumerate(f1)][1:]
        assert sum(f1) != 0 and sum(f2) == (q * q - 1) * sum(f1)
        g = [0] + f1
        g1 = [k * a for k, a in enumerate(g)][1:]
        # J = f / (t - 1) by synthetic division
        J, acc = [], 0
        for a in reversed(f):
            acc += a
            J.append(acc)
        assert J.pop() == 0
        J.reverse()
        assert len(J) == len(g1) == q
        assert all(a * J[-1] == b * g1[-1] for a, b in zip(g1, J))
    print("exact: (t f')' is proportional to f/(t-1) and f''(1) = (q^2-1) f'(1), 2 <= q <= 40  OK")


def negative_controls():
    """The certificate must reject a false statement and corrupted Radau data."""
    # Holden's generic example: rho = 1/8 > ||N|| = 1/10 at mu = 1
    B = [[Fr(1), Fr(0)], [Fr(5), Fr(1)]]
    P = [[1 + B[0][0], B[0][1]], [B[1][0], 1 + B[1][1]]]
    x0 = Fr(1, 10) / P[0][0]
    x1 = -P[1][0] * x0 / P[1][1]
    assert abs(x1) == Fr(1, 8) > Fr(1, 10)
    bad = 0
    try:
        certify([[1.0, 0.0], [-5.0, 1.0]], [[0.0, 0.1], [0.0, 0.0]], 0.0)
    except Reject:
        bad += 1
    L, N, e0 = factors(6)
    L[5][0] *= 40.0
    try:
        certify(L, N, e0)
    except Reject:
        bad += 1
    assert bad == 2
    print("negative controls: both false inputs rejected  OK")


def main():
    lo, hi, jobs = 2, 200, os.cpu_count() or 1
    a = sys.argv[1:]
    while a:
        key = a.pop(0)
        if key not in ("--min-q", "--max-q", "--jobs") or not a:
            raise SystemExit(__doc__)
        val = int(a.pop(0))
        if key == "--min-q":
            lo = val
        elif key == "--max-q":
            hi = val
        else:
            jobs = val
    if not 2 <= lo <= hi or jobs < 1:
        raise SystemExit("bad range")
    assert sys.float_info.mant_dig == 53 and 1.0 + U == 1.0
    exact_small_cases()
    exact_diagonal_identities()
    negative_controls()
    qs = list(range(hi, lo - 1, -1))
    if jobs == 1:
        res = [stage(q) for q in qs]
    else:
        import multiprocessing as mp
        with mp.get_context("spawn").Pool(jobs) as pool:
            res = list(pool.imap_unordered(stage, qs, chunksize=1))
    res.sort()
    if [r[0] for r in res] != list(range(lo, hi + 1)):
        raise SystemExit("missing stages")
    fail = [r for r in res if not r[1]]
    for q, ok, d in res:
        if not ok:
            print("q = %d REJECTED: %s" % (q, d))
        elif q <= 5 or q % 20 == 0 or q == hi:
            print("q = %3d  r in [%.9f, %.9f]  norm criterion for mu >= %.1e,"
                  " small-shift bound to %.1e" % (q, d[0], d[1], d[2], d[3]))
    if fail:
        print("FAILED at %d stages" % len(fail))
        raise SystemExit(1)
    print("tightest overlap ratio: %.3e" % max(r[2][2] / r[2][3] for r in res))
    print("VERIFIED: IE-27 holds for every q in %d..%d and every real mu > 0;" % (lo, hi))
    print("          ||U_q - I||_2 < 1 at every one of these stages.")


if __name__ == "__main__":
    main()
