#!/usr/bin/env python3
"""Deterministic verifier for PROOF.md (OpenProblemsInNLA TR-16, Draisma-Horobet Conjecture 1.3).

Python 3.9+ standard library only.  Usage:  python3 -IB verify.py

Part A  exact rational algebra for Theorem A (all formats, sign of the 1/m term)
Part B  exact rational algebra for the 2 x 2 x m difference formula and its reductions
Part C  outward-rounded interval certificate: D(M) > D(M+1) for every integer M >= 2
Part D  floating-point cross-checks (diagnostics only, no proof relies on them)
"""
import sys
if not __debug__:
    sys.stderr.write("verify.py: assertions are disabled (-O/-OO); refusing to run\n")
    sys.exit(2)

import functools
import math
import os
import random
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from itertools import permutations, product
from math import inf, nextafter

def report(msg):
    print("[PASS] %s" % msg, flush=True)


# ----------------------------------------------------------------------------
# Sparse (Laurent) polynomials over Q: {exponent tuple: Fraction}
# ----------------------------------------------------------------------------
class P:
    __slots__ = ("c",)

    def __init__(self, c=None):
        self.c = {k: v for k, v in (c or {}).items() if v}

    @staticmethod
    def lift(o, n):
        return o if isinstance(o, P) else P({(0,) * n: Fr(o)})

    def _n(self):
        for k in self.c:
            return len(k)
        return None

    def __add__(self, o):
        if not isinstance(o, P):
            if not o:
                return self
            assert self.c, "cannot infer the number of variables"
            o = P.lift(o, self._n())
        r = dict(self.c)
        for k, v in o.c.items():
            r[k] = r.get(k, 0) + v
        return P(r)

    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.c.items()})

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, P):
            return P({k: v * o for k, v in self.c.items()})
        r = {}
        for a, x in self.c.items():
            for b, y in o.c.items():
                k = tuple(map(int.__add__, a, b))
                r[k] = r.get(k, 0) + x * y
        return P(r)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        if n == 0:
            return P.lift(1, self._n())
        r = self
        for _ in range(n - 1):
            r = r * self
        return r

    def d(self, i):
        r = {}
        for k, v in self.c.items():
            if k[i]:
                kk = k[:i] + (k[i] - 1,) + k[i + 1:]
                r[kk] = r.get(kk, 0) + v * k[i]
        return P(r)

    def __eq__(self, o):
        return not (self - o).c if isinstance(o, P) else not (self + (-o)).c


def gens(n):
    return [P({tuple(int(i == j) for j in range(n)): Fr(1)}) for i in range(n)]


# ----------------------------------------------------------------------------
# Part A: exact algebra behind Theorem A
# ----------------------------------------------------------------------------
def det_poly(n):
    """det of a symmetric n x n matrix as {sorted tuple of (i,j), i<=j : coeff}"""
    out = {}
    for s in permutations(range(n)):
        sg = 1
        for i in range(n):
            for j in range(i):
                if s[j] > s[i]:
                    sg = -sg
        m = tuple(sorted((min(i, s[i]), max(i, s[i])) for i in range(n)))
        out[m] = out.get(m, 0) + sg
    return {k: Fr(v) for k, v in out.items() if v}


def mpmul(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items():
            k = tuple(sorted(a + b))
            r[k] = r.get(k, 0) + x * y
    return {k: v for k, v in r.items() if v}


def mpadd(*ps):
    r = {}
    for c, p in ps:
        for k, v in p.items():
            r[k] = r.get(k, 0) + c * v
    return {k: v for k, v in r.items() if v}


def msd(p, i, j):
    """symmetrised matrix derivative (d)_{ij}: d tr(S X)/dX_{ij} = S_{ij}"""
    v = (min(i, j), max(i, j))
    r = {}
    for m, c in p.items():
        n = m.count(v)
        if n:
            l = list(m)
            l.remove(v)
            k = tuple(l)
            r[k] = r.get(k, 0) + c * n * (Fr(1) if i == j else Fr(1, 2))
    return r


A2_DATA = []


def part_a():
    # A1. Cub(det^2)=0, Cub = (4/3) tr d^3 + (tr d)(tr d^2) + (1/6)(tr d)^3, and K d(det^2) = 2 det^2 I.
    for n in (1, 2, 3, 4):
        R = range(n)
        D = mpmul(det_poly(n), det_poly(n))
        d1 = {(i, j): msd(D, i, j) for i in R for j in R}
        d2 = {(i, j): mpadd(*[(1, msd(d1[k, j], i, k)) for k in R]) for i in R for j in R}   # (d^2)_{ij}
        tr3 = mpadd(*[(1, msd(d2[k, i], i, k)) for i in R for k in R])
        trd2 = mpadd(*[(1, d2[i, i]) for i in R])

        def s(p):
            return mpadd(*[(1, msd(p, i, i)) for i in R])
        cub = mpadd((Fr(4, 3), tr3), (1, s(trd2)), (Fr(1, 6), s(s(s(D)))))
        assert not cub, "Cub(det^2) != 0"
        A2_DATA.append((n, tr3, s(trd2), s(s(s(D)))))
        for i in R:
            for j in R:
                e = mpadd(*[(1, mpmul({((min(i, k), max(i, k)),): Fr(1)}, d1[k, j])) for k in R])
                assert not mpadd((1, e), (-2 if i == j else 0, D))
    report("A1 Cub(det^2)=0 and X d(det^2)=2 det^2 I, sizes 1..4 (general size: PROOF.md)")

    # A2. Third-derivative traces of D=det^2 in terms of G=X^{-1}, g_k = tr G^k (general size in PROOF.md):
    #     tr d^3 D / D = g1^3/2 - 9/2 g1 g2 + 4 g3,  tr d tr d^2 D / D = -2 g1^3 + 8 g1 g2 - 6 g3,
    #     (tr d)^3 D / D = 8 g1^3 - 12 g1 g2 + 4 g3.   Exact evaluation at random rational matrices.
    rnd = random.Random(20261227)
    for n, p3, p12, p111 in A2_DATA:
        R = range(n)
        X = [[Fr(0)] * n for _ in R]
        for i in R:
            for j in range(i, n):
                X[i][j] = X[j][i] = Fr(rnd.randint(-4, 4))
            X[i][i] += 9
        G, det = invert(X)

        def ev(p):
            t = Fr(0)
            for m, c in p.items():
                for (i, j) in m:
                    c = c * X[i][j]
                t += c
            return t / det ** 2
        G2 = [[sum(G[i][k] * G[k][j] for k in R) for j in R] for i in R]
        g1 = sum(G[i][i] for i in R)
        g2 = sum(G2[i][i] for i in R)
        g3 = sum(G2[i][j] * G[j][i] for i in R for j in R)
        assert ev(p3) == g1 ** 3 / 2 - Fr(9, 2) * g1 * g2 + 4 * g3
        assert ev(p12) == -2 * g1 ** 3 + 8 * g1 * g2 - 6 * g3
        assert ev(p111) == 8 * g1 ** 3 - 12 * g1 * g2 + 4 * g3
    for w in ((Fr(1, 2), -2, 8), (Fr(-9, 2), 8, -12), (4, -6, 4)):
        assert Fr(4, 3) * w[0] + w[1] + Fr(1, 6) * w[2] == 0
    report("A2 trace formulas for the third derivatives of det^2, and their cancellation in Cub")

    # A3. From the Wick-ordered fold weight to the explicit weight Delta (PROOF.md, Step 4).
    #     h=X/2, lam=phi+h, Hxx=phi-h, tau=tr H', T3=tr H'^3, q=|t|^2, r=t'H't, a=|A'|^2, DA, d.
    h, phi, tau, T3, q, r, a, DA, d = gens(9)
    lam, Hxx = phi + h, phi - h
    A2half = 2 * h * h + q + a * Fr(1, 2)                            # sum of squares over cross pairs
    trH = Hxx + tau
    trH3 = Hxx ** 3 + 3 * Hxx * q + 3 * r + T3
    six = (3 * (lam + Hxx) + (lam ** 3 - 6 * lam) + 3 * lam * (A2half - DA - 2 - d)
           - 3 * trH + trH3 - 3 * (d + 1) * trH)
    delta = (h * (h * h + a * Fr(1, 4) - DA * Fr(1, 2) - 1)
             + phi * (2 * h * h + q + a * Fr(1, 4) - DA * Fr(1, 2) - 1 - d) - tau + r * Fr(1, 2)
             + (phi ** 3 - 3 * phi) * Fr(1, 3) + (T3 - 3 * d * tau) * Fr(1, 6))
    assert six == 6 * delta
    report("A3 explicit weight Delta from the Wick-ordered weight")

    # A4. Integration by parts bookkeeping (PROOF.md, Steps 5 and 6).  Formal symbols
    #     h, q=|t|^2, e=d-1 and the operators s=tr d', p2=tr d'^2, p3=tr d'^3, plus v = t'(d'D)t, D.
    h, q, e, s, p2, p3, v, D = gens(8)
    PP = 2 * p2 + s * s
    E_D = 2 * e - PP                                                # tr((A'-h)d')D
    t1 = 2 * h * h * (h * h - 1 + Fr(1, 2) * (2 - h * h - q + E_D - 2 * h * h - q)) * D
    t2 = -2 * h * (2 * h * h + q - 2 - e + Fr(1, 2) * (1 - h * h - q + (E_D - 1) - 2 * h * h - q)) * s * D
    t3 = -4 * h * s * D
    t4 = 2 * h * v
    t5 = 2 * h * (Fr(4, 3) * p3 - Fr(1, 3) * s ** 3) * D
    cub = (Fr(4, 3) * p3 + s * p2 + Fr(1, 6) * s ** 3) * D
    bracket = (2 * h * h * q - 2 * e * h * h + h * h * PP + h ** 3 * s) * D - 2 * h * v
    assert t1 + t2 + t3 + t4 + t5 == -(h ** 4) * D - bracket + 2 * h * cub
    # rotation identity: w1 = t'(d'^2 D)t, w2 = t'(s d'D)t
    h, q, e, s, p2, v, D, w1, w2 = gens(9)
    PP = 2 * p2 + s * s
    div = (-2 * h * v                                               # derivative of h^2
           + h * h * (2 * q * D - 2 * w1 - w2)                      # derivative of the weight
           - h * h * (2 * e - PP) * D + h ** 3 * s * D              # divergence of t
           + h * h * (2 * w1 + w2))                                 # derivative of (d'D)(T'+A'-h)
    assert div == (2 * h * h * q - 2 * e * h * h + h * h * PP + h ** 3 * s) * D - 2 * h * v
    report("A4 E[X Delta D] = -E[X^4 D]/16 from integration by parts + rotation identity + Cub=0")


def invert(X):
    n = len(X)
    A = [list(X[i]) + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    det = Fr(1)
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c])
        if p != c:
            A[c], A[p] = A[p], A[c]
            det = -det
        det *= A[c][c]
        iv = 1 / A[c][c]
        A[c] = [x * iv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                m = A[r][c]
                A[r] = [x - m * y for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A], det


A1 = {  # (i, j, k): 64*coefficient of eps^i T^j s^k
    (6,5,2): 1, (5,5,2): -2, (5,4,2): 1, (5,4,1): 8, (4,5,2): -1, (4,4,2): -2, (4,4,1): -14,
    (4,3,1): 13, (4,3,0): 10, (3,5,2): 2, (3,4,2): -1, (3,4,1): -14, (3,3,3): 6, (3,3,2): -18,
    (3,3,1): -6, (3,3,0): -28, (3,2,2): 12, (3,2,1): -14, (3,2,0): 28, (2,4,2): 2, (2,4,1): 20,
    (2,3,3): -3, (2,3,2): 9, (2,3,1): -28, (2,3,0): -16, (2,2,2): 12, (2,2,1): -42, (2,2,0): -24,
    (2,1,1): 27, (2,1,0): -6, (1,3,3): -18, (1,3,2): 54, (1,3,1): -24, (1,3,0): 64, (1,2,2): -45,
    (1,2,1): 74, (1,2,0): -64, (1,1,1): -6, (1,1,0): -12, (0,2,2): -54, (0,2,1): 132, (0,1,1): -96,
    (0,1,0): 48,
}
B1 = {  # (i, j, k): 64*coefficient of eps^i T^j s^k
    (6,4,1): 4, (5,4,1): -8, (5,3,1): 4, (5,3,0): 24, (4,4,1): -4, (4,3,1): -8, (4,3,0): -40,
    (4,2,0): 44, (3,4,1): 8, (3,3,1): -4, (3,3,0): -48, (3,2,2): -24, (3,2,1): 72, (3,2,0): -152,
    (3,1,1): -48, (3,1,0): 104, (2,3,1): 8, (2,3,0): 64, (2,2,2): 12, (2,2,1): -36, (2,2,0): -32,
    (2,1,0): -72, (2,0,0): -12, (1,2,2): 72, (1,2,1): -216, (1,2,0): 320, (1,1,1): 156, (1,1,0): -272,
    (1,0,0): -24, (0,1,1): 72, (0,0,0): 96,
}


# ----------------------------------------------------------------------------
# Part B: exact algebra for the 2 x 2 x m difference formula
# ----------------------------------------------------------------------------
def part_b():
    # B1. operator polynomial p(d) = p2+p3+p4+p5 with u = m^2-k^2-n^2, v = n^2.
    M, m, k, n = gens(4)
    v = n * n
    u = m * m - k * k - v
    a1 = 1 - 2 * m + u
    a2 = 1 + 2 * m - v

    def euler(f):
        return m * f.d(1) + k * f.d(2) + n * f.d(3)
    assert euler(a1) == 2 * (u - m) and euler(a2) == 2 * (m - v)
    p = ((M + 1) * a1 * a2 - (M - 1) + m * a1 * a2
         + (1 + m) * (euler(a1 * a2) - 2 * a1 * a2 - (M + 2) * (u - m) * a2 - (M + 1) * (m - v) * a1))
    q2 = 3 * m * m - u
    q3 = (4 * M + 2) * m ** 3 - (2 * M + 2) * m * u
    q4 = M * u * v - (3 * M + 1) * m * m * u - 3 * M * m * m * v
    q5 = 2 * M * m * u * v
    assert p == q2 + q3 + q4 + q5
    report("B1 operator identity p = p2 + p3 + p4 + p5")

    # B2. p(d)|q| on R^3 minus 0, q = mu^2-x^2-y^2.  Normal form: sum_j c_j(mu,y) delta^(j)(q) + sgn part,
    #     with x^2 eliminated through x^2 = mu^2-y^2-q and q delta^(j) = -j delta^(j-1).
    M, mu, x, y = gens(4)
    q = mu * mu - x * x - y * y
    grad = {1: 2 * mu, 2: -2 * x, 3: -2 * y}

    def dist_d(T, i):                 # T: {-1: coefficient of sgn(q), j>=0: coefficient of delta^(j)(q)}
        R = {}
        for j, c in T.items():
            R[j] = R.get(j, P()) + c.d(i)
            R[j + 1] = R.get(j + 1, P()) + (2 if j == -1 else 1) * c * grad[i]
        return R

    def lin(*ts):
        R = {}
        for c, T in ts:
            for j, f in T.items():
                R[j] = R.get(j, P()) + c * f
        return R

    def normal(T):
        T = {j: f for j, f in T.items() if f.c}
        out = {}
        while T:
            j = max(T)
            f = T.pop(j)
            keep = {}
            low = P()
            for e, c in f.c.items():
                if e[2] >= 2:         # x^e = x^(e-2) (mu^2 - y^2 - q)
                    b = P({(e[0], e[1], e[2] - 2, e[3]): c})
                    g = b * (mu * mu - y * y)
                    for kk, cc in g.c.items():
                        keep[kk] = keep.get(kk, 0) + cc
                    low = low - b
                else:
                    keep[e] = keep.get(e, 0) + c
            f = P(keep)
            if low.c:
                assert j >= 0
                if j >= 1:
                    T[j - 1] = T.get(j - 1, P()) + (-j) * low
            if any(e[2] >= 2 for e in f.c):
                T[j] = f
            elif f.c:
                out[j] = f
            T = {jj: ff for jj, ff in T.items() if ff.c}
        return out
    A = {-1: q}
    dm = lambda T: dist_d(T, 1)
    dv = lambda T: dist_d(dist_d(T, 3), 3)
    du = lambda T: lin((1, dm(dm(T))), (-1, dist_d(dist_d(T, 2), 2)), (-1, dv(T)))
    box = du(A)
    # keep the sgn part exact: box|q| = 6 sgn(q)
    sg = {j: f for j, f in box.items() if f.c}
    assert sg[-1] == P.lift(6, 4)
    assert normal({j: f for j, f in sg.items() if j >= 0}) == {}
    U = {-1: P.lift(6, 4)}
    mm = dm(dm(A))
    lhs = lin((3, mm), (-1, U),
              (4 * M + 2, dm(mm)), (-(2 * M + 2), dm(U)),
              (M, dv(U)), (-(3 * M + 1), dm(dm(U))), (-3 * M, dv(mm)),
              (2 * M, dm(dv(U))))
    del0 = lambda f: {0: f}
    rhs = lin((8, del0(3 * mu * mu - (2 * M + 4) * mu)),
              (8, dm(del0((4 * M + 2) * mu * mu - (9 * M + 3) * mu))),
              (-24 * M, dv(del0(mu * mu - 2 * mu))))
    diff = lin((1, lhs), (-1, rhs))
    assert not diff.get(-1, P()).c
    assert normal({j: f for j, f in diff.items() if j >= 0}) == {}
    report("B2 distribution identity for p(d)|det|")

    # B3. Stein weights collected: common factor (M-1).  Z=zeta^2, I=1/F.
    M, mu, Z, I = gens(4)
    e1 = Fr(1, 2) * (Z - 1 + (M - 2) * I)
    e2 = Z - I
    tot = (3 * mu * mu - (2 * M + 4) * mu + e1 * ((4 * M + 2) * mu * mu - (9 * M + 3) * mu)
           - 3 * M * e2 * (mu * mu - 2 * mu))
    assert tot == (M - 1) * (mu * mu * (2 * (M + 1) * I - 2 - Z)
                             + Fr(1, 2) * mu * (5 + 3 * Z - 3 * (3 * M + 2) * I))
    report("B3 Stein collection: compact formula for D(M)")

    # B4. Kernel coordinates.  xi=(cos,sin), S=sin 2theta, C=cos 2theta, K=2 mu eta eta', zeta=h/F,
    #     W = K + F - h sigma_x: exact check at rational points of the circle.
    rnd = random.Random(7)
    for _ in range(40):
        a, b = rnd.randint(1, 9), rnd.randint(1, 9)
        co, si = Fr(a * a - b * b, a * a + b * b), Fr(2 * a * b, a * a + b * b)
        S, C = 2 * si * co, co * co - si * si
        F, mu, ze = Fr(rnd.randint(1, 9), rnd.randint(1, 5)), Fr(rnd.randint(-9, 9), 7), Fr(rnd.randint(-9, 9), 8)
        h = ze * F
        Y = 1 - ze * S
        if Y == 0:
            continue
        eta = (-si, co)
        W = [[2 * mu * eta[i] * eta[j] + (F if i == j else 0) - (h if i != j else 0) for j in (0, 1)] for i in (0, 1)]
        detW = W[0][0] * W[1][1] - W[0][1] ** 2
        c = ze * ze * C * C / Y + Y - 2
        w = 2 * mu - F * c
        assert detW == F * Y * w and W[0][0] + W[1][1] == w + F * (c + 2)
        # quadratic average over w ~ chi^2_{M+1}: E w = M+1, E w^2 = (M+1)(M+3); F ~ Gamma(M+1/2, E)
    M, E, c, Z, iE = gens(5)
    hh = M + Fr(1, 2)
    # expectation of ( (w+Fc)^2 al + 2 (w+Fc) be )/4 with al=2(M+1)/F-2-Z, 2be=5+3Z-3(3M+2)/F; multiply by (M-1/2)
    mh = M - Fr(1, 2)
    EF = {-1: E, 0: mh, 1: mh * hh * iE, 2: mh * hh * (hh + 1) * iE * iE}           # (M-1/2) E F^k
    al = {-1: 2 * (M + 1), 0: -2 - Z}
    be = {-1: -3 * (3 * M + 2), 0: 5 + 3 * Z}
    quad = P()
    for (pw_, cf) in ((0, (M + 1) * (M + 3)), (1, 2 * (M + 1) * c), (2, c * c)):
        for j, x_ in al.items():
            quad = quad + cf * x_ * EF[pw_ + j]
    for (pw_, cf) in ((0, M + 1), (1, c)):
        for j, x_ in be.items():
            quad = quad + cf * x_ * EF[pw_ + j]
    Q4 = ((M + 1) * (M + 3) * (2 * (M + 1) * E - mh * (2 + Z))
          + 2 * (M + 1) * c * mh * (2 * (M + 1) - (2 + Z) * hh * iE)
          + c * c * mh * (2 * (M + 1) * hh * iE - (2 + Z) * hh * (hh + 1) * iE * iE)
          + (M + 1) * ((5 + 3 * Z) * mh - 3 * (3 * M + 2) * E)
          + c * mh * ((5 + 3 * Z) * hh * iE - 3 * (3 * M + 2)))
    assert quad == Q4
    report("B4 kernel coordinates and the averaged polynomial Q")

    # B5. (M-1/2) Q E^2 = M ( A1 + sigma sh ch B1/eps ), M=1/eps, t^2=eps T, s=S^2,
    #     Y=1+2z+2g, g=sigma sh ch, g^2=z(1+z), z=eps s T/4.  Pairs (a,b) = a + b g.
    e, T, s = gens(3)
    ie = P({(-1, 0, 0): Fr(1)})
    z = Fr(1, 4) * e * s * T
    one = P.lift(1, 3)
    zero = P()

    def X(a, b=zero):
        return (P.lift(a, 3), P.lift(b, 3))

    def pa(*ts):
        r = (zero, zero)
        for t in ts:
            r = (r[0] + t[0], r[1] + t[1])
        return r

    def pm(*ts):
        r = X(1)
        for t in ts:
            r = (r[0] * t[0] + r[1] * t[1] * (z + z * z), r[0] * t[1] + r[1] * t[0])
        return r
    t2 = X(e * T)
    Yy = X(1 + 2 * z, 2)
    Zz = pm(Yy, t2)
    cc = pa(X((1 - s) * e * T - 2), Yy)
    EE = pm(X(Fr(1, 2)), pa(cc, X(3), Zz))
    N = ie
    h_ = X(N + Fr(1, 2))
    h1 = X(N + Fr(3, 2))
    N1 = X(N + 1)
    N3 = X(N + 3)
    N2 = X(3 * N + 2)
    mh = X(N - Fr(1, 2))
    two = X(2)
    m1 = X(-1)
    z2 = pa(two, Zz)
    z5 = pa(X(5), pm(X(3), Zz))
    # 4 (M-1/2) Q E^2
    tot = pa(
        pm(N1, N3, pa(pm(two, N1, EE, EE, EE), pm(m1, mh, z2, EE, EE))),
        pm(two, N1, cc, mh, pa(pm(two, N1, EE, EE), pm(m1, z2, h_, EE))),
        pm(cc, cc, mh, pa(pm(two, N1, h_, EE), pm(m1, z2, h_, h1))),
        pm(N1, pa(pm(mh, z5, EE, EE), pm(X(-3), N2, EE, EE, EE))),
        pm(cc, mh, pa(pm(z5, h_, EE), pm(X(-3), N2, EE, EE))))
    pA = P({k: Fr(v, 64) for k, v in A1.items()})
    pB = P({k: Fr(v, 64) for k, v in B1.items()})
    assert Fr(1, 4) * tot[0] == ie * pA
    assert Fr(1, 4) * tot[1] == ie * ie * pB
    report("B5 rescaled polynomials A1, B1")

    # B6. |Q|/E <= (3/2)(3M^2+12M+5).  With v=1/E, zh=Z/E, c/E=2-3v-zh (from 2E=c+3+Z) the quotient is a cubic
    #     on the triangle v>=0, zh>=0, v+zh<=2; compare its Bernstein coefficients.  Multiply by 2(2M-1), M=N+2.
    N, a, b, c = gens(4)
    M = N + 2
    o = a + b + c
    v, zh, ka = 2 * b, 2 * c, 2 * a - 4 * b
    m2 = 2 * M - 1
    hh, h1 = M + Fr(1, 2), M + Fr(3, 2)
    q4 = ((M + 1) * (M + 3) * (4 * (M + 1) * o - m2 * (2 * v + zh)) * o * o
          + m2 * ka * 2 * (M + 1) * (2 * (M + 1) * o - hh * (2 * v + zh)) * o
          + m2 * ka * ka * (2 * (M + 1) * hh * o - hh * h1 * (2 * v + zh))
          + (M + 1) * (m2 * (5 * v + 3 * zh) - 6 * (3 * M + 2) * o) * o * o
          + m2 * ka * (hh * (5 * v + 3 * zh) - 3 * (3 * M + 2) * o) * o)
    bd = 4 * m2 * Fr(3, 2) * (3 * M * M + 12 * M + 5)
    for i, j in product(range(4), repeat=2):
        if i + j > 3:
            continue
        l = 3 - i - j
        mult = Fr(6, math.factorial(i) * math.factorial(j) * math.factorial(l))
        co = P({(k[0], 0, 0, 0): w / mult for k, w in q4.c.items() if k[1:] == (i, j, l)})
        for sgn in (1, -1):
            assert all(w >= 0 for w in (bd + sgn * co).c.values())
    report("B6 Bernstein bound for |Q|/E")

    # B7. rho_M = (M+2)/(M+1/2) sqrt((M+1)/M) > 1 + 2/(M+1), squared and cleared.
    M, = gens(1)
    dd = (M + 2) ** 2 * (M + 1) ** 3 - (M + 3) ** 2 * (M + Fr(1, 2)) ** 2 * M
    assert dd.c and all(w > 0 for w in dd.c.values())
    report("B7 elementary inequality for the prefactor ratio")


# ----------------------------------------------------------------------------
# Part C: outward-rounded interval arithmetic (IEEE double, every operation widened by nextafter)
# ----------------------------------------------------------------------------
def dn(x):
    return nextafter(x, -inf)


def up(x):
    return nextafter(x, inf)


ONE = (1.0, 1.0)
Z0 = (0.0, 0.0)
PI = (3.141592653589793, 3.1415926535897936)


def add(a, b):
    return (nextafter(a[0] + b[0], -inf), nextafter(a[1] + b[1], inf))


def sub(a, b):
    return (nextafter(a[0] - b[1], -inf), nextafter(a[1] - b[0], inf))


def neg(a):
    return (-a[1], -a[0])


def mul(a, b):
    a0, a1 = a
    b0, b1 = b
    if a0 >= 0 and b0 >= 0:
        return (nextafter(a0 * b0, -inf), nextafter(a1 * b1, inf))
    p = a0 * b0
    q = a0 * b1
    r = a1 * b0
    s = a1 * b1
    return (nextafter(min(p, q, r, s), -inf), nextafter(max(p, q, r, s), inf))


def scal(c, a):
    if c >= 0:
        return (nextafter(c * a[0], -inf), nextafter(c * a[1], inf))
    return (nextafter(c * a[1], -inf), nextafter(c * a[0], inf))


def inv(a):
    if not a[0] > 0:
        raise ZeroDivisionError
    return (nextafter(1 / a[1], -inf), nextafter(1 / a[0], inf))


def div(a, b):
    return mul(a, inv(b))


def sqr(a):
    l, h = a
    if l >= 0:
        return (max(0.0, nextafter(l * l, -inf)), nextafter(h * h, inf))
    if h <= 0:
        return (max(0.0, nextafter(h * h, -inf)), nextafter(l * l, inf))
    return (0.0, nextafter(max(l * l, h * h), inf))


def sqrt(a):          # of a quantity known to be nonnegative
    return (max(0.0, nextafter(math.sqrt(max(a[0], 0.0)), -inf)), nextafter(math.sqrt(a[1]), inf))


def rat(p, q=1):
    x = p / q         # correctly rounded quotient of integers
    return (nextafter(x, -inf), nextafter(x, inf))


def _expp(x):
    """enclosure of e^x: degree-7 Taylor polynomial at x/1024 and ten squarings"""
    if x < -700:
        return (0.0, 1e-300)
    assert x < 700
    r = (x / 1024.0,) * 2
    s = ONE
    for k in range(7, 0, -1):
        s = add(ONE, mul(s, div(r, (float(k),) * 2)))
    e = abs(x / 1024.0) ** 8 / 40320 * 2.1        # Lagrange remainder, |x/1024|<0.69
    s = (dn(s[0] - e), up(s[1] + e))
    for _ in range(10):
        s = sqr(s)
    return s


def iexp(a):
    return (_expp(a[0])[0], _expp(a[1])[1])


def _logp(x):
    """enclosure of ln x: float value y corrected through x e^{-y} = 1+d, d-d^2 <= ln(1+d) <= d"""
    y = math.log(x)
    q = div((x, x), _expp(y))
    d0 = dn(q[0] - 1)
    d1 = up(q[1] - 1)
    assert abs(d0) < 1e-6 and abs(d1) < 1e-6
    return (dn(y + dn(d0 - up(d0 * d0))), up(y + d1))


def ilog(a):
    return (_logp(a[0])[0], _logp(a[1])[1])


def _sinp(x):          # 0 <= x <= 2: remainder 2^27/27! < 1e-18 (float reciprocal factors are enclosed)
    assert 0 <= x <= 2
    X = (x, x)
    x2 = sqr(X)
    s = ONE
    for k in range(12, 0, -1):
        s = sub(ONE, mul(s, div(x2, (float(2 * k * (2 * k + 1)),) * 2)))
    r = mul(X, s)
    return (dn(r[0] - 1e-18), up(r[1] + 1e-18))


def _cosp(x):          # 0 <= x <= 1.7: remainder 1.7^26/26! < 1e-18
    assert 0 <= x <= 1.7
    X = (x, x)
    x2 = sqr(X)
    s = ONE
    for k in range(12, 0, -1):
        s = sub(ONE, mul(s, div(x2, (float(2 * k * (2 * k - 1)),) * 2)))
    return (dn(s[0] - 1e-18), up(s[1] + 1e-18))


# --- Gauss-Legendre rule with N nodes, nodes and weights enclosed through 50-digit decimals ------------------
def gauss_legendre(n):
    getcontext().prec = 50
    xs, ws = [], []

    def leg(x):
        p0, p1 = Decimal(1), x
        for k in range(2, n + 1):
            p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        return p0, p1
    for i in range(1, n + 1):
        x = Decimal(math.cos(math.pi * (i - .25) / (n + .5)))
        for _ in range(8):
            p0, p1 = leg(x)
            x -= p1 * (x * x - 1) / (n * (x * p1 - p0))
        dl = Decimal(10) ** -40
        assert leg(x - dl)[1] * leg(x + dl)[1] < 0          # brackets a root; n disjoint brackets
        p0, p1 = leg(x)
        dp = n * (x * p1 - p0) / (x * x - 1)
        w = 2 / ((1 - x * x) * dp * dp)
        xs.append((dn(float(x)), up(float(x))))
        ws.append((dn(float(w)), up(float(w))))
    assert all(xs[i][0] > xs[i + 1][1] for i in range(n - 1))
    return xs, ws


GN = 10
XS, WS = gauss_legendre(GN)


# --- complex rectangles --------------------------------------------------------------------------------------
def cadd(a, b):
    return (add(a[0], b[0]), add(a[1], b[1]))


def csub(a, b):
    return (sub(a[0], b[0]), sub(a[1], b[1]))


def cmul(a, b):
    return (sub(mul(a[0], b[0]), mul(a[1], b[1])), add(mul(a[0], b[1]), mul(a[1], b[0])))


def csqr(a):
    return (sub(sqr(a[0]), sqr(a[1])), scal(2.0, mul(a[0], a[1])))


def cabs2(a):
    return add(sqr(a[0]), sqr(a[1]))


def cinv(a):
    i = inv(cabs2(a))
    return (mul(a[0], i), neg(mul(a[1], i)))


def csc(c, a):
    return (mul(c, a[0]), mul(c, a[1]))


def csqrt(a):          # principal branch, certified Re a > 0
    if not a[0][0] > 0:
        raise ZeroDivisionError
    r = sqrt(cabs2(a))
    u = sqrt(scal(.5, add(r, a[0])))
    return (u, div(scal(.5, a[1]), u))


class Con:
    def __init__(s, M):
        s.M = M
        s.M1 = rat(M + 1)
        s.M13 = rat((M + 1) * (M + 3))
        s.h = rat(2 * M + 1, 2)
        s.h1 = rat((2 * M + 1) * (2 * M + 3), 4)
        s.k1 = rat(4 * (M + 1), 2 * M - 1)
        s.k2 = rat(3 * (3 * M + 2))
        s.k3 = rat(6 * (3 * M + 2), 2 * M - 1)
        s.p = rat(2 * M - 1, 2)
        s.M2 = rat(2 * (M + 1))
        s.Mh = rat((M + 1) * (2 * M + 1))


def val(K, S, C, t):
    """enclosure of f(M,a,t)+f(M,a,-t), S=sin a, C=cos a (t >= 0)"""
    t2 = sqr(t)
    C2 = sqr(C)
    sh = scal(.5, mul(S, t))
    ch = sqrt(add(ONE, sqr(sh)))
    y = add(sh, ch)
    iy = inv(y)
    Y = sqr(y)
    iY = sqr(iy)
    C2t = mul(C2, t2)
    a1 = add(ONE, t2)
    a2 = add(ONE, C2t)
    tot = Z0
    for sg in (1, -1):
        if sg == 1:
            B = scal(.5, add(mul(a1, y), mul(a2, iy)))
            yy = y
            c = sub(t2, iY)
            Z = mul(Y, t2)
        else:
            B = scal(.5, add(mul(a2, y), mul(a1, iy)))
            yy = iy
            c = add(sub(C2t, (2.0, 2.0)), iY)
            Z = mul(iY, t2)
        iE = inv(mul(yy, B))
        cE = mul(c, iE)
        z2 = mul(add(Z, (2.0, 2.0)), iE)
        z5 = mul(add(scal(3.0, Z), (5.0, 5.0)), iE)
        q = mul(K.M13, sub(K.k1, z2))
        q = add(q, mul(cE, mul(K.M2, sub(K.M2, mul(K.h, z2)))))
        q = add(q, mul(sqr(cE), sub(K.Mh, mul(K.h1, z2))))
        q = add(q, mul(K.M1, sub(z5, K.k3)))
        q = add(q, mul(cE, sub(mul(K.h, z5), K.k2)))
        w = iexp(sub(scal(1.5, ilog(yy)), mul(K.p, ilog(B))))
        tot = add(tot, mul(w, q))
    return scal(.25, div(tot, ch))


TWO = (2.0, 2.0)


def csup(K, S, C, t):
    """upper bound of |f(t)|+|f(-t)| over complex rectangles; raises ZeroDivisionError unless analytic there"""
    on = (ONE, Z0)
    t2 = csqr(t)
    C2 = csqr(C)
    sh = cmul(S, t)
    sh = (scal(.5, sh[0]), scal(.5, sh[1]))
    ch = csqrt(cadd(on, csqr(sh)))
    y = cadd(sh, ch)
    iy = cinv(y)
    Y = csqr(y)
    iY = csqr(iy)
    C2t = cmul(C2, t2)
    a1 = cadd(on, t2)
    a2 = cadd(on, C2t)
    ay2 = cabs2(y)
    if not ay2[0] > 0:
        raise ZeroDivisionError
    ly = scal(.75, ilog(ay2))
    tot = 0.0
    for sg in (1, -1):
        if sg == 1:
            B = cadd(cmul(a1, y), cmul(a2, iy))
            iyy = iy
            c = csub(t2, iY)
            Z = cmul(Y, t2)
            l = ly
        else:
            B = cadd(cmul(a2, y), cmul(a1, iy))
            iyy = y
            c = cadd(csub(C2t, (TWO, Z0)), iY)
            Z = cmul(iY, t2)
            l = neg(ly)
        B = (scal(.5, B[0]), scal(.5, B[1]))
        iE = cmul(iyy, cinv(B))
        cE = cmul(c, iE)
        z2 = cmul(cadd(Z, (TWO, Z0)), iE)
        z5 = cmul(cadd((scal(3.0, Z[0]), scal(3.0, Z[1])), ((5.0, 5.0), Z0)), iE)
        q = csc(K.M13, csub((K.k1, Z0), z2))
        q = cadd(q, cmul(cE, csc(K.M2, csub((K.M2, Z0), csc(K.h, z2)))))
        q = cadd(q, cmul(csqr(cE), csub((K.Mh, Z0), csc(K.h1, z2))))
        q = cadd(q, csc(K.M1, csub(z5, (K.k3, Z0))))
        q = cadd(q, cmul(cE, csub(csc(K.h, z5), (K.k2, Z0))))
        lw = sub(l, scal(.5, mul(K.p, ilog(cabs2(B)))))
        if lw[1] > 600:
            raise ZeroDivisionError
        tot = up(tot + up(iexp(lw)[1] * sqrt(cabs2(q))[1]))
    return up(.25 * up(tot / sqrt(cabs2(ch))[0]))


HP = up(PI[1] / 2)     # slightly above pi/2


@functools.lru_cache(None)
def trig(a0, a1):      # 0 <= a0 <= a1 <= HP
    return (_sinp(a0)[0], min(1.0, _sinp(a1)[1])), (_cosp(a1)[0], _cosp(a0)[1])


def trigc(am, hw, beta):
    """sin, cos on the rectangle [am-hw,am+hw] + i[-beta,beta], 0 <= am <= pi/2"""
    lo, hi = dn(am - hw), up(am + hw)
    assert lo >= -1.5, "trigc left endpoint below -1.5"
    slo = _sinp(lo) if lo >= 0 else neg(_sinp(-lo))
    if hi >= 1.5707:
        S = (min(slo[0], _sinp(hi)[0]) if hi < 2 else -1.0, 1.0)
    else:
        S = (slo[0], min(1.0, _sinp(hi)[1]))
    Cx = (_cosp(hi)[0] if hi <= 1.7 else -1.0, 1.0 if lo <= 0 else min(1.0, _cosp(lo)[1]))
    eb = _expp(beta)
    emb = inv(eb)
    cb = (1.0, scal(.5, add(eb, emb))[1])
    sb = scal(.5, sub(eb, emb))[1]
    sb = (-sb, sb)
    return (mul(S, cb), mul(Cx, sb)), (mul(Cx, cb), neg(mul(S, sb)))


def cell(K, a0, a1, t0, t1, tol, out, depth=0):
    """adds to out an enclosure of the integral of f(t)+f(-t) over [a0,a1]x[t0,t1]"""
    am = (a0 + a1) / 2
    ha = up(up(a1 - a0) / 2 + 1e-16)
    tm = (t0 + t1) / 2
    ht = up(up(t1 - t0) / 2 + 1e-16 * t1)
    ea = et = inf
    for rho in (2.0, 3.0):
        A = (rho + 1 / rho) / 2 * 1.0000001
        Bx = (rho - 1 / rho) / 2 * 1.0000001
        fac = 8 * rho ** (-2 * GN) / (1 - 1 / rho) * 1.0000001
        try:
            S, C = trigc(am, ha * A, ha * Bx)
            ea = min(ea, fac * csup(K, S, C, ((t0, t1), Z0)))
        except ZeroDivisionError:
            pass
        try:
            S, C = trig(a0, a1)
            et = min(et, fac * csup(K, (S, Z0), (C, Z0), ((dn(tm - ht * A), up(tm + ht * A)), (-up(ht * Bx), up(ht * Bx)))))
        except ZeroDivisionError:
            pass
    e = up((ea * 2 + et * 2) * ha * ht * 1.0000001)
    if not e <= tol * (ha * ht) ** .5:
        assert depth < 60, "subdivision did not converge"
        ra = ha / (min(am, HP - am) + 1 / (1 + t1))         # sizes relative to the natural length scales
        rt = ht / (t0 + 1)
        sa = ea > et if (ea < inf or et < inf) else ra > rt
        if sa:
            cell(K, a0, am, t0, t1, tol, out, depth + 1)
            cell(K, am, a1, t0, t1, tol, out, depth + 1)
        else:
            cell(K, a0, a1, t0, tm, tol, out, depth + 1)
            cell(K, a0, a1, tm, t1, tol, out, depth + 1)
        return
    Ha = scal(.5, sub((a1, a1), (a0, a0)))
    Ht = scal(.5, sub((t1, t1), (t0, t0)))
    Am = scal(.5, add((a1, a1), (a0, a0)))
    Tm = scal(.5, add((t1, t1), (t0, t0)))
    An = [add(Am, mul(Ha, x)) for x in XS]
    Tn = [add(Tm, mul(Ht, x)) for x in XS]
    s = Z0
    for x, w in zip(An, WS):
        S = (_sinp(max(0.0, x[0]))[0], min(1.0, _sinp(x[1])[1]))
        C = (_cosp(x[1])[0], min(1.0, _cosp(max(0.0, x[0]))[1]))
        r = Z0
        for t, v in zip(Tn, WS):
            r = add(r, mul(v, val(K, S, C, (max(0.0, t[0]), t[1]))))
        s = add(s, mul(w, r))
    s = mul(mul(Ha, Ht), s)
    out[0] = dn(out[0] + dn(s[0] - e))
    out[1] = up(out[1] + up(s[1] + e))
    out[2] += 1


def Cq(M):
    """|Q|/E <= Cq(M) (PROOF.md, Lemma 6.1; the Bernstein coefficients are checked in B6)"""
    return Fr(3 * (3 * M * M + 12 * M + 5), 2)


def tail(M, T):
    """bound for the integral of |f| over a in [0,pi/2], |t|>=T (Lemma 6.1).  For p>2,
       int_T^inf (1+t^2)^(-p/2) dt <= min( (1+T^2)^(1-p/2)/(T(p-2)), T^(1-p)/(p-1) )."""
    L = ilog(add(ONE, sqr((T, T))))

    def J(p):
        a = mul(iexp(mul(rat(2 - p, 2), L)), inv(mul((T, T), rat(p - 2))))
        lb = mul(rat(1 - p), ilog((T, T)))
        b = mul(iexp(lb), inv(rat(p - 1))) if lb[1] < 600 else a
        return (0.0, min(a[1], b[1]))
    if M == 2:                       # p=3 in both bounds
        w = add(scal(2.0, J(3)), mul(sqrt((32.0, 32.0)), J(3)))
    else:
        g1 = mul(sqrt(rat(2 ** (2 * M + 1))) if M < 40 else (0.0, inf), J(2 * M - 1) if M < 40 else ONE)
        g2 = mul(sqrt((8.0, 8.0)), J(M))
        w = add(scal(2.0, J(M + 1)), (0.0, min(g1[1], g2[1])))
    q = Cq(M)
    return up(mul(mul(scal(.5, PI), rat(q.numerator, q.denominator)), w)[1])


def region1(args):
    """enclosure of I(M)"""
    M, T, tol = args
    K = Con(M)
    out = [0.0, 0.0, 0]
    g = [0.0]
    x = min(2.0, T / 2)
    while x < T:
        g.append(x)
        x *= 2
    g.append(T)
    ref = 0.338 / math.sqrt(M)
    for u, v in zip(g, g[1:]):
        cell(K, 0.0, HP, u, v, ref * tol, out)
    # the a-range ends at HP instead of pi/2: excess width < 1e-15, |f| <= 2 Cq(M) sqrt 2 there
    ex = 1e-15 * T * 8 * float(Cq(M))
    r = up(tail(M, T) + ex)
    return M, dn(out[0] - r), up(out[1] + r), out[2]


# --- the rescaled integrand F(eps; s, tau), eps=1/M, and its eps-derivative (PROOF.md, Section 7) -------------
PA = [(k, v / 64.0) for k, v in A1.items()]
PB = [(k, v / 64.0) for k, v in B1.items()]


# dual intervals (value, d/deps)
def dadd(a, b):
    return (add(a[0], b[0]), add(a[1], b[1]))


def dsub(a, b):
    return (sub(a[0], b[0]), sub(a[1], b[1]))


def dmul(a, b):
    return (mul(a[0], b[0]), add(mul(a[0], b[1]), mul(a[1], b[0])))


def dinv(a):
    i = inv(a[0])
    return (i, neg(mul(sqr(i), a[1])))


def dsc(c, a):
    return (mul(c, a[0]), mul(c, a[1]))


def powers(a, n):              # a >= 0
    r = [ONE]
    for _ in range(n):
        x = mul(r[-1], a)
        r.append((max(0.0, x[0]), x[1]))
    return r


def poly(tab, Ep, Tp, sp):
    v = d = Z0
    for (i, j, k), c in tab:
        b = mul(Tp[j], sp[k])
        v = add(v, scal(c, mul(b, Ep[i])))
        if i:
            d = add(d, scal(c * i, mul(b, Ep[i - 1])))
    return (v, d)


def _ser(x, name, n=40):
    """sum_k coef_k x^k with 0<=coef_k<=1, 0<=x<1; tail <= x^n/(1-x)"""
    t = Z0
    X = (x, x)
    for k in range(n - 1, -1, -1):
        t = add(mul(t, X), SER[name][k])
    xn = powers(X, n)[n]
    return (t[0], up(t[1] + div(xn, sub(ONE, X))[1]))


SER = {
    "at": [rat(1, 2 * k + 1) for k in range(40)],            # atanh(rho)/rho, r=rho^2
    "dat": [rat(k + 1, 2 * k + 3) for k in range(40)],       # its derivative in r
    "l": [rat(1, k + 1) for k in range(40)],                 # -ln(1-r)/r
    "dl": [rat(k + 1, k + 2) for k in range(40)],            # its derivative in r
}


def ser(name, r):              # increasing functions
    return (_ser(r[0], name)[0], _ser(r[1], name)[1])


def _log1(x):                  # ln(1+x)
    return (_logp(dn(1 + x))[0], _logp(up(1 + x))[1])


def _L1(x):                    # ln(1+x)/x, decreasing
    if x < .02:
        return (dn(dn(1 - x / 2)), up(up(up(1 - x / 2) + x * x / 3)))
    return div(_log1(x), (x, x))


def _dL(x):                    # derivative of ln(1+x)/x, increasing, in [-1/2,0)
    if x < .05:
        return (-.5 + 2 * x / 3 - 3 * x * x / 4 - 1e-15, -.5 + 2 * x / 3 + 1e-15)
    X = (x, x)
    return div(sub(div(X, add(ONE, X)), _log1(x)), sqr(X))


def Lf(u):
    return (max(0.0, _L1(u[1])[0]), min(1.0, _L1(u[0])[1])), (_dL(u[0])[0], _dL(u[1])[1])


def Asf(z):                    # A(z)=asinh(sqrt z)/sqrt z on [0,1]: alternating series, A decreasing, A' increasing
    def A(x):
        return (1 - x / 6 - 1e-15, 1 - x / 6 + 3 * x * x / 40 + 1e-15)

    def dA(x):
        return (-1 / 6 + 3 * x / 20 - 15 * x * x / 112 - 1e-15, -1 / 6 + 3 * x / 20 + 1e-15)
    assert z[1] <= 1
    return ((A(z[1])[0], min(1.0, A(z[0])[1])), (max(-.16666666666666669, dA(z[0])[0]), min(0.0, dA(z[1])[1])))


def Cosh(u):                   # cosh(sqrt u)
    E = iexp(sqrt(u))
    return scal(.5, add(E, inv(E)))


def Sinhc(u):                  # sinh(sqrt u)/sqrt u, increasing
    def f(x):
        if x < .05:
            return (1 + x / 6 - 1e-15, 1 + x / 6 + x * x / 119 + 1e-15)
        q = sqrt((x, x))
        E = iexp(q)
        return div(scal(.5, sub(E, inv(E))), q)
    return (f(u[0])[0], f(u[1])[1])


def dSinhc(u):                 # derivative in u, increasing
    def f(x):
        if x < .3:
            return (1 / 6 + x / 60 - 1e-15, 1 / 6 + x / 60 + x * x / 1600 + 1e-15)
        q = sqrt((x, x))
        E = iexp(q)
        iE = inv(E)
        return div(scal(.5, sub(scal(.5, add(E, iE)), div(scal(.5, sub(E, iE)), q))), (x, x))
    return (f(u[0])[0], f(u[1])[1])


def dF(E, s, tau):
    """enclosure of (d/deps) F(eps; s, tau) for eps in E, s=S^2, tau in the given intervals"""
    T = sqr(tau)
    x = mul(s, T)
    ed = (E, ONE)
    z = (scal(.25, mul(E, x)), scal(.25, x))
    c = sqrt(add(ONE, z[0]))
    ch = (c, mul(scal(.5, z[1]), inv(c)))
    w = mul(T, sub(ONE, scal(.5, s)))
    ew = (mul(E, w), w)
    b0 = dmul(ch, (add(ONE, ew[0]), w))
    ib2 = dinv(dmul(b0, b0))
    q = dsc(scal(.0625, mul(sqr(x), x)), dmul((sqr(E), scal(2.0, E)), ib2))         # r/eps, r=rho^2
    r = dmul(ed, q)
    zz = (z[0][1],) * 2                                                             # r <= 4z^3/((1+z)(1+2z)^2)
    cap = div(scal(4.0, mul(sqr(zz), zz)), mul(add(ONE, zz), sqr(add(ONE, scal(2.0, zz)))))[1]
    r = ((max(0.0, r[0][0]), min(r[0][1], cap)), r[1])
    L1, dL1 = Lf(z[0])
    L2, dL2 = Lf(ew[0])
    Ln = (mul(scal(.25, x), L1), mul(mul(scal(.25, x), z[1]), dL1))
    Ln = dadd(Ln, (scal(2.0, mul(w, L2)), scal(2.0, mul(sqr(w), dL2))))
    Ln = dsub(Ln, dmul(q, (ser("l", r[0]), mul(ser("dl", r[0]), r[1]))))            # (1/eps) ln Pi
    e0 = sub((-.5, -.5), scal(1.25, E))
    ex = dmul((e0, (-1.25, -1.25)), Ln)
    a, da = Asf(z[0])
    g = dadd((scal(.75, a), scal(.75, mul(da, z[1]))),
             dsc(scal(.25, x), dmul(dmul((add(ONE, scal(2.5, E)), (2.5, 2.5)), dinv(b0)),
                                    (ser("at", r[0]), mul(ser("dat", r[0]), r[1])))))
    g = ((max(0.0, g[0][0]), g[0][1]), g[1])
    lam = dsc(x, dmul(ed, dmul(g, g)))                                              # lambda^2
    lam = ((max(0.0, lam[0][0]), lam[0][1]), lam[1])
    W = iexp(ex[0])
    # envelope W cosh(lambda) <= y^{3/2} (pq)^{-(1/eps+5/2)/2}
    sc = (max(0.0, dn(1 - s[1])), min(1.0, up(1 - s[0])))
    Tc = mul(sc, T)
    lc = add(mul(T, Lf(mul(E, T))[0]), mul(Tc, Lf(mul(E, Tc))[0]))
    env = iexp(add(scal(1.5, ilog(add(sqrt(z[0]), c))), mul(e0, lc)))[1]

    def clip(v):
        return (min(v[0], env), min(v[1], env))
    Cw = clip(mul(W, Cosh(lam[0])))
    Sw = clip(mul(W, Sinhc(lam[0])))
    dS = clip(mul(W, dSinhc(lam[0])))
    CH = (Cw, mul(scal(.5, Sw), lam[1]))
    SH = (Sw, mul(dS, lam[1]))
    Ep, Tp, sp = powers(E, 6), powers(T, 5), powers(s, 3)
    A = poly(PA, Ep, Tp, sp)
    B = poly(PB, Ep, Tp, sp)
    br = dsub(dmul(A, CH), dmul(dmul(B, ch), dsc(scal(.5, x), dmul(g, SH))))
    pre = dmul(dinv(ch), dinv((sub(ONE, scal(.5, E)), (-.5, -.5))))
    tot = dmul(pre, br)
    return scal(2.0, add(tot[1], mul(ex[1], tot[0])))


def region3(args):
    """upper bound for sup_{e0<=eps<=e1} of the integral over a and tau in [t0,t1] of |dF/deps|"""
    e0, e1, na, i0, i1, taus = args
    E = (e0, e1)
    tot = 0.0
    ag = [math.pi / 2 * i / na for i in range(na)] + [HP]
    for i in range(i0, i1):
        s = (max(0.0, sqr(_sinp(ag[i]))[0]), min(1.0, sqr(_sinp(ag[i + 1]))[1]))
        wa = up(ag[i + 1] - ag[i])
        for u, v in zip(taus, taus[1:]):
            g = dF(E, s, (u, v))
            tot = up(tot + up(up(max(abs(g[0]), abs(g[1])) * wa) * up(v - u)))
    return tot


def tail_majorant():
    """X2: bound for sup_eps of the integral over a and 16<=tau, eps tau^2<=4, of |dF/deps|, 0<eps<=1/100
       (PROOF.md, Lemma 7.2).  Exact rationals; only the final power (1+eps0 T1)^(-50) is a rational power."""
    T1 = Fr(256)
    r = Fr
    absA = sum(abs(r(v, 64)) * 4 ** i * T1 ** (j - i) for (i, j, k), v in A1.items())
    absB = sum(abs(r(v, 64)) * 4 ** i * T1 ** (j - i) for (i, j, k), v in B1.items())
    dA = sum(i * abs(r(v, 64)) * r(4) ** (i - 1) * T1 ** (j - i + 1) for (i, j, k), v in A1.items())
    dB = sum(i * abs(r(v, 64)) * r(4) ** (i - 1) * T1 ** (j - i + 1) for (i, j, k), v in B1.items())
    assert max(j - i for (i, j, k) in A1) == 2 and max(j - i for (i, j, k) in B1) == 1
    G = r(3, 4) + r(281, 1000) * T1
    dG = r(72, 100) * T1 + r(39, 100) * T1 ** 2
    dL = T1 * G * G + 8 * G * dG
    rt2 = r(3, 2)
    br = absA + absB * rt2 * T1 / 2 * G
    dbr = dA + absA * dL / 2 + rt2 * T1 / 2 * (dB * G + absB * T1 / 8 * G + absB * dG + absB * G * dL / 2)
    lg = T1 / 8 + r(503, 1000) + r(5, 2) * T1 + r(615, 1000) * T1 ** 2
    H = 2 * r(1006, 1000) * r(376, 100) * (dbr + lg * br)              # polynomial in T of degree <= 6
    w = (1 + T1 / 100) ** -50
    kap = 50 * (T1 / 100) / (1 + T1 / 100)
    return float(r(16, 10) * H * w * 16 / (2 * kap - 13)) * (1 + 1e-12)


def far_majorant():
    """X3 = sup_{M>=100} 2 M(M+1) sqrt(M+1) (pi/2) Cq(M+1) (2+sqrt 8) 4.96^(1-M/2)/(1.99(M-2)); decreasing in M"""
    M = 100
    b = 2 * M * (M + 1) * math.sqrt(M + 1) * 1.58 * float(Cq(M + 1)) * 4.83 / (1.99 * (M - 2))
    assert (102 / 100) ** 6 * 4.96 ** -.5 < 1
    return b * 4.96 ** (1 - M / 2) * 1.0001


M0 = 100
CHECK = (100, 133, 200, 400)


def job(a):
    return region1(a[1]) if a[0] == 1 else region3(a[1])


def run_jobs(jobs):
    w = max(1, min(4, (os.cpu_count() or 1) - 1))
    if w > 1:
        try:
            import multiprocessing as mp
            with mp.get_context("spawn").Pool(w) as pool:
                return pool.map(job, jobs, chunksize=1)
        except (ImportError, OSError, RuntimeError):
            report("process pool unavailable, running serially")
    return [job(j) for j in jobs]


def part_c():
    jobs = []
    Ms = list(range(2, M0 + 1)) + [m for m in CHECK if m > M0]
    for M in Ms:
        T = .05
        while not tail(M, T) * math.sqrt(M) < .017 / M:
            T *= 1.2
        jobs.append((1, (M, T, .1 / M if M <= M0 else .003)))
    na, nt = 32, 100
    taus = [4.0 * j / nt for j in range(nt + 1)] + [4 + 24.0 * j / nt for j in range(1, nt // 2 + 1)]
    assert taus[-1] == 16.0
    eps_cells = [(0.0, up(1 / 400)), (dn(1 / 400), up(1 / 200)), (dn(1 / 200), up(1 / 133)), (dn(1 / 133), up(1 / 100))]
    for e0, e1 in eps_cells:
        for i in range(0, na, 8):
            jobs.append((3, (e0, e1, na, i, i + 8, taus)))
    jobs.reverse()
    res = run_jobs(jobs)
    res.reverse()
    I = {r[0]: r for r in res[:len(Ms)]}
    X = []
    for c in range(4):
        s = 0.0
        for r in res[len(Ms) + 4 * c:len(Ms) + 4 * c + 4]:
            s = up(s + r)
        X.append(s)
    # C1. finite range
    worst = inf
    for M in range(2, M0):
        lo = mul(rat(2 * M + 4, 2 * M + 1), (I[M][1],) * 2)[0]
        assert I[M][1] > 0 and lo > I[M + 1][2], "chain fails at M=%d" % M
        worst = min(worst, M * (lo / I[M + 1][2] - 1))
    for M in (2, 3, 4, 5, 10, 20, 50, 100):
        print("          I(%d) in [%.6f, %.6f]" % (M, I[M][1], I[M][2]))
    report("C1 D(M) > D(M+1) certified for 2 <= M < %d (min of M*(relative margin) = %.3f)" % (M0, worst))
    # C2. infinite range
    X2, X3 = tail_majorant(), far_majorant()
    print("          tail majorants X2 = %.3e, X3 = %.3e" % (X2, X3))
    assert 0 < X2 < .01 and 0 < X3 < .01
    J = {M: up(0.0) + dn(I[M][1] * dn(math.sqrt(M)) * (1 - 1e-14)) for M in CHECK}
    for (Ma, Mb), x in zip(((400, None), (200, 400), (133, 200), (100, 133)), X):
        xx = up(x + .02)
        if Mb is None:
            jlo = J[Ma] - xx / Ma * (1 + 1e-12)
        else:
            jlo = min(J[Ma], J[Mb]) - xx * (1 / Ma - 1 / Mb) / 2 * (1 + 1e-12)
        print("          M >= %d%s: |dJ/deps| <= %.3f, J >= %.4f, need < %.2f"
              % (Ma, "" if Mb is None else ", M <= %d" % Mb, xx, jlo, 2 * Ma * jlo))
        assert jlo > 0 and xx < 2 * Ma * jlo * (1 - 1e-12)
    report("C2 D(M) > D(M+1) certified for every integer M >= %d" % M0)


# ----------------------------------------------------------------------------
# Part D: floating-point diagnostics (independent cross-checks, not used in any proof)
# ----------------------------------------------------------------------------
def fgl(n):
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - .25) / (n + .5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-15:
                break
        xs.append(x)
        ws.append(2 / ((1 - x * x) * dp * dp))
    return xs, ws


def fgh(n):
    """Gauss-Hermite rule for N(0,1), Newton with deflation"""
    xs = []

    def he(x):
        p0, p1 = 1.0, x
        for k in range(2, n + 1):
            p0, p1 = p1, x * p1 - (k - 1) * p0
        return p0, p1
    g = [-2 * math.sqrt(n) + 4 * math.sqrt(n) * i / 4000 for i in range(4001)]
    for u, v in zip(g, g[1:]):
        fu, fv = he(u)[1], he(v)[1]
        if fu == 0 or fu * fv < 0:
            for _ in range(80):
                m = (u + v) / 2
                if he(u)[1] * he(m)[1] <= 0:
                    v = m
                else:
                    u = m
            xs.append((u + v) / 2)
    assert len(xs) == n
    return xs, [math.factorial(n) / (n * he(x)[0]) ** 2 for x in xs]


def part_d():
    X, W = fgl(40)
    a = [(x + 1) * math.pi / 4 for x in X]
    # C(2,2) from Theorem A versus the limit of M^2 D(M)/2 from the exact 2 x 2 x m formula
    c22 = 0.0
    j0 = 0.0
    for x, w in zip(a, W):
        s = math.sin(x) ** 2
        nu = 2 - .75 * s
        c22 += w * math.pi / 4 * (9 * s ** 2 * nu ** -2.5 + 135 / 4 * s ** 3 * nu ** -3.5) / 64

        def g(k):
            return .5 * math.gamma(k + .5) / (1 - 3 * s / 8) ** (k + .5)
        poly0 = {1: 0.75 - 1.5 * s, 2: 33 / 16 * s - 27 / 32 * s * s}
        b0, b1 = 1.5, 9 / 8 * s                    # B1 at eps=0; multiplied by -(sT/2)(3/4+sT/4)
        for k, cf in ((1, -b0 * s * 3 / 8), (2, -b0 * s * s / 8 - b1 * s * 3 / 8), (3, -b1 * s * s / 8)):
            poly0[k] = poly0.get(k, 0) + cf
        j0 += w * math.pi / 4 * 2 * sum(cf * g(k) for k, cf in poly0.items())
    print("          C(2,2) = %.12f (Theorem A), %.12f (limit of the 2x2xm formula)" % (c22, j0 / math.sqrt(2 * math.pi)))
    assert abs(c22 - j0 / math.sqrt(2 * math.pi)) < 1e-10
    # format (2,3): E[X Delta D] versus -E[X^4 D]/16 by Gauss rules that are exact in the Gaussian variables
    zx, zw = fgh(4)
    ax, aw = fgh(8)
    lhs = rhs = 0.0
    for x, w in zip(a, W):
        co, si = math.cos(x), math.sin(x)
        s1 = 1 / math.sqrt(1 + (2 * co * si) ** 2 / 4 + (co * co - si * si) ** 2)
        s2 = 1 / math.sqrt(1 + co * co)
        for i, wi in zip(ax, aw):
            for j, wj in zip(ax[4:], aw[4:]):
                z1, z2 = i * s1, j * s2
                XX = 2 * co * si * z1
                h = XX / 2
                # frame xi=(co,si,0), e=(-si,co,0), f=(0,0,1); A0 = z1 (e1 e2) + z2 (e1 e3)
                t = (-(co * co - si * si) * z1, -co * z2)
                Ap = (-2 * si * co * z1, -si * z2, 0.0)          # ee, ef, ff
                an = Ap[0] ** 2 + 2 * Ap[1] ** 2 + Ap[2] ** 2
                q = t[0] ** 2 + t[1] ** 2
                ww = w * si * wi * 2 * wj * s1 * s2
                for p0, v0 in zip(zx, zw):
                    for u1, v1 in zip(zx, zw):
                        for u2, v2 in zip(zx, zw):
                            for u3, v3 in zip(zx, zw):
                                H = (math.sqrt(2) * u1, u2, math.sqrt(2) * u3)
                                k0 = H[0] - p0 + Ap[0] - h
                                k1 = H[1] + Ap[1]
                                k2 = H[2] - p0 + Ap[2] - h
                                D = (k0 * k2 - k1 * k1) ** 2
                                d, DA = 3, 2
                                trH = H[0] + H[2]
                                trH3 = H[0] ** 3 + H[2] ** 3 + 3 * H[1] ** 2 * trH
                                r = H[0] * t[0] ** 2 + 2 * H[1] * t[0] * t[1] + H[2] * t[1] ** 2
                                De = (h * (h * h + an / 4 - DA / 2 - 1)
                                      + p0 * (2 * h * h + q + an / 4 - DA / 2 - 1 - d) - trH + r / 2
                                      + (p0 ** 3 - 3 * p0) / 3 + (trH3 - 3 * d * trH) / 6)
                                v = ww * v0 * v1 * v2 * v3 * D
                                lhs += v * XX * De
                                rhs -= v * XX ** 4 / 16
    print("          format (2,3): E[X Delta D] = %.12f, -E[X^4 D]/16 = %.12f (unnormalised)" % (lhs, rhs))
    assert abs(lhs - rhs) < 1e-9 * abs(rhs)
    report("D  floating-point cross-checks")


def main():
    part_a()
    part_b()
    part_d()
    part_c()
    report("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
