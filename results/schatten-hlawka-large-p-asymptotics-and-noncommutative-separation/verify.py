#!/usr/bin/env python3
"""Deterministic verifier for PROOF.md (MI-25, Hlawka constants of Schatten norms).

Standard library only. Three kinds of checks:
  EXACT     rational arithmetic (Fractions, and the field Q(om), om^3 = 1);
  INTERVAL  outward-rounded Decimal intervals (Decimal exp, ln, sqrt are
            correctly rounded; every result is widened by one unit);
  AUDIT     floating point tests of the matrix lemmas on seeded instances.
            These are sanity checks and not proofs.
Run:  python3 -IB verify.py
"""
import sys

if sys.flags.optimize:
    sys.stderr.write("verify.py refuses to run with -O or -OO\n")
    raise SystemExit(2)

import cmath
import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

getcontext().prec = 60
COUNT = {"EXACT": 0, "INTERVAL": 0, "AUDIT": 0}


def check(kind, cond, msg):
    COUNT[kind] += 1
    if not cond:
        sys.stderr.write("FAILED [%s]: %s\n" % (kind, msg))
        raise SystemExit(1)


# ---------------------------------------------------------------- intervals
class I:
    """Closed interval with Decimal end points and outward rounding."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=None):
        if isinstance(a, I):
            self.a, self.b = a.a, a.b
        elif isinstance(a, Fr):
            q = Decimal(a.numerator) / Decimal(a.denominator)
            exact = Fr(q) == a
            self.a = q if exact else q.next_minus()
            self.b = q if exact else q.next_plus()
        else:
            self.a = Decimal(a)
            self.b = self.a if b is None else Decimal(b)

    @staticmethod
    def out(lo, hi):
        return I(lo.next_minus(), hi.next_plus())

    def __add__(s, o):
        o = I(o)
        return I.out(s.a + o.a, s.b + o.b)

    __radd__ = __add__

    def __neg__(s):
        return I(-s.a, -s.b) if s.a == s.b else I(-s.b, -s.a)

    def __sub__(s, o):
        return s + (-I(o))

    def __rsub__(s, o):
        return I(o) - s

    def __mul__(s, o):
        o = I(o)
        c = [s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b]
        return I.out(min(c), max(c))

    __rmul__ = __mul__

    def __truediv__(s, o):
        o = I(o)
        if o.a <= 0 <= o.b:
            raise ZeroDivisionError("interval contains zero")
        c = [s.a / o.a, s.a / o.b, s.b / o.a, s.b / o.b]
        return I.out(min(c), max(c))

    def __rtruediv__(s, o):
        return I(o) / s

    def __lt__(s, o):
        return s.b < I(o).a

    def __gt__(s, o):
        return s.a > I(o).b

    def __le__(s, o):
        return s.b <= I(o).a

    def __ge__(s, o):
        return s.a >= I(o).b


def ln(x):
    x = I(x)
    return I.out(x.a.ln(), x.b.ln())


def exp(x):
    x = I(x)
    return I.out(x.a.exp(), x.b.exp())


def sqrt(x):
    x = I(x)
    return I.out(x.a.sqrt(), x.b.sqrt())


def pw(x, y):
    """x^y for a nonnegative interval x and a positive exponent y."""
    x, y = I(x), I(y)
    if x.b == 0:
        return I(0)
    if x.a <= 0:
        return I(Decimal(0), exp(y * ln(I(x.b))).b)
    return exp(y * ln(x))


LN2 = ln(2)

# ------------------------------------------------------ 1. exact certificates


def amgm(name, terms, target, p):
    """sum w_i u^(e_i) >= W u^(target), W = sum w_i, by weighted AM-GM."""
    w = sum(t[0] for t in terms)
    check("EXACT", all(t[0] >= 0 for t in terms) and w > 0, name + " weights at p=%s" % p)
    check("EXACT", sum(t[0] * t[1] for t in terms) == w * target, name + " exponent at p=%s" % p)


def exact_certificates():
    # All identities are rational functions of p of numerator degree <= 4;
    # agreement at 40 points of each range proves them.
    big = [Fr(2) + Fr(k, 7) for k in range(1, 41)] + [Fr(400), Fr(10 ** 6)]
    small = [1 + Fr(k, 41) for k in range(1, 41)] + [Fr(2)]
    for p in big:
        q = p / (p - 1)
        e = 2 / (p - 1)
        check("EXACT", q - 1 == 1 / (p - 1) == e / 2, "q-1")
        check("EXACT", 2 * q == 2 + e == e * p, "2q")
        check("EXACT", (p - 1) * (q - 1) == 1 and q / p == q - 1, "conjugacy")
        check("EXACT", 1 - 1 / (2 * q) == Fr(1, 2) * (1 + 1 / p), "Lemma 4(4) constant")
        # Lemma 4(1): (2-q) + (q-1) k^(p-1) >= k
        amgm("L4.1", [(2 - q, Fr(0)), (q - 1, p - 1)], Fr(1), p)
        # Lemma 4(2): (1-2/p) v^2 + (2/p) u v >= u^(2/p) v^(2-2/p)
        amgm("L4.2 u", [(1 - 2 / p, Fr(0)), (2 / p, Fr(1))], 2 / p, p)
        amgm("L4.2 v", [(1 - 2 / p, Fr(2)), (2 / p, Fr(1))], 2 - 2 / p, p)
        # Lemma 4(4): (1-1/q) v^2 + v^(1/q) >= (2-1/q) v
        amgm("L4.4", [(1 - 1 / q, Fr(2)), (Fr(1), 1 / q)], Fr(1), p)
        c = 1 - 1 / (2 * q)
        check("EXACT", c - 1 / (2 * q) == 1 - 1 / q and 2 * c == 2 - 1 / q, "L4.4 coefficients")
        # Prop 9, p >= 2, M = 2p: (2p-1)a^2 + p a^(2/p) + (p+1) >= 4 p a
        amgm("P9.M", [(2 * p - 1, Fr(2)), (p, 2 / p), (p + 1, Fr(0))], Fr(1), p)
        check("EXACT", (2 * p - 1) + p + (p + 1) == 4 * p, "P9.M total weight")
        # lower bound at -s: (1+a)^2 <= p + (p/(p-1)) a^2 since product of the excesses is 1
        check("EXACT", (p - 1) * (p / (p - 1) - 1) == 1, "P9 Cauchy")
    for p in small:
        amgm("P9 M=2, u>=0", [(Fr(1, 4), p), (p / 4, Fr(1)), ((3 - p) / 4, Fr(0))], p / 2, p)
        amgm("P9 M=2, -s", [((2 - p) / p, p), ((2 * p - 2) / p, p / 2)], Fr(1), p)
        amgm("P9 m, u>=0", [(2 - p, p), (2 * (p - 1), p / 2)], Fr(1), p)
        check("EXACT", (2 - p) + 2 * (p - 1) == p, "P9 m total weight")
        check("EXACT", (p - 1) * (p / (p - 1) - 1) == 1, "P9 Cauchy")
    # algebra of Section 4, polynomial identities of degree <= 4 in t and D = Delta^2
    for i in range(7):
        for j in range(7):
            t, D = Fr(i, 6), Fr(j, 3)
            f = 1 - D / 2
            check("EXACT", 1 - f * f == D * (1 - D / 4), "1-f^2")
            lhs = 1 - t * (1 - t) * D - (1 - t * D / 2) ** 2
            check("EXACT", lhs == t * t * (1 - f * f), "collection in B_Y")
            check("EXACT", (1 - t) + t * f == 1 - t * D / 2, "w = (1-t+tf)a + tc")
            for Q in (Fr(1), Fr(3, 2), Fr(7, 3)):
                v = f * Q * D + (1 - f) * Q - f * (1 - f)
                check("EXACT", v == (1 - f * f) + (Q - 1) * (1 - f) * (2 * f + 1), "Lemma 6 high part")
                if 0 <= f <= 1:
                    check("EXACT", v <= (1 - f * f) + Fr(3, 2) * (Q - 1) * D, "Lemma 6 high bound")
    for y in range(1, 9):
        for z in range(1, 9):
            t, h = Fr(z, y + z), Fr(y * z, y + z)
            check("EXACT", y * t == z * (1 - t) == h, "vertex weight")
            check("EXACT", y * t * t + z * (1 - t) ** 2 == h, "vertex weight, squares")
            for x in range(1, 9):
                s = sum(Fr(a, b) for a in (x, y, z) for b in (x, y, z)) - 3
                check("EXACT", s >= 6, "AM-GM of six ratios")


# ------------------------------------------------ 2. exact witness in Q(om)
class W:
    """a + b om with om^2 = -1 - om, a and b rational."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __add__(s, o):
        return W(s.a + o.a, s.b + o.b)

    def __sub__(s, o):
        return W(s.a - o.a, s.b - o.b)

    def __mul__(s, o):
        bb = s.b * o.b
        return W(s.a * o.a - bb, s.a * o.b + s.b * o.a - bb)

    def conj(s):
        return W(s.a - s.b, -s.b)

    def norm2(s):
        return s.a * s.a - s.a * s.b + s.b * s.b


def exact_witness():
    om = [W(1), W(0, 1), W(-1, -1)]
    pts = 0
    for m in range(1, 12):
        for n in range(m + 1, 14):
            den = m * m + n * n
            c, s = Fr(n * n - m * m, den), Fr(2 * m * n, den)
            u = s * s
            v = [(W(c), om[k] * W(s)) for k in range(3)]
            X = [[[a * b for b in vk] for a in vk] for vk in v]

            def add(*Ms):
                R = [[W(0), W(0)], [W(0), W(0)]]
                for M in Ms:
                    R = [[R[i][j] + M[i][j] for j in range(2)] for i in range(2)]
                return R

            def fro2(M):
                return sum(e.norm2() for r in M for e in r)

            def det(M):
                return M[0][0] * M[1][1] - M[0][1] * M[1][0]

            S = add(*X)
            check("EXACT", S[0][0].a == 3 * (1 - u) and S[0][0].b == 0, "sum entry")
            check("EXACT", all(S[i][j].norm2() == 0 for i, j in ((0, 1), (1, 0), (1, 1))), "sum zeros")
            for M in X:
                check("EXACT", fro2(M) == 1 and det(M).norm2() == 0, "unit rank one")
            g2 = 1 - 3 * u + 3 * u * u
            for i, j in ((0, 1), (0, 2), (1, 2)):
                M = add(X[i], X[j])
                re2 = (1 - 3 * u / 2) ** 2 - 3 * u * u / 4
                check("EXACT", fro2(M) == 2 + 2 * re2, "pair Frobenius norm")
                check("EXACT", det(M).norm2() == (1 - g2) ** 2 and g2 <= 1, "pair determinant")
                check("EXACT", 2 + 2 * re2 + 2 * (1 - g2) == 4 * (1 - 3 * u * u / 4), "(s1+s2)^2")
                check("EXACT", 2 + 2 * re2 - 2 * (1 - g2) == 4 * (1 - 3 * u / 2) ** 2, "(s1-s2)^2")
            pts += 1
    # entries are polynomials of low degree in (c, s) on the circle; many points
    check("EXACT", pts >= 60, "enough points for the polynomial identities")


# ----------------------------------------------------- 3. interval constants
def ratio_z3(u, p):
    """L/R for the family (12) of PROOF.md, u in (0, 2/3], as an interval."""
    u, p = I(u), I(p)
    A = sqrt(1 - Fr(3, 4) * u * u)
    b = 1 - Fr(3, 2) * u
    s1, s2 = A + b, A - b
    if b.a <= 0:
        b = I(max(b.a, Decimal(0)), max(b.b, Decimal(0)))
        s1, s2 = A + b, A - b
    return 3 * u / (6 - 3 * pw(pw(s1, p) + pw(s2, p), 1 / p))


def ratio_cyclic(t, p):
    t, p = I(t), I(p)
    n = pw(2 + pw(t, p), 1 / p)
    pair = pw(2 * pw(1 - t, p) + pw(I(2), p), 1 / p)
    return (3 * n - pw(I(3), 1 / p) * (2 - t)) / (6 * n - 3 * pair)


def interval_constants():
    inv3 = 1 / (3 * LN2)
    check("INTERVAL", I("0.480898") < inv3 < I("0.480899"), "1/(3 ln 2)")
    # Section 5, p >= 400, r <= 1/20
    s2 = sqrt(2)
    slope = 2 * s2 * (I(Fr(400, 399)) + 1)
    check("INTERVAL", slope < I("5.6643"), "exponent of Q")
    top = I("5.6643") / 20
    check("INTERVAL", (exp(top) - 1) * 20 < I("6.55"), "Q - 1 <= 6.55 r")
    v2 = exp(-(s2 * Fr(399, 20)))
    check("INTERVAL", v2 < exp(I(-28)), "v^2")
    # 2(1+1/kappa) v^2/p + 2/p <= 0.101 r, with 1/p = r^2 <= r/20, 1/kappa = 1/(4r)
    tail = 2 * v2 * (I(Fr(1, 20)) + Fr(1, 4)) + 2 * I(Fr(1, 20))
    check("INTERVAL", tail < I("0.101"), "tail of sigma")
    sig = 8 + I(Fr(3, 2)) * Fr(6, 5) * I("6.55") + I("0.101")
    check("INTERVAL", sig < I("19.9"), "sigma <= 19.9 r")
    x = LN2 / (2 * 399)
    check("INTERVAL", x < I("0.5") and LN2 * Fr(400, 399) < I("0.71"), "1/g")
    r = I(Fr(1, 20))
    main = inv3 * (I("39.8") + I("0.71") * r * (1 + I("39.8") * r))
    check("INTERVAL", main < I("19.21"), "first term")
    second = (4 + r) * (1 + I("0.71") * r * r) / (2 * LN2)
    check("INTERVAL", second < I("2.93"), "second term")
    third = I(2) + (18 + I(Fr(400, 399))) / 2
    check("INTERVAL", third < I("11.51"), "third term")
    check("INTERVAL", main + second + third < I(34), "total coefficient")
    # direct evaluation of (11) as a cross check of the chain
    for p in (400, 401, 450, 500, 700, 1000, 3000, 10 ** 4, 10 ** 6, 10 ** 9):
        P = I(p)
        q = P / (P - 1)
        e = 2 / (P - 1)
        rt = sqrt(P)
        kap = 4 / rt
        eta = s2 / rt
        z = 1 + e / eta
        Q = z * z * exp(2 * eta)
        w2 = exp(-(eta * (P - 1)))
        sg = 2 * kap + Fr(3, 2) * (1 + kap) * (Q - 1) + 2 * (1 + 1 / kap) * w2 / P + 2 / P
        K = 20 + (18 + q) / kap
        g = (1 - exp(-(LN2 * (q - 1)))) / q
        U = (1 + 2 * sg) / (3 * g) + (kap + 1 / P) / (2 * g) + 2 * K
        check("INTERVAL", U < P * inv3 + 34 * rt, "(11) at p=%d" % p)
    # Section 6, convex function at both ends
    for p, bd in ((2, "-41"), (400, "-70")):
        P = I(p)
        val = 2 * P + 2 + 2 / (P - 1) - P * inv3 - 34 * sqrt(P)
        check("INTERVAL", val < I(bd), "crude bound at p=%d" % p)
    # Section 7
    check("INTERVAL", 1 / (12 * LN2 * LN2) + Fr(1, 12) < I("0.257"), "constant 0.257")
    check("INTERVAL", 8 * (pw(I(3), Fr(1, 8)) - 1) < I("1.179"), "p(3^(1/p)-1) at 8")
    check("INTERVAL", ln(8) / 8 < I("0.26"), "ln 8 / 8")
    check("INTERVAL", I("1.179") * (1 + I("0.26")) < I("1.49"), "p zeta")
    check("INTERVAL", (ln(8) + I("1.49")) / 8 < I("0.5"), "zeta < 1/2")
    check("INTERVAL", 1 / (6 * LN2) < I("0.2405"), "1/(6 ln 2)")
    check("INTERVAL", I("0.514") + I("1.49") * I("0.2405") < I(1), "constant 1 in (A2)")
    for p in (8, 9, 10, 15, 20, 50, 100, 400, 1000, 10 ** 5):
        P = I(p)
        val = ratio_cyclic(1 - ln(P) / P, P)
        check("INTERVAL", val > P * inv3 - ln(P) / 4 - 1, "(A2) at p=%d" % p)
        if p >= 400:
            check("INTERVAL", val < P * inv3 + 34 * sqrt(P), "(A1) against the witness, p=%d" % p)
    # Section 8
    pc = 2 * LN2 / ln(I(Fr(8, 3)))
    check("INTERVAL", I("1.41339") < pc < I("1.41340"), "p_c")
    check("INTERVAL", I(Fr(5, 3)) + ln(I(Fr(4, 3))) < I(2), "constant 2 in (B1)")
    check("INTERVAL", sqrt(I(Fr(2, 3))) > I("0.5"), "A > 1/2")
    for k in list(range(1, 42)) + [Fr(4133, 100)]:
        p = 1 + Fr(k) / 100
        P = I(p)
        den = 6 - sqrt(6) * pw(I(2), 1 / P)
        check("INTERVAL", den > I(0) and 2 / den > I(1), "(C1) at p=%s" % p)
        # agreement of the closed form with (12) at u = 2/3
        d = ratio_z3(Fr(2, 3), p) - 2 / den
        check("INTERVAL", d.a < Decimal("1e-20") and d.b > Decimal("-1e-20"), "(12) at u=2/3")
    P = I("1.4134")
    check("INTERVAL", 2 / (6 - sqrt(6) * pw(I(2), 1 / P)) < I(1), "(C1) stops at p_c")
    for num, den in [(2, 3), (1, 2), (1, 3), (1, 10), (1, 100), (1, 10 ** 4), (1, 10 ** 8), (1, 10 ** 12)]:
        s = Fr(num, den)
        val = ratio_z3(s, 1 + s)
        low = 2 / (3 * I(s) * (ln(1 / I(s)) + 2))
        check("INTERVAL", val > low, "(B1) at s=%s" % s)
        check("INTERVAL", val < 2 * (1 + I(s)) / s, "Prop 9 against the witness at s=%s" % s)


# ----------------------------------------------------------- 4. float audit
def mul(A, B):
    Bt = list(zip(*B))
    return [[sum(x * y for x, y in zip(r, c)) for c in Bt] for r in A]


def adj(A):
    return [[x.conjugate() for x in c] for c in zip(*A)]


def lin(*terms):
    n, m = len(terms[0][1]), len(terms[0][1][0])
    return [[sum(k * M[i][j] for k, M in terms) for j in range(m)] for i in range(n)]


def tr2(A, B):
    """Re tr A B"""
    return sum((A[i][j] * B[j][i]).real for i in range(len(A)) for j in range(len(B)))


def eigh(H):
    """Cyclic complex Jacobi method. Returns eigenvalues and columns."""
    n = len(H)
    A = [[complex(x) for x in r] for r in H]
    V = [[complex(i == j) for j in range(n)] for i in range(n)]
    for _ in range(60):
        off = sum(abs(A[i][j]) ** 2 for i in range(n) for j in range(n) if i != j)
        dia = sum(abs(A[i][i]) ** 2 for i in range(n))
        if off <= 1e-31 * (dia + off):
            break
        for i in range(n):
            for j in range(i + 1, n):
                z = A[i][j]
                if abs(z) < 1e-300:
                    continue
                ph = z / abs(z)
                th = 0.5 * math.atan2(2 * abs(z), (A[i][i] - A[j][j]).real)
                c, s = math.cos(th), math.sin(th)
                for M in (A, V):
                    for k in range(n):
                        x, y = M[k][i], M[k][j]
                        M[k][i] = c * x + s * ph.conjugate() * y
                        M[k][j] = -s * ph * x + c * y
                for k in range(n):
                    x, y = A[i][k], A[j][k]
                    A[i][k] = c * x + s * ph * y
                    A[j][k] = -s * ph.conjugate() * x + c * y
    return [A[i][i].real for i in range(n)], V


def fun(E, f):
    l, V = E
    n = len(l)
    d = [f(x) for x in l]
    return [[sum(V[i][k] * d[k] * V[j][k].conjugate() for k in range(n)) for j in range(n)] for i in range(n)]


def pos(s):
    return lambda x: x ** s if x > 1e-15 else 0.0


def double(X):
    n = len(X)
    Xs = adj(X)
    return [[0j] * n + list(X[i]) for i in range(n)] + [list(Xs[i]) + [0j] * n for i in range(n)]


def norm(X, p):
    l = [x for x in eigh(double(X))[0] if x > 0]
    m = max(l)
    return m * sum((x / m) ** p for x in l) ** (1 / p)


def norming(X, p):
    """J# for the norming functional J of X: the positive part of H(X)/|X| to the power p-1."""
    E = eigh(double(X))
    N = norm(X, p)
    return fun(E, lambda x: (x / N) ** (p - 1) if x > 1e-14 * N else 0.0)


def audit(seed, cases):
    rnd = random.Random(seed)
    worst = 0.0
    for it in range(cases):
        n = 2 + it % 2
        p = (4.0, 6.0, 20.0, 100.0, 400.0)[it % 5]
        q, e = p / (p - 1), 2 / (p - 1)
        g = (1 - 2 ** (1 - q)) / q

        def G():
            return [[complex(rnd.gauss(0, 1), rnd.gauss(0, 1)) for _ in range(n)] for _ in range(n)]

        T = [G(), G(), G()]
        mode = it % 4
        if mode == 1:
            z = 10 ** rnd.uniform(-4, 0)
            T = [T[0], lin((1, T[0]), (z, T[1])), lin((1, T[0]), (z, T[2]))]
        if mode >= 2 and n == 3:
            z = 10 ** rnd.uniform(-5, -0.5)
            t0 = 1 - rnd.uniform(0, 5) / p
            B = [[[0j if i != j else complex(-t0 if i == k else 1) for j in range(3)] for i in range(3)] for k in range(3)]
            T = [lin((1, B[k]), (z, T[k])) for k in range(3)]
        T = [lin((math.exp(rnd.gauss(0, 0.5)), M)) for M in T]
        N = [norm(M, p) for M in T]
        pairs = [(0, 1), (0, 2), (1, 2)]
        S = lin((1, T[0]), (1, T[1]), (1, T[2]))
        PS = {ij: lin((1, T[ij[0]]), (1, T[ij[1]])) for ij in pairs}
        L = sum(N) - norm(S, p)
        R = 2 * sum(N) - sum(norm(PS[ij], p) for ij in pairs)
        J = {ij: norming(PS[ij], p) for ij in pairs}
        EJ = {ij: eigh(J[ij]) for ij in pairs}
        a_ = {ij: fun(EJ[ij], pos(0.5)) for ij in pairs}
        aq = {ij: fun(EJ[ij], pos(q / 2)) for ij in pairs}
        tol = 2e-7
        tot = 0.0
        for U in range(3):
            i1, i2 = [ij for ij in pairs if U in ij]
            v1, v2 = sum(i1) - U, sum(i2) - U
            D2 = max(0.0, 2 - 2 * tr2(aq[i1], aq[i2]))
            D = math.sqrt(D2)
            f = 1 - D2 / 2
            tot += N[U] * D2
            s = eigh(lin((1, J[i1]), (1, J[i2])))[0]
            nm = sum(x ** q for x in s if x > 0) ** (1 / q)
            check("AUDIT", 2 - nm >= g * D2 - tol, "Lemma 3")
            a, b = a_[i1], a_[i2]
            h = lin((1, b), (-1, a))
            HY = lin((1 / N[v1], double(T[v1])))
            EH = eigh(HY)
            HP = fun(EH, lambda x: max(x, 0.0))
            HM = fun(EH, lambda x: max(-x, 0.0))
            d = max(0.0, 1 - tr2(J[i1], HP))
            a1 = fun(EJ[i1], pos((1 + e) / 2))
            check("AUDIT", 1 - tr2(a1, b) <= 0.5 * (1 + 1 / p) * D2 + tol, "(6)")
            check("AUDIT", abs(tr2(a1, h) - tr2(mul(a, HP), h)) <= math.sqrt(q * d) * D + 1e-5, "Lemma 5")
            kap, eta = min(1.0, 4 / math.sqrt(p)), math.sqrt(2 / p)
            Q = (1 + e / eta) ** 2 * math.exp(2 * eta)
            v = math.exp(-eta * (p - 1) / 2)
            c = lin((1, b), (-f, a))
            lhs = math.sqrt(max(0.0, tr2(mul(c, HM), c)))
            rhs = math.sqrt(max(0.0, 1 - f * f) + 1.5 * (Q - 1) * D2) + v * (2 * math.sqrt(d) + D / math.sqrt(p))
            check("AUDIT", lhs <= rhs + 1e-5, "Lemma 6")
            y, z = N[v1], N[v2]
            t = z / (y + z)
            w = eigh(lin((1 - t, a), (t, b)))[0]
            check("AUDIT", sum(x ** (2 * q) for x in w if x > 0) <= 1 - t * (1 - t) * D2 + tol, "Lemma 7")
            sg = 2 * kap + 1.5 * (1 + kap) * (Q - 1) + 2 * (1 + 1 / kap) * v * v / p + 2 / p
            K = 20 + (18 + q) / kap
            bound = 2 * y * z / (y + z) * D2 * (1 + 2 * sg) + 0.5 * N[U] * D2 * (kap + 1 / p) + 2 * K * R
            check("AUDIT", L <= bound + tol * sum(N), "Proposition 8")
        check("AUDIT", R >= g * tot - tol * sum(N), "(4)")
        U11 = (1 + 2 * sg) / (3 * g) + (kap + 1 / p) / (2 * g) + 2 * K
        check("AUDIT", L <= U11 * R + tol * sum(N), "(11)")
        check("AUDIT", L <= 2 * p * p / (p - 1) * R + tol * sum(N), "Proposition 9")
        if R > 1e-6 * sum(N):
            worst = max(worst, L / R / p)
    return worst


def audit_z3():
    om = cmath.exp(2j * math.pi / 3)
    for p in (1.05, 1.2, 1.4, 1.7):
        for u in (0.05, 0.3, 2 / 3):
            c, s = math.sqrt(1 - u), math.sqrt(u)
            X = []
            for k in range(3):
                v = (c, om ** k * s)
                X.append([[complex(x * y) for y in v] for x in v])
            N = [norm(M, p) for M in X]
            L = sum(N) - norm(lin((1, X[0]), (1, X[1]), (1, X[2])), p)
            R = 2 * sum(N) - sum(norm(lin((1, X[i]), (1, X[j])), p) for i, j in ((0, 1), (0, 2), (1, 2)))
            r = ratio_z3(Fr(u), Fr(p))
            check("AUDIT", abs(L / R - float(r.a)) < 1e-6, "matrix value of (12)")
            check("AUDIT", L <= 2 * p / (p - 1) * R, "Proposition 9 below 2")


def main():
    exact_certificates()
    exact_witness()
    interval_constants()
    worst = audit(20261227, 120)
    audit_z3()
    print("EXACT checks:    %d" % COUNT["EXACT"])
    print("INTERVAL checks: %d" % COUNT["INTERVAL"])
    print("AUDIT checks:    %d (floating point, not a proof)" % COUNT["AUDIT"])
    print("largest audited L/(pR): %.4f" % worst)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
