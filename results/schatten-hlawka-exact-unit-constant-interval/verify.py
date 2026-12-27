#!/usr/bin/env python3
"""Verifier for PROOF.md (Hlawka's inequality in S_p, 1.98 <= p <= 2.01).

Run:  python3 -IB verify.py      (standard library only, deterministic)
Part E: exact rational checks.  Part I: outward-rounded interval checks of every
numerical constant.  Part F: floating point audit on matrices (not a proof).
"""
import sys

if not __debug__ or sys.flags.optimize:
    sys.stderr.write("verify.py refuses to run under -O or -OO\n")
    raise SystemExit(2)

import cmath
import math
import random
from fractions import Fraction as Fr

COUNT = [0]


def check(cond, msg):
    COUNT[0] += 1
    if not cond:
        print("FAIL:", msg)
        raise SystemExit(1)


# ---------------------------------------------------------------- intervals
class I:
    """Closed interval with float endpoints, every operation rounded outward."""

    def __init__(self, lo, hi=None):
        if isinstance(lo, I):
            self.lo, self.hi = lo.lo, lo.hi
            return
        hi = lo if hi is None else hi
        self.lo, self.hi = I.down(lo), I.up(hi)

    @staticmethod
    def down(x):
        f = float(x)
        return f if Fr(f) <= Fr(x) else math.nextafter(f, -math.inf)

    @staticmethod
    def up(x):
        f = float(x)
        return f if Fr(f) >= Fr(x) else math.nextafter(f, math.inf)

    def __add__(s, o):
        o = I(o)
        return I(Fr(s.lo) + Fr(o.lo), Fr(s.hi) + Fr(o.hi))

    __radd__ = __add__

    def __neg__(s):
        return I(-s.hi, -s.lo)

    def __sub__(s, o):
        return s + (-I(o))

    def __rsub__(s, o):
        return I(o) - s

    def __mul__(s, o):
        o = I(o)
        v = [Fr(a) * Fr(b) for a in (s.lo, s.hi) for b in (o.lo, o.hi)]
        return I(min(v), max(v))

    __rmul__ = __mul__

    def __truediv__(s, o):
        o = I(o)
        check(o.lo > 0 or o.hi < 0, "interval division by zero")
        v = [Fr(a) / Fr(b) for a in (s.lo, s.hi) for b in (o.lo, o.hi)]
        return I(min(v), max(v))

    def __rtruediv__(s, o):
        return I(o) / s

    def _mono(s, f):
        a, b = f(s.lo), f(s.hi)
        return I(a - abs(a) * 1e-13 - 1e-300, b + abs(b) * 1e-13 + 1e-300)

    def sqrt(s):
        return s._mono(math.sqrt)

    def exp(s):
        return s._mono(math.exp)

    def log(s):
        return s._mono(math.log)


def lt(a, b, msg):
    a, b = I(a), I(b)
    check(a.hi < b.lo, "%s: [%r,%r] < [%r,%r]" % (msg, a.lo, a.hi, b.lo, b.hi))


def le(a, b, msg):
    a, b = I(a), I(b)
    check(a.hi <= b.lo, "%s: [%r,%r] <= [%r,%r]" % (msg, a.lo, a.hi, b.lo, b.hi))


# ------------------------------------------------------------ polynomials
def padd(*ps):
    n = max(map(len, ps))
    return [sum(Fr(p[i]) if i < len(p) else Fr(0) for p in ps) for i in range(n)]


def pmul(p, q):
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += Fr(a) * Fr(b)
    return r


def pscale(c, p):
    return [Fr(c) * Fr(a) for a in p]


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def part_exact():
    # Lemma 1: identities in the free symbols x^, y^ (coefficients rational in a, b)
    for a, b in [(1, 1), (1, 2), (3, 7), (Fr(1, 9), 5), (Fr(2, 3), Fr(5, 4))]:
        a, b = Fr(a), Fr(b)
        r = (b - a) / (a + b)
        check(0 <= r < 1 and 1 - r == 2 * a / (a + b), "r")
        s, d, tgt = (a / 2, b / 2), (Fr(1), Fr(-1)), (a / 2, -b / 2)
        for k in (0, 1):
            check(tgt[k] == -r * s[k] + a * b / (a + b) * d[k], "Lemma 1 decomposition")
            check(tgt[k] == r * -s[k] + (1 - r) * b * d[k] / 2, "Lemma 1 convex combination")
    # A = z + s, -w = A + s, z + x, z + y in the free symbols x, y, z
    x, y, z = (Fr(1), 0, 0), (0, Fr(1), 0), (0, 0, Fr(1))
    lin = lambda *t: tuple(sum(Fr(c) * v[i] for c, v in t) for i in range(3))
    w = lin((-1, x), (-1, y), (-1, z))
    A, s, h = lin((Fr(1, 2), z), (-Fr(1, 2), w)), lin((Fr(1, 2), x), (Fr(1, 2), y)), lin((Fr(1, 2), x), (-Fr(1, 2), y))
    check(lin((1, A), (-1, s)) == z and lin((1, A), (1, s)) == lin((-1, w)), "A -+ s")
    check(lin((1, A), (1, h)) == lin((1, z), (1, x)) and lin((1, A), (-1, h)) == lin((1, z), (1, y)), "A +- (x-y)/2")
    # exponents, strip parameters, AM-GM weights
    for p in [Fr(198, 100), Fr(199, 100), Fr(1999, 1000), Fr(2005, 1000), Fr(201, 100)]:
        q = p / (p - 1)
        al = abs(1 - 2 / p)
        p0, om = (Fr(1), al) if p < 2 else (Fr(4), 2 * al)
        ka = 1 / p0 - Fr(1, 2)
        check(1 / p == (1 - om) / 2 + om / p0, "omega")
        check(1 + 2 * ka * om == 2 / p and 1 - 2 * ka * om == 2 / q, "families hit p and q at omega")
        check({1 / p, 1 / q} == {(1 + al) / 2, (1 - al) / 2}, "1/p, 1/q")
        check((1 + 2 * ka) * p0 == 2, "far norm of a family is 1")
        check(al <= Fr(102, 10000) and om <= Fr(102, 10000) and (1 - 2 * al) / 2 >= Fr(4898, 10000), "(1)")
        check(al * 2 + (1 - al) == 1 + al, "AM-GM exponent of s")
    check(1 - Fr(1, 2) * 2 == 0 and Fr(4, 3) * Fr(3, 2) == 2, "dual far exponents")
    # Poisson moments at omega from 1, sigma, tau^2 - sigma^2
    for om in (Fr(1, 100), Fr(102, 10000)):
        check(-om**2 + om == om * (1 - om) and (1 - om) + om * (1 - om) == (1 - om) * (1 + om), "moments")
    # Lemma 6, p0 = 1: coefficients 1/2(7/2 r + 2 r^2) + r + r^2 <= 3r + 3r^2
    tot = padd(pscale(Fr(1, 2), padd([0, 1, 1], [0, Fr(5, 2), 1])), [0, 1, 1])
    check(tot == [0, Fr(11, 4), 2], "p0=1 coefficients")
    check(all(c <= g for c, g in zip(tot, [0, 3, 3])), "p0=1 Gamma")
    check(Fr(1, 2) + Fr(1, 4) <= Fr(5, 4) and Fr(1, 2) + Fr(1, 4) + Fr(1, 2) == Fr(5, 4), "5/4")
    # Lemma 6, p0 = 4: coefficients
    c2 = Fr(3, 2)
    quart = padd([0, 4 * Fr(105, 100)], [0, 0, 4 * c2], [0, 0, 2 * c2], [0, 0, 0, 2 * 2 * 2 * c2], [0, 0, 0, 0, 4 * c2])
    check(quart == [0, Fr(42, 10), 9, 12, 6], "p0=4 quartic coefficients")
    check(all(Fr(c) / 4 <= g for c, g in zip(quart, [0, 3, 3, 3, 3])), "p0=4 Gamma")
    check(1 - 4 * Fr(12247, 10000) * Fr(2247, 10000) < 0 and Fr(12247, 10000)**2 < Fr(3, 2), "1+x <= sqrt(3/2)(1+x^2)")
    # 3/4(1-y^2)^2 - (3+y^4)/4 + y = (y/2)(y-1)^2(y+2)
    lhs = padd(pscale(Fr(3, 4), pmul([1, 0, -1], [1, 0, -1])), pscale(-Fr(1, 4), [3, 0, 0, 0, 1]), [0, 1])
    rhs = pmul([0, Fr(1, 2)], pmul(pmul([-1, 1], [-1, 1]), [2, 1]))
    check(trim(lhs) == trim(rhs), "(y-1)^2(y+2)")
    lhs = padd(pscale(Fr(9, 10), pmul([1, 0, 1], [1, 0, 1])), pscale(-Fr(1, 4), [3, 0, 0, 0, 1]), [0, -1])
    check(trim(lhs) == [Fr(15, 100), -1, Fr(18, 10), 0, Fr(65, 100)] and 1 - 4 * Fr(18, 10) * Fr(15, 100) < 0, "opposite signs")
    check(Fr(3, 4) + Fr(1, 4) <= 1 and Fr(695, 1000) + Fr(1, 4) <= 1, "same sign |E|")
    check(Fr(9, 10) + Fr(1, 8) <= Fr(105, 100), "opposite sign |E|")
    check(Fr(278, 100) / 4 == Fr(695, 1000) and 1 / Fr(36, 100) <= Fr(278, 100), "(3) constants")
    # d/dg (1+g^2/6)exp(-g/2) = -(1/12)(g^2-4g+6)exp(-g/2)
    check(padd([0, Fr(1, 3)], pscale(-Fr(1, 2), [1, 0, Fr(1, 6)])) == pscale(-Fr(1, 12), [6, -4, 1]) and 16 - 24 < 0, "decreasing")
    # identity Sg*H = P + Eo of Remark 2, on integer data
    rnd = random.Random(5)
    for _ in range(50):
        a = [Fr(rnd.randint(-9, 9)) for _ in range(4)]
        b = [Fr(rnd.randint(-9, 9)) for _ in range(3)]
        P = (a[0]+a[1]-b[0])*(a[2]+a[3]-b[0]) + (a[0]+a[2]-b[1])*(a[1]+a[3]-b[1]) + (a[0]+a[3]-b[2])*(a[1]+a[2]-b[2])
        check(sum(a)*(sum(a)-sum(b)) == P + sum(t*t for t in a) - sum(t*t for t in b), "Remark 2 identity")


def part_interval():
    al = I(0, Fr(102, 10000))
    om = I(0, Fr(102, 10000))
    m = (1 - 2 * al) / 2
    # Lemma 6
    g = I(2)
    lt(Fr(6, 10), I(-Fr(1, 2)).exp(), "g<=1")
    lt(Fr(6, 10), (1 + g * g / 6) * (-g / 2).exp(), "1<=g<=2")
    lt(Fr(6, 10), ((g / 2).exp() - (-3 * g / 2).exp()) / (2 * g), "g>=2")
    lt((2 * I(Fr(3, 2)).sqrt()).sqrt(), Fr(16, 10), "|D|_4 constant")
    lt(2 * I(2).sqrt(), 3, "|D|_1 constant")
    r = I(Fr(5, 8))
    lt(3 * (r + r * r + r * r * r + r * r * r * r), 5, "Gamma(5/8)")
    # Lemma 8
    lt(2 / m * (Fr(3, 4) + 12 * om), Fr(36, 10), "Lemma 8, first case")
    lt(I(2).sqrt() / 2, Fr(7075, 10000), "sqrt(2)/2")
    lt(Fr(35, 100), I(Fr(1, 4)) / Fr(7075, 10000), "0.35")
    lt(66, (1 / (12 * I(Fr(102, 10000)))) * (1 / (12 * I(Fr(102, 10000)))), "66")
    lt(1, 34 * (m / 2) * Fr(1225, 10000), "Lemma 8, second case")
    # 6.1
    lt(Fr(174, 100), (Fr(7, 4) + I(3).sqrt()) / 2, "1.74")
    lt(I(1) / Fr(14, 10) + 2 * om, Fr(75, 100), "0.75")
    # 6.2
    K0 = I(Fr(14, 10))
    le(1 + 1 / K0, Fr(172, 100), "n <= 1.72K")
    rho = I(Fr(138, 10))
    lt(8 * I(Fr(172, 100)), rho, "rho <= 13.8K")
    lt(34 * rho * rho * rho, 89400, "89400")
    lt((2 * I(89400) + 1 / (K0 * K0 * K0)) / 180000, 1, "2 lambda(...) <= 1")
    E = 2 * om / (1 - om)
    lt(E, Fr(207, 10000), "E")
    lam = 1 / (180000 * K0 * K0 * K0)
    lt(3 * E, 1, "R^(2 omega)/K decreasing")
    expo = I(E.hi) * (720000 * K0 * K0 * K0).log() - K0.log()
    lt(expo, -Fr(363, 10000), "exponent at K=1.4")
    left = expo.exp() + 80 * om * lam
    lt(left, Fr(965, 1000), "left side of (11)")
    lt(Fr(979, 1000), (1 - I(0, lam.hi)) * (1 - 2 * al), "right side of (11)")
    # 6.3
    lt(Fr(1959, 1000), 4 * m, "4m")
    lt(om / 2, Fr(51, 10000) + Fr(1, 10**9), "omega/2")
    two = 2 * om
    r2 = I(2).sqrt()

    def rhs13(K, V):
        K, V = I(K), I(V)
        t = K - 1 + V / 2
        return (t * t + (2 * K + V) * V / Fr(1959, 1000)).sqrt() + Fr(51, 10000) * (2 * K + V)

    lt(Fr(414, 1000), r2 - 1, "sigma > 0.414")
    lt(Fr(15, 100), 1 - (2 * r2 - 2) - two, "(i)")
    lt(Fr(15, 100), 3 - 2 * r2 - two, "(i), K<1")
    lt(rhs13(Fr(14, 10), Fr(4, 100)), Fr(4987, 10000), "(ii) contradiction")
    lt(Fr(1, 2) * (1 / (1 - 2 * al) - 1), Fr(105, 10000), "(ii) loss")
    lt(0, Fr(4, 100) - Fr(105, 10000) - two, "(ii)")
    lt(0, Fr(1, 2) * (1 - 1 / ((1 - 2 * al) * Fr(115, 100))) - two, "(iii)")
    lt(rhs13(Fr(115, 100), Fr(5, 100)), Fr(314, 1000), "(iv) contradiction")
    lt(0, Fr(5, 100) - 2 * al - two, "(iv)")
    lt(rhs13(1, Fr(1, 10)), Fr(343, 1000), "(v) contradiction")
    k = I(Fr(8, 10))
    lt(Fr(62, 100), k / (k * k + 1).sqrt(), "(v) ratio")
    lt(0, Fr(62, 1000) - 2 * al - two, "(v), K>=0.8")
    lt(0, Fr(36, 100) - 2 * al - two, "(v), K<0.8")


# ------------------------------------------------------------ matrices
def eye(n):
    return [[complex(i == j) for j in range(n)] for i in range(n)]


def mm(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(r, c)) for c in Bt] for r in A]


def ct(A):
    return [[z.conjugate() for z in c] for c in zip(*A)]


def lc(*t):
    n, k = len(t[0][1]), len(t[0][1][0])
    return [[sum(c * M[i][j] for c, M in t) for j in range(k)] for i in range(n)]


def eigh(A):
    """Cyclic Jacobi for a complex Hermitian matrix: A = Q diag(w) Q*."""
    n = len(A)
    A = [list(map(complex, r)) for r in A]
    Q = eye(n)
    tot = sum(abs(z) ** 2 for r in A for z in r)
    for _ in range(60):
        off = sum(abs(A[i][j]) ** 2 for i in range(n) for j in range(n) if i != j)
        if off <= 1e-31 * tot:
            break
        for i in range(n - 1):
            for j in range(i + 1, n):
                g = A[i][j]
                if abs(g) == 0:
                    continue
                ph = g / abs(g)
                th = (A[j][j].real - A[i][i].real) / (2 * abs(g))
                t = (1 if th >= 0 else -1) / (abs(th) + math.hypot(1, th))
                c = 1 / math.hypot(1, t)
                s = t * c
                for M in (A, Q):
                    for r in M:
                        x, y = r[i], r[j]
                        r[i], r[j] = c * x - s * ph.conjugate() * y, s * ph * x + c * y
                Ai, Aj = A[i], A[j]
                A[i] = [c * x - s * ph * y for x, y in zip(Ai, Aj)]
                A[j] = [s * ph.conjugate() * x + c * y for x, y in zip(Ai, Aj)]
    return [A[i][i].real for i in range(n)], Q


def fun(A, f):
    w, Q = eigh(A)
    n = len(w)
    fw = [f(t) for t in w]
    return [[sum(Q[i][k] * fw[k] * Q[j][k].conjugate() for k in range(n)) for j in range(n)] for i in range(n)]


def power(z):
    return lambda t: 0j if t == 0 else (1 if t > 0 else -1) * cmath.exp(z * math.log(abs(t)))


def hs(A):
    return math.sqrt(sum(abs(z) ** 2 for r in A for z in r))


def nh(A, p):
    return sum(abs(t) ** p for t in eigh(A)[0]) ** (1 / p)


def ng(X, p):
    """Schatten norm of a general square matrix."""
    if p == 4:
        return math.sqrt(hs(mm(ct(X), X)))
    n = len(X)
    B = [[0j] * n + X[i] for i in range(n)] + [ct(X)[i] + [0j] * n for i in range(n)]
    return nh(B, p) / 2 ** (1 / p)


def tilde(v, p):
    c = nh(v, p)
    return fun(v, lambda t: power(p / 2)(t / c))


def rherm(rnd, n, kind):
    if kind == 1:
        v = [complex(rnd.gauss(0, 1), rnd.gauss(0, 1)) for _ in range(n)]
        return [[a * b.conjugate() for b in v] for a in v]
    M = [[complex(rnd.gauss(0, 1), rnd.gauss(0, 1)) for _ in range(n)] for _ in range(n)]
    M = lc((0.5, M), (0.5, ct(M)))
    if kind == 2:
        sc = [math.exp(1.5 * rnd.gauss(0, 1)) for _ in range(n)]
        M = [[sc[i] * M[i][j] * sc[j] for j in range(n)] for i in range(n)]
    return M


def hl(x, y, z, p, nrm=nh):
    w = lc((-1, x), (-1, y), (-1, z))
    return sum(nrm(t, p) for t in (x, y, z, w)) - sum(nrm(lc((1, s), (1, t)), p) for s, t in ((x, y), (x, z), (y, z)))


def part_float():
    rnd = random.Random(20261227)
    # Poisson kernel moments
    for om in (0.0099, 0.0102):
        h, N = 0.0005, 24000
        m0 = m1 = a0 = 0.0
        for k in range(-N, N + 1):
            t = k * h
            ch = math.cosh(math.pi * t)
            P0 = math.sin(math.pi * om) / (2 * (ch - math.cos(math.pi * om)))
            P1 = math.sin(math.pi * om) / (2 * (ch + math.cos(math.pi * om)))
            a0 += h * P1
            m0 += h * P0 * t * t
            m1 += h * P1 * t * t
        check(abs(a0 - om) < 1e-7 and abs(m0 + m1 - om + om * om) < 1e-6, "Poisson moments")
    worst = dict(near=0.0, far1=0.0, far4=0.0, half=0.0, lem2=9.0)
    for it in range(1500):
        n = rnd.choice((2, 2, 3))
        u = rherm(rnd, n, rnd.randrange(3))
        u = lc((1 / hs(u), u))
        v = lc((1, u), (10 ** rnd.uniform(-3, 1), rherm(rnd, n, rnd.randrange(3))))
        v = lc((1 / hs(v), v))
        d = hs(lc((1, u), (-1, v)))
        if d < 1e-4:
            continue
        tau = rnd.gauss(0, 1) * 10 ** rnd.uniform(-2, 0.7)
        T = 1 + tau * tau
        z = 1 + 1j * tau
        worst["near"] = max(worst["near"], hs(lc((1, fun(u, power(z))), (-1, fun(v, power(z))))) ** 2 / (T * d * d))
        be = 10 ** rnd.uniform(-2, 1) * cmath.exp(1j * rnd.uniform(0, 7))
        r = abs(be)
        G = 3 * (r + r**2 + r**3 + r**4)
        for p0, z, key in ((1, 2 + 1j * tau, "far1"), (4, 0.5 - 0.5j * tau, "far4")):
            X, Y = fun(u, power(z)), fun(v, power(z))
            worst[key] = max(worst[key], (ng(lc((1 - be, Y), (be, X)), p0) - 1) / (T * d * d * G))
            worst["half"] = max(worst["half"], ng(lc((1, X), (-1, Y)), p0) / (3 * T * math.sqrt(d)))
        p = rnd.choice((1.98, 1.99, 2.005, 2.01))
        al, q = abs(1 - 2 / p), p / (p - 1)
        t = mm(fun(u, power(2 / p)), fun(v, power(2 / q)))
        worst["lem2"] = min(worst["lem2"], (1 - sum(t[i][i].real for i in range(n))) / (d * d) / ((1 - 2 * al) / 2))
    check(worst["near"] <= 1 + 1e-7, "Lemma 5")
    check(max(worst["far1"], worst["far4"]) <= 1, "Lemma 6")
    check(worst["half"] <= 1, "Lemma 6, |X-Y|")
    check(worst["lem2"] >= 1 - 1e-7, "Lemma 2")
    mn = 9.0
    r8 = 0.0
    for it in range(900):
        n = rnd.choice((2, 2, 3))
        p = rnd.choice((1.98, 1.99, 2.005, 2.01))
        al = abs(1 - 2 / p)
        om = al if p < 2 else 2 * al
        m = (1 - 2 * al) / 2
        x = rherm(rnd, n, rnd.randrange(3))
        y = lc((rnd.gauss(0, 1.5), x), (10 ** rnd.uniform(-2.5, 1), rherm(rnd, n, rnd.randrange(3))))
        z = lc((rnd.gauss(0, 4), y), (10 ** rnd.uniform(-2.5, 1), rherm(rnd, n, rnd.randrange(3))))
        L = sorted((x, y, z, lc((-1, x), (-1, y), (-1, z))), key=lambda M: nh(M, p))
        x, y, z, w = L
        a, b, Nz, Nw = (nh(M, p) for M in L)
        S0 = a + b + Nz + Nw
        H = hl(x, y, z, p)
        check(H >= -1e-11 * S0, "inequality (H)")
        A, s, d = lc((0.5, z), (-0.5, w)), lc((0.5, x), (0.5, y)), lc((1 / a, x), (-1 / b, y))
        nA = nh(A, p)
        Vf = lambda M: nh(lc((1, A), (1, M)), p) + nh(lc((1, A), (-1, M)), p) - 2 * nA
        V, sig = Vf(s), nh(s, p)
        T = (a + b) / (2 * a) * (a + b - 2 * sig)
        Dl = hs(lc((1, tilde(x, p)), (-1, tilde(y, p))))
        br = V + T - Vf(lc((b / 2, d)))
        check(H - 2 * a / (a + b) * br >= -1e-11 * S0, "Lemma 1")
        check(br >= -1e-9 * S0, "inequality (2)")
        check(T >= m / 2 * b * Dl**2 - 1e-9 * S0, "Corollary 3")
        g = abs(Nz - Nw) / 2
        check(sig <= math.sqrt(g * g + (Nz + Nw) * V / (4 * m)) + om * (Nz + Nw) / 2 + 1e-7 * S0, "Lemma 7")
        if sig > 1e-3 * b and V > 1e-9 * S0:
            rho = Nz / sig
            r8 = max(r8, (sig - g) / (34 * rho**3 * V))
        if b * Dl**2 > 1e-6 * S0:
            mn = min(mn, br / (b * Dl**2))
    check(r8 <= 1, "Lemma 8")
    # negative control: threefold symmetric rank-one triple at p = 1.3 violates (H) after a sign change
    c, s = math.sqrt(1 / 3), math.sqrt(2 / 3)
    X = []
    for k in range(3):
        v = (c, s * cmath.exp(2j * math.pi * k / 3))
        X.append([[complex(i * j) for j in v] for i in v])
    check(hl(*X, 1.3, ng) < -1e-3, "negative control p=1.3")
    check(hl(*X, 1.98, ng) > 1e-3, "same triple at p=1.98")
    return worst, mn, r8


def main():
    part_exact()
    print("exact part: ok")
    part_interval()
    print("interval part: ok")
    w, mn, r8 = part_float()
    print("float audit: ok; ratios to the proved bounds:",
          ", ".join("%s=%.4f" % (k, v) for k, v in w.items()),
          "lemma8=%.4f, min bracket/(b Delta^2)=%.4f" % (r8, mn))
    print("ALL %d CHECKS PASSED" % COUNT[0])


if __name__ == "__main__":
    main()
