#!/usr/bin/env python3
"""Checks for PROOF.md (MI-20, subquadratic Lee constants). Standard library only.

EXACT  : rational or interval arithmetic, rigorous.
SANITY : floating point stress tests of inequalities that PROOF.md proves on paper.
Run: python3 -IB verify.py     (python3 -O and -OO are refused with exit code 2)
"""
import sys

if sys.flags.optimize:
    sys.stderr.write("verify.py refuses to run with -O or -OO\n")
    sys.exit(2)

import math
import random
from fractions import Fraction as Fr

NCHECK = 0


def need(cond, msg):
    global NCHECK
    NCHECK += 1
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


# ---------------------------------------------------------------- intervals
BITS = 160
ONE = 1 << BITS


def down(x):
    return Fr((x.numerator * ONE) // x.denominator, ONE)


def up(x):
    return Fr(-((-x.numerator * ONE) // x.denominator), ONE)


class I:
    """Closed interval with dyadic endpoints, outward rounded."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=None):
        b = a if b is None else b
        self.a, self.b = down(Fr(a)), up(Fr(b))

    def __add__(s, o):
        o = iv(o)
        return I(s.a + o.a, s.b + o.b)
    __radd__ = __add__

    def __neg__(s):
        return I(-s.b, -s.a)

    def __sub__(s, o):
        return s + (-iv(o))

    def __rsub__(s, o):
        return iv(o) - s

    def __mul__(s, o):
        o = iv(o)
        c = (s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b)
        return I(min(c), max(c))
    __rmul__ = __mul__

    def __truediv__(s, o):
        o = iv(o)
        if o.a <= 0 <= o.b:
            raise ZeroDivisionError
        return s * I(1 / o.b, 1 / o.a)

    def __rtruediv__(s, o):
        return iv(o) / s


def iv(x):
    return x if isinstance(x, I) else I(x)


def _exp_pt(x):
    k = 0
    while abs(x) > Fr(1, 4):
        x /= 2
        k += 1
    X, s, t = I(x), I(1), I(1)
    for n in range(1, 45):
        t = t * X / n
        s = s + t
    s = s + I(-Fr(1, 1 << 150), Fr(1, 1 << 150))   # tail < 2 * (1/4)^45 / 45!
    for _ in range(k):
        s = s * s
    return s


def iexp(x):
    x = iv(x)
    return I(_exp_pt(x.a).a, _exp_pt(x.b).b)


def _atanh_series(z):
    Z, s = I(z), I(0)
    t, z2 = Z, Z * Z
    for n in range(60):
        s = s + t / (2 * n + 1)
        t = t * z2
    e = Fr(1, 1 << 150)                              # tail < (1/3)^121
    return s + I(-e, e)


LOG2 = 2 * _atanh_series(Fr(1, 3))


def _log_pt(x):
    k = 0
    while x > Fr(3, 2):
        x /= 2
        k += 1
    while x < Fr(3, 4):
        x *= 2
        k -= 1
    return 2 * _atanh_series((x - 1) / (x + 1)) + k * LOG2


def ilog(x):
    x = iv(x)
    if x.a <= 0:
        raise ValueError("log of nonpositive interval")
    return I(_log_pt(x.a).a, _log_pt(x.b).b)


def ipow(x, y):
    return iexp(iv(y) * ilog(x))


def dec(x, n):
    """decimal string of a Fraction rounded toward minus infinity"""
    v = (x.numerator * 10 ** n) // x.denominator
    s = "-" if v < 0 else ""
    v = abs(v)
    return "%s%d.%0*d" % (s, v // 10 ** n, n, v % 10 ** n)


# ---------------------------------------------------------------- exact matrices
def mm(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(r, c)) for c in Bt] for r in A]


def tp(A):
    return [list(r) for r in zip(*A)]


def msub(A, B, c=1):
    return [[a - c * b for a, b in zip(r, s)] for r, s in zip(A, B)]


def eye(n):
    return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]


def inv(A):
    n = len(A)
    M = [list(r) + e for r, e in zip(A, eye(n))]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i] != 0)
        M[i], M[p] = M[p], M[i]
        d = M[i][i]
        M[i] = [x / d for x in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                f = M[r][i]
                M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return [r[n:] for r in M]


def is_psd(A, strict=False):
    """exact test by symmetric elimination"""
    A = [list(r) for r in A]
    n = len(A)
    for i in range(n):
        for j in range(n):
            if A[i][j] != A[j][i]:
                return False
    for i in range(n):
        d = A[i][i]
        if d < 0 or (strict and d == 0):
            return False
        if d == 0:
            if any(A[i][j] != 0 for j in range(i, n)):
                return False
            continue
        for r in range(i + 1, n):
            f = A[r][i] / d
            if f:
                for c in range(i, n):
                    A[r][c] -= f * A[i][c]
    return True


# ---------------------------------------------------------------- certificate data
# rho = diag(d), X_1..X_{m-1} listed, X_m = rho - sum; common factor 10^-12.
# A_k are integer antisymmetric test matrices with common factor 10^-4.
CERT = {
 2: {'d': [899373396007, 94302116080, 3978406104, 1993266398, 168661858, 93582589, 56270642, 34300321],
     'X': [[[449686655754, -141771798413, 6541936241, 2572, -400050506, -71, -40, -3],
     [-141771798413, 47151063032, 1642, -1528227302, -67, 4641668, 55892116, -83], [6541936241,
     1642, 1989205619, -1289311530, -80, -82952226, 47154332, -43], [2572, -1528227302, -1289311530,
     996631918, 74796617, 33, 132, 27806945], [-400050506, -67, -80, 74796617, 84330985, -60449884,
     -2735465, 31], [-71, 4641668, -82952226, 33, -60449884, 46791266, 26, 50], [-40, 55892116,
     47154332, 132, -2735465, 26, 28135444, 21463827], [-3, -83, -43, 27806945, 31, 50, 21463827,
     17150085]]],   'A': [[[0, -6274, 4596, -3397, -4464, 3002, 2780, 2025], [6274, 0, 12206,
     -10865, -13352, 9056, 8894, 6474], [-4596, -12206, 0, -1903, 12342, -10228, 1623, 1062], [3397,
     10865, 1903, 0, -1122, 843, 14501, 11961], [4464, 13352, -12342, 1122, 0, -2334, -980, -601],
     [-3002, -9056, 10228, -843, 2334, 0, 727, 462], [-2780, -8894, -1623, -14501, 980, -727, 0,
     2118], [-2025, -6474, -1062, -11961, 601, -462, -2118, 0]], [[0, 6274, -4596, -3397, 4464,
     3002, 2779, -2025], [-6274, 0, 12206, 10865, -13352, -9056, -8894, 6474], [4596, -12206, 0,
     1903, 12344, 10226, -1624, 1061], [3397, -10865, -1903, 0, 1119, 847, 14503, -11959], [-4464,
     13352, -12344, -1119, 0, 2337, 998, -573], [-3002, 9056, -10226, -847, -2337, 0, 705, -497],
     [-2779, 8894, 1624, -14503, -998, -705, 0, -2121], [2025, -6474, -1061, 11959, 573, 497, 2121,
     0]]]},
 3: {'d': [873970079130, 63887984209, 61314619278, 827317382],   'X': [[[291280074416, 76642539721,
     -78720187817, -992481812], [76642539721, 20330946865, -20713126986, -96668692], [-78720187817,
     -20713126986, 21274644802, 268224385], [-992481812, -96668692, 268224385, 167858500]],
     [[292262274022, -107590066845, -25964070724, 1393237860], [-107590066845, 40258918721,
     9558124069, 138998996], [-25964070724, 9558124069, 2306625500, -123772307], [1393237860,
     138998996, -123772307, 658531928]]],   'A': [[[0, 5005, -7220, -5004], [-5005, 0, 3478, 21731],
     [7220, -3478, 0, 3480], [5004, -21731, -3480, 0]], [[0, -8152, -2763, 8151], [8152, 0, -1863,
     21733], [2763, 1863, 0, -1863], [-8151, -21733, 1863, 0]], [[0, 1868, 8555, -1688], [-1868, 0,
     -1500, 21066], [-8555, 1500, 0, -1800], [1688, -21066, 1800, 0]]]}}


def check_identities():
    pts = [Fr(k, 7) for k in range(1, 9)]
    for x in pts:
        for y in pts:
            need((x + y) / 2 - 2 * x * y / (x + y) == (x - y) ** 2 / (2 * (x + y)), "kernel identity")
            lhs = (x - y) ** 2 * (x + y) / (16 * x * y) - (x - y) ** 4 / (16 * x * y * (x + y))
            need(lhs == (x - y) ** 2 / (4 * (x + y)), "lower expansion identity")
    # p = 2 extremal data as rational functions of s = sqrt(m) (degree < 12 after clearing)
    for k in range(2, 30):
        s = Fr(k, 3) + 1
        m, lam = s * s, s + 1
        al, be = 1 + (m - 1) / lam, 1 - 1 / lam
        need(al == s and be == s / (s + 1) and al / be == 1 + s, "alpha, beta")
        t2 = (s - 1) / (s + 1)                         # (o/d)^2
        d2 = 1 / (1 + t2)
        # sqrt(m-1)*d*o = d2*sqrt((m-1)*t2) and (m-1)*t2 = (s-1)^2
        need((m - 1) * t2 == (s - 1) ** 2, "o/d")
        need(d2 + d2 * (s - 1) == (1 + s) / 2, "value of c_2(m)^2")
        need((m - 1) / t2 == lam ** 2, "lambda")
        x = 1 + s
        need(1 / (2 * x) + 1 / (2 * (x + m - 1)) == x / (x * x + m - 1), "criticality at p=2")
        need(x * x + m - 1 == 2 * s * (1 + s) and x * x / (x * x + m - 1) == (1 + s) / (2 * s), "slope data")
        need(x * (x + m - 1) / (x * x + m - 1) == (1 + s) / 2, "h_2 value")
    # exponent bookkeeping, e = p - 1
    for k in range(1, 40):
        e = Fr(k, 41)
        p, q = 1 + e, (1 + e) / (1 - e)
        r, u = e * q, e / (1 + e)
        need(q == p / (2 - p) and q - r == p and q - 1 == e + r and r / q == e, "Theorem B exponents")
        need(1 / p == Fr(1, 2) + 1 / (2 * q) and 1 / q == 1 - 2 * u and 1 + 1 / q == 2 / p, "Holder exponents")
        need((1 - e) / p == 1 / q and 2 * e / p + 2 / p == 2, "Theorem D exponents")
        c = e / (2 * p - 1)
        need(c * p / 2 == e / 2 - c * e / 2, "balanced cut in Theorem C")
    print("EXACT  algebraic identities: ok")


def check_certificates():
    LIM = {2: (Fr(22588, 100000), Fr(2200, 10000)), 3: (Fr(3824, 10000), Fr(3815, 10000))}
    for m in (2, 3):
        c = CERT[m]
        d = c["d"]
        n = len(d)
        X = [[list(map(Fr, r)) for r in x] for x in c["X"]]
        last = [[Fr(d[i]) if i == j else Fr(0) for j in range(n)] for i in range(n)]
        for x in X:
            last = msub(last, x)
        X.append(last)
        for x in X:
            need(is_psd(x, True), "certificate X_k positive definite")
        s = [ilog(v) for v in d]                       # common shift cancels in differences
        tot = I(0)
        for x, a in zip(X, c["A"]):
            need(all(a[i][j] == -a[j][i] for i in range(n) for j in range(n)), "A antisymmetric")
            A = [[Fr(v, 10 ** 4) for v in r] for r in a]
            for i in range(n):
                for j in range(i + 1, n):
                    tot = tot + (s[i] - s[j]) * (x[i][j] * A[i][j])   # both (i,j) and (j,i), times 1/2
            XA = mm(x, tp(A))
            tot = tot - sum(XA[i][j] * A[j][i] for i in range(n) for j in range(n)) / 2
        val = tot / sum(d)
        lo, r1 = LIM[m]
        need(val.a > lo, "kappa certificate")
        # rank-one second-order constant: sup_y (1/2) a e^y y^2/(e^y+a)^2 < r1, a = m-1
        a = m - 1
        stack, boxes = [(Fr(0), Fr(24))], 0
        while stack:
            y0, y1 = stack.pop()
            boxes += 1
            E0, E1 = iexp(y0), iexp(y1)
            # e^y/(e^y+a)^2 = 1/(e^y + 2a + a^2 e^-y); denominator bounded below termwise
            den = E0.a + 2 * a + a * a / E1.b
            if Fr(a) * y1 * y1 / (2 * den) < r1:
                continue
            need(boxes < 20000, "branch and bound budget")
            ym = (y0 + y1) / 2
            stack += [(y0, ym), (ym, y1)]
        need((I(a) * 24 * 24 * iexp(-24) / 2).b < r1, "tail y >= 24")   # y^2 e^-y decreasing for y >= 2
        need(lo > r1, "higher rank beats rank one at second order")
        print("EXACT  kappa(%d) > %s  (order %d certificate); rank-one value < %s" % (m, dec(lo, 5), n, dec(r1, 4)))


def check_constants():
    e2 = iexp(2)
    need((4 / e2 * Fr(25, 16)).b < 1, "negative tail constant")
    L0 = ilog(2) + 3
    need((2 / L0 + Fr(3, 10)).b < 1, "moment exponent at most 1")
    e = Fr(1, 5)
    need(e * (1 + e) / (1 - e) == Fr(3, 10) and (1 + e) / (1 - e) == Fr(3, 2), "eps = 1/5 data")
    e = Fr(6, 25)
    r = e * (1 + e) / (1 - e)
    need(r < Fr(2, 5), "r at p = 31/25")
    r = Fr(2, 5)
    for j in range(2, 40):
        need(r ** (2 * j - 2) + j * r ** (2 * j - 3) + r ** (2 * j - 1) / (2 * (2 * j + 1)) <= 1, "cosh comparison")
    # for j >= 3 the bracket is at most (j+1) r^(2j-3) + r^5 <= 1, decreasing in j
    need(4 * r ** 3 + r ** 5 < 1 and Fr(5, 4) * r * r < 1, "cosh comparison, all j")
    # Corollary constants
    inv_L2 = 1 / (L0 * L0)
    need((inv_L2 * Fr(1, 1)).b < Fr(1, 13), "1/L^2")
    # eps0 = b/(5 L^2), b <= l/2, l/L^2 <= 1/12 (max of l/(l+3)^2 at l=3)
    eps_max = Fr(1, 120)
    need(eps_max < Fr(1, 5), "eps0 range")
    e15 = iexp(Fr(3, 20)).b
    P = Fr(5, 8) * (e15 + Fr(1, 13))
    gain = (1 / (1 + eps_max) - P / 5) / 5
    need(gain > Fr(1, 7), "gain constant 1/7")
    print("EXACT  numerical constants of Theorems B and its corollary: ok")


def logD_low(p, a, x):
    """interval value of log F_{p,1+a}(x)"""
    q = p / (2 - p)
    lx = ilog(x)
    xq, xp = iexp(q * lx), iexp(p * lx)
    return ilog(iv(x) + a) / 2 + ilog(xq + a) / (2 * q) - ilog(xp + a) / p


def check_large_m():
    p = Fr(3, 2)
    e = p - 1
    print("EXACT  p = 3/2, enclosure of C_p(m) / m^((p-1)/(2p)) (limit 2^(-1/p) = %s...)"
          % dec(ipow(2, -1 / p).a, 6))
    last = None
    for j in (2, 4, 8, 16, 32, 64):
        m = 10 ** j
        lm = ilog(m)
        x = Fr(int(ipow(m - 1, 1 / p).a) + 1)
        lo = iexp(logD_low(p, m - 1, x) - lm * e / (2 * p)).a
        need(lo > (ipow(2, -1 / p) * iexp((ilog(m - 1) - lm) * e / (2 * p))).a, "explicit lower bound")
        w = iexp(-lm * e * e / (2 * (2 * p - 1)))
        up_p = Fr(1, 2) + (1 + p) * w
        uc = min(ipow(up_p, 1 / p).b, iexp((ilog((1 + ipow(m, Fr(1, 2))) / 2)) * (e / p) - lm * e / (2 * p)).b)
        need(lo <= uc, "ordering")
        need(last is None or uc <= last, "upper bound decreasing")
        last = uc
        print("         m = 1e%-3d  [%s, %s]" % (j, dec(lo, 6), dec(uc + Fr(1, 10 ** 6), 6)))
    need(last < ipow(2, -1 / p).b + Fr(1, 200), "close to the limit")


def check_endpoint_tables():
    for m in (2, 3, 10, 100):
        s = ipow(m, Fr(1, 2))
        # slope of log C_p(m) at p = 2 and comparison with the interpolation slope
        sl = ilog(2 * s * (1 + s)) / 4 - (1 + s) / (4 * s) * ilog(1 + s)
        ip = ilog((1 + s) / 2) / 4
        need(sl.a > ip.b > 0, "slope exceeds interpolation slope")
        # difference quotient of the lower family G(p) = log F_p(x2^(2/p)) near p = 2
        x2 = 1 + s
        h = Fr(1, 1000)
        p = 2 - h
        q = p / (2 - p)
        lx = ilog(x2) * (2 / p)
        g = ilog(iexp(lx) + m - 1) / 2 + lx / 2 + ilog(1 + (m - 1) * iexp(-q * lx)) / (2 * q) - ilog(x2 * x2 + m - 1) / p
        g2 = ilog((1 + s) / 2) / 2
        dq = (g2 - g) / h
        need((dq - sl).b < Fr(1, 200) and (dq - sl).a > -Fr(1, 200), "difference quotient")
        print("EXACT  m = %-3d  d/dp log C_p(m) at p = 2-: %s   (interpolation bound: %s)" % (m, dec(sl.a, 6), dec(ip.a, 6)))
    for m in (2, 3, 5, 10):
        for p in (Fr(21, 20), Fr(11, 10)):
            e = p - 1
            r = e * p / (2 - p)
            s = ipow(m, Fr(1, 2))
            new = (1 + r / 6) * e * e / (1 - e) * (s - 1)
            old = (e / p) * ilog((1 + s) / 2)
            need(new.b < old.a, "Theorem B beats interpolation")
    print("EXACT  Theorem B beats interpolation at p = 1.05, 1.1 for m = 2, 3, 5, 10: ok")
    for m in (2, 3, 10, 10 ** 3, 10 ** 6, 10 ** 12):
        l = ilog(m)
        b = ilog((1 + ipow(m, Fr(1, 2))) / 2)
        L = l + 3
        e0 = b / (5 * L * L)
        r = e0 * (1 + e0) / (1 - e0)
        d0 = b * e0 / (1 + e0) - Fr(5, 8) * e0 * e0 * (iexp(r * l) * L * L + 1)
        need((d0 - b * b / (7 * L * L)).a > 0 and e0.b < Fr(1, 120), "corollary gain")
    print("EXACT  uniform improvement constant b^2/(7(log m+3)^2) at sample m: ok")


def check_block_structure():
    rnd = random.Random(20)
    for _ in range(12):
        m, n = rnd.choice([(2, 2), (2, 3), (3, 2), (4, 2)])
        Hs, Us = [], []
        for _k in range(m):
            G = [[Fr(rnd.randint(-3, 3), rnd.randint(1, 3)) for _ in range(n)] for _ in range(n)]
            Hs.append(mm(tp(G), G))                    # X_k^{1/2}
            K = [[Fr(0)] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    K[i][j] = Fr(rnd.randint(-3, 3), 2)
                    K[j][i] = -K[i][j]
            Us.append(mm(msub(eye(n), K), inv(msub(eye(n), K, -1))))
        N = [sum((mm(U, H)[i] for U, H in zip(Us, Hs)), []) for i in range(n)]
        W = [row for H in Hs for row in H]
        M = mm(N, W)
        D = [[Fr(0)] * (m * n) for _ in range(m * n)]
        Msum = [[Fr(0)] * n for _ in range(n)]
        for k, (U, H) in enumerate(zip(Us, Hs)):
            Xk = mm(H, H)
            need(mm(tp(U), U) == eye(n), "orthogonal")
            Msum = msub(Msum, mm(U, Xk), -1)
            for i in range(n):
                for j in range(n):
                    D[k * n + i][k * n + j] = Xk[i][j]
        Z, S = mm(W, tp(W)), mm(tp(N), N)
        need(M == Msum, "M = N W")
        need(mm(M, tp(M)) == mm(mm(N, Z), tp(N)), "M M* = N Z N*")
        for T in (Z, S):
            need(is_psd(T) and is_psd(msub([[m * v for v in r] for r in D], T)), "pinching inequality")
            for i in range(m * n):
                for j in range(m * n):
                    if i // n == j // n:
                        need(T[i][j] == D[i][j], "diagonal blocks")
    print("EXACT  block factorisation and pinching on 12 rational tuples: ok")


# ---------------------------------------------------------------- floating sanity
def jacobi(A):
    n = len(A)
    A = [list(map(float, r)) for r in A]
    V = [[float(i == j) for j in range(n)] for i in range(n)]
    for _ in range(60):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-28 * (1e-300 + sum(A[i][i] ** 2 for i in range(n))):
            break
        for p in range(n):
            for q in range(p + 1, n):
                if A[p][q] == 0.0:
                    continue
                th = (A[q][q] - A[p][p]) / (2 * A[p][q])
                t = math.copysign(1.0, th) / (abs(th) + math.hypot(1.0, th))
                c = 1 / math.hypot(1.0, t)
                s = t * c
                for k in range(n):
                    a, b = A[k][p], A[k][q]
                    A[k][p], A[k][q] = c * a - s * b, s * a + c * b
                for k in range(n):
                    a, b = A[p][k], A[q][k]
                    A[p][k], A[q][k] = c * a - s * b, s * a + c * b
                for k in range(n):
                    a, b = V[k][p], V[k][q]
                    V[k][p], V[k][q] = c * a - s * b, s * a + c * b
    return [A[i][i] for i in range(n)], V


def fun(A, f):
    w, V = jacobi(A)
    fw = [f(x) for x in w]
    n = len(w)
    return [[sum(V[i][k] * fw[k] * V[j][k] for k in range(n)) for j in range(n)] for i in range(n)]


def fpow(A, s):
    return fun(A, lambda x: x ** s if x > 1e-13 else 0.0)


def trp(A, s):
    return sum(x ** s for x in jacobi(A)[0] if x > 1e-13)


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def madd(As):
    return [[sum(v) for v in zip(*rows)] for rows in zip(*As)]


def scal(A, c):
    return [[c * v for v in r] for r in A]


def rand_tuple(rnd, m, n):
    Xs, Us = [], []
    for _ in range(m):
        sc = [math.exp(rnd.gauss(0, 1.2)) for _ in range(n)]
        G = [[rnd.gauss(0, 1) * sc[j] for j in range(n)] for _ in range(n)]
        Xs.append(mm(tp(G), G))
        Us.append(jacobi([[a + b for a, b in zip(r, s)] for r, s in zip(G, tp(G))])[1])
    return Xs, Us


def sanity():
    rnd = random.Random(7)
    tol = 1e-7
    cnt = 0
    for _ in range(60):
        m, n = rnd.choice([(2, 2), (2, 3), (3, 2)])
        p = rnd.uniform(1.03, 1.95)
        e, q = p - 1, p / (2 - p)
        X, U = rand_tuple(rnd, m, n)
        c0 = trp(madd(X), p) ** (-1 / p)
        X = [scal(x, c0) for x in X]
        M = madd([mm(u, x) for u, x in zip(U, X)])
        Mp = trp(mm(tp(M), M), p / 2)
        H = [fpow(x, 0.5) for x in X]
        W = [r for h in H for r in h]
        Z = mm(W, tp(W))
        D = [[0.0] * (m * n) for _ in range(m * n)]
        for k in range(m):
            for i in range(n):
                for j in range(n):
                    D[k * n + i][k * n + j] = X[k][i][j]
        dp = sum(trp(x, p) for x in X)
        need(Mp <= m ** (e / 2) * dp ** 0.5 + tol, "sanity: Lemma C1")
        need(Mp ** (1 / p) <= ((1 + math.sqrt(m)) / 2) ** (e / p) + tol, "sanity: interpolation")
        for c in (0.5, 2.0, 8.0):
            zp = trp(fun(msub(Z, D, c), lambda x: max(x, 0.0)), p)
            need(Mp <= c ** (p / 2) * dp + m ** (e / 2) * (dp * zp) ** 0.5 + tol, "sanity: split bound")
            need((dp * zp) ** 0.5 <= 0.5 + p * c ** (-e / 2) + tol, "sanity: half bound")
            need(Mp <= c ** (p / 2) + m ** (e / 2) * (0.5 + p * c ** (-e / 2)) + tol, "sanity: Theorem C")
        V = [fpow(x, 1 - e) for x in X]
        need(Mp ** (2 / p) <= dp * trp(madd(V), q) ** (1 / q) + tol, "sanity: V bound")
        cnt += 1
        if p <= 1.24:
            r = e * q
            need(math.log(Mp) / p <= (1 + r / 6) * e * e / (1 - e) * (math.sqrt(m) - 1) + tol, "sanity: Theorem B")
    # second order at p = 1: lower and upper bounds both converge to kappa u^2
    for (m, n) in ((2, 2), (2, 3), (3, 2)):
        X, _ = rand_tuple(rnd, m, n)
        t = trace(madd(X))
        # keep X_k well conditioned: the helpers drop eigenvalues below 1e-13
        X = [madd([x, scal(eye(n), 0.01 * t)]) for x in X]
        t = trace(madd(X))
        X = [scal(x, 1 / t) for x in X]
        rho = madd(X)
        S = fun(rho, math.log)
        kap, Del = 0.0, []
        for x in X:
            w, V = jacobi(x)
            s = mm(mm(tp(V), S), V)
            kap += sum((w[i] - w[j]) ** 2 / (4 * (w[i] + w[j])) * s[i][j] ** 2 for i in range(n) for j in range(n))
            dd = [[2 * math.sqrt(w[i] * w[j]) / (w[i] + w[j]) * (s[i][j] - (math.log(w[i]) if i == j else 0.0))
                   for j in range(n)] for i in range(n)]
            Del.append(mm(mm(V, dd), tp(V)))
        u = 0.01
        q = 1 / (1 - 2 * u)
        ru, rm = fpow(rho, u / 2), fpow(rho, -u / 2)
        low = 0.0
        for x in X:
            y = mm(mm(ru, x), rm)
            low += trp(mm(tp(y), y), 0.5)
        a = 0.0
        parts = []
        for x, d in zip(X, Del):
            d = scal(madd([d, tp(d)]), 0.5)
            hp, hm = fpow(x, (1 + u) / 2), fpow(x, (1 - u) / 2)
            a += trace(mm(fpow(rho, -u), mm(mm(hp, fun(d, lambda v: math.exp(u * v))), hp)))
            parts.append(mm(mm(hm, fun(d, lambda v: math.exp(-u * v))), hm))
        G = mm(mm(rm, madd(parts)), rm)
        upv = 0.5 * math.log(a * trp(scal(madd([G, tp(G)]), 0.5), q) ** (1 / q)) / u ** 2
        lov = math.log(low) / u ** 2
        need(lov <= upv + 1e-6, "sanity: ordering of second-order bounds")
        need(abs(lov - kap) < 0.03 * kap + 1e-5 and abs(upv - kap) < 0.03 * kap + 1e-5, "sanity: kappa expansion")
    # Fourier transform of exp(-theta t) sech(t/2) and its L1 norm bound
    for th in (0.125, 0.375):
        h = 0.02
        for s in (0.0, 0.3, 1.1):
            z = sum(complex(math.cos(s * t), -math.sin(s * t)) * math.exp(-th * t) / math.cosh(t / 2)
                    for t in (h * k for k in range(-15000, 15001))) * h / (2 * math.pi)
            w = complex(math.cosh(math.pi * s) * math.cos(math.pi * th), -math.sinh(math.pi * s) * math.sin(math.pi * th))
            need(abs(z - 1 / w) < 1e-6, "sanity: Fourier transform")
        l1 = sum(1 / math.sqrt(math.sinh(math.pi * s) ** 2 + math.cos(math.pi * th) ** 2)
                 for s in (0.001 * k for k in range(-12000, 12001))) * 0.001
        need(l1 <= 1 / math.cos(math.pi * th), "sanity: multiplier norm")
    print("SANITY floating point stress tests on %d random tuples, expansions, multipliers: ok" % cnt)


if __name__ == "__main__":
    check_identities()
    check_constants()
    check_certificates()
    check_large_m()
    check_endpoint_tables()
    check_block_structure()
    sanity()
    print("ALL CHECKS PASSED (%d assertions)" % NCHECK)
