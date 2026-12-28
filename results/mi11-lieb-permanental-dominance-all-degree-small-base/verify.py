#!/usr/bin/env python3
"""Exact checks for PROOF.md (all-degree absolute monomial dominance for small-base groups).

Standard library only, rational arithmetic only (no floating point enters a decision).
Usage: python3 -IB verify.py        Optimised modes (-O, -OO) are refused with exit code 2.
"""
import sys

if sys.flags.optimize != 0 or not __debug__:
    sys.stderr.write("verify.py: refusing to run with -O or -OO\n")
    sys.exit(2)

from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, isqrt

CHECKS = 0


def check(cond, msg):
    global CHECKS
    if cond is not True:
        print("FAIL:", msg)
        sys.exit(1)
    CHECKS += 1


# ---------------------------------------------------------------- rational enclosures
SC = 1 << 128


def dn(x):
    x = F(x)
    return F((x.numerator * SC) // x.denominator, SC)


def up(x):
    x = F(x)
    return F(-((-x.numerator * SC) // x.denominator), SC)


def sqrt_iv(x):
    """enclosure of sqrt(x), x >= 0 rational"""
    x = F(x)
    n = (x.numerator * SC * SC) // x.denominator
    r = isqrt(n)
    return F(r, SC), F(r + 1, SC)


def atanh_iv(z):
    """enclosure of atanh(z), 0 <= z <= 1/2, via the odd series and a geometric tail"""
    z = F(z)
    if not 0 <= z <= F(1, 2):
        raise ValueError("atanh range")
    lo = hi = F(0)
    plo = phi = z
    z2 = z * z
    k = 0
    while k < 70:
        lo += dn(plo / (2 * k + 1))
        hi += up(phi / (2 * k + 1))
        plo, phi = dn(plo * z2), up(phi * z2)
        k += 1
    return lo, hi + up(phi / ((2 * k + 1) * (1 - z2)))


LN2 = tuple(2 * v for v in atanh_iv(F(1, 3)))
_LOG = {}


def log_iv(x):
    """enclosure of log(x), x > 0 rational"""
    x = F(x)
    if x <= 0:
        raise ValueError("log range")
    if x in _LOG:
        return _LOG[x]
    e, y = 0, x
    while y > F(4, 3):
        y /= 2
        e += 1
    while y < F(2, 3):
        y *= 2
        e -= 1
    z = (y - 1) / (y + 1)
    a, b = atanh_iv(abs(z))
    lo, hi = (2 * a, 2 * b) if z >= 0 else (-2 * b, -2 * a)
    lo, hi = (lo + e * LN2[0], hi + e * LN2[1]) if e >= 0 else (lo + e * LN2[1], hi + e * LN2[0])
    _LOG[x] = (lo, hi)
    return lo, hi


def exp_iv(x):
    """enclosure of exp(x), x >= 0 rational"""
    x = F(x)
    if x < 0:
        raise ValueError("exp range")
    m = 0
    y = x
    while y > F(1, 2):
        y /= 2
        m += 1
    lo = hi = tl = th = F(1)
    for k in range(1, 41):
        tl, th = dn(tl * y / k), up(th * y / k)
        lo += tl
        hi += th
    hi += 2 * th            # remaining terms are bounded by a geometric series of ratio <= 1/2
    for _ in range(m):
        lo, hi = dn(lo * lo), up(hi * hi)
    return lo, hi


def pow52(x):
    """enclosure of x^(5/2), x >= 0 rational"""
    a, b = sqrt_iv(x)
    return dn(x * x * a), up(x * x * b)


_LF = {}


def logfact(n):
    if n not in _LF:
        _LF[n] = log_iv(factorial(n))
    return _LF[n]


def tail_hi(n):
    """upper bound for sum_{j >= n} j^(-5/2): 40 terms, then the integral (2/3) N^(-3/2)"""
    tot = F(0)
    for j in range(n, n + 40):
        tot += up(1 / pow52(F(j))[0])
    N = n + 39
    return tot + up(F(2, 3) / (N * sqrt_iv(N)[0]))


_TAIL = {}

# ---------------------------------------------------------------- 1. enclosure self tests
check(LN2[1] - LN2[0] < F(1, 10 ** 30), "ln 2 width")
check(LN2[0] < F(693147180559945309417233, 10 ** 24) and LN2[1] > F(693147180559945309417232, 10 ** 24), "ln 2 value")
E1 = exp_iv(1)
check(F(2718281828459045235, 10 ** 18) < E1[0] < E1[1] < F(2718281828459045236, 10 ** 18), "e value")
for q in (F(3, 7), F(5, 2), F(17, 3), F(40)):
    a, b = log_iv(q)
    if a >= 0:
        check(exp_iv(a)[0] <= q <= exp_iv(b)[1], "exp log round trip")
print("[1] rational enclosures of log, exp, x^(5/2): ok")


# ---------------------------------------------------------------- 2. capacity certificate
# For a cell [s0,s1] and parameters (t,M,K,X) verify the four conditions of Section 4.
def verify_cell(s0, s1, t, M, K, X):
    if not (0 < s0 < s1 and 0 < t <= 1 and 0 < X <= M <= 1 and K >= 0):
        return None
    f_hi = t * t + 2 * t * s1 - 1 - 2 * log_iv(t)[0]
    ell = up(f_hi / 5)                                  # log L
    eta = F(2, 5) * (2 * t - t * t)
    M52, X52 = pow52(M), pow52(X)
    # (i) the pair bound forces x_1 <= M
    if M != 1 and not log_iv(1 + M)[0] + eta * M52[0] >= 2 * ell:
        return None
    m_lo, m_hi = log_iv(M)[0] + eta * M52[0], log_iv(M)[1] + eta * M52[1]
    # (ii) K log H(M) <= U_K
    if not K * m_hi + logfact(K + 1)[1] <= (K + 1) * ell:
        return None
    # (iii) U_{K+1} - K log H(M) <= log H(X)
    if not log_iv(X)[0] + eta * X52[0] + K * m_lo + logfact(K + 2)[0] >= (K + 2) * ell:
        return None
    # (iv) resulting bound for sum x_j^(5/2) is below s0
    if K not in _TAIL:
        _TAIL[K] = tail_hi(K + 3)
    psi = K * M52[1] + X52[1] + exp_iv(F(5, 2) * ell)[1] * _TAIL[K]
    return psi / s0


def bisect_up(pred, den):
    """smallest c/den in (0,1] with pred true (pred monotone); None if pred(1) fails.
    Only a search aid: the returned value is re-verified in verify_cell."""
    if not pred(F(1)):
        return None
    lo, hi = 0, den
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if pred(F(mid, den)):
            hi = mid
        else:
            lo = mid
    return F(hi, den)


def propose(s0, s1):
    # t close to the root of t^2 + s1 t = 1, rounded to thousandths
    r = sqrt_iv(s1 * s1 + 4)[0]
    t = F(round((r - s1) / 2 * 1000), 1000)
    ell = up((t * t + 2 * t * s1 - 1 - 2 * log_iv(t)[0]) / 5)
    eta = F(2, 5) * (2 * t - t * t)
    M = bisect_up(lambda x: log_iv(1 + x)[0] + eta * pow52(x)[0] >= 2 * ell, 1000) or F(1)
    m = log_iv(M)[1] + eta * pow52(M)[1]
    ml = log_iv(M)[0] + eta * pow52(M)[0]
    K = 0
    while (K + 1) * m + logfact(K + 2)[1] <= (K + 2) * ell:
        K += 1
    X = bisect_up(lambda x: log_iv(x)[0] + eta * pow52(x)[0] + K * ml + logfact(K + 2)[0] >= (K + 2) * ell, 1000)
    return t, M, K, (min(X, M) if X is not None else M)


cells = 0
worst = F(0)
s0 = F(1, 10)
END = F(12)
while s0 < END:
    s1 = F(-((-s0.numerator * 10300) // s0.denominator), 10000)      # 1.03 s0 rounded up to four decimals
    par = propose(s0, s1)
    ratio = verify_cell(s0, s1, *par)
    check(ratio is not None and ratio < 1, "capacity cell at s0=%s" % s0)
    worst = max(worst, ratio)
    cells += 1
    s0 = s1
check(s0 >= F(143, 12), "cells reach the analytic range")
check(worst < F(9, 10), "uniform margin")
print("[2] capacity cells covering 1/10 <= s <= 12: %d cells, worst ratio < %s" % (cells, "9/10"))

# small s: at s = 1/10, (M/s) sqrt(M) (e L + (2/3) L^(5/2)) < 1 with L = e^(2s/5), M = e^(4s/5) - 1
s = F(1, 10)
L = exp_iv(F(2, 5) * s)[1]
M = exp_iv(F(4, 5) * s)[1] - 1
val = (M / s) * sqrt_iv(M)[1] * (E1[1] * L + F(2, 3) * exp_iv(s)[1])
check(val < F(9, 10), "small s endpoint")
# large s: t = 1/12, s = 143/12, L' = e^(1/5) t^(-2/5):  (e + 2/3) L' < s, compared after fifth powers
s = F(143, 12)
check((E1[1] + F(2, 3)) ** 5 * E1[1] * 144 < s ** 5, "large s endpoint")
check(F(1, 12) ** -1 - F(1, 12) == s, "large s parameter")
print("[3] analytic ranges s <= 1/10 and s >= 143/12: endpoint inequalities ok")

# ---------------------------------------------------------------- 4. sharpness: the constant 5 cannot become 2
# Gaussian integers as pairs; A = I + C/sqrt(3), C as below (four equiangular lines in C^2)
def gm(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


O, Z, I_, J_ = (1, 0), (0, 0), (0, 1), (0, -1)
C = [[Z, O, O, O], [O, Z, I_, J_], [O, J_, Z, I_], [O, I_, J_, Z]]
for i in range(4):
    for j in range(4):
        check(C[i][j] == (C[j][i][0], -C[j][i][1]), "C Hermitian")
# C^2 = 3I and trace C = 0: eigenvalues +-sqrt(3), so A has eigenvalues 0,0,2,2 and is PSD
for i in range(4):
    for j in range(4):
        acc = (0, 0)
        for k in range(4):
            w = gm(C[i][k], C[k][j])
            acc = (acc[0] + w[0], acc[1] + w[1])
        check(acc == ((3, 0) if i == j else (0, 0)), "C^2 = 3I")


def sign(p):
    return (-1) ** sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))


by = {0: [0, 0], 2: [0, 0], 3: [0, 0], 4: [0, 0]}
alt = {0: 0, 2: 0, 3: 0, 4: 0}
for p in permutations(range(4)):
    supp = [i for i in range(4) if p[i] != i]
    v = O
    for i in supp:
        v = gm(v, C[i][p[i]])
    check(v[0] ** 2 + v[1] ** 2 == 1, "unit entries")
    by[len(supp)][0] += v[0]
    by[len(supp)][1] += v[1]
    if sign(p) == 1:
        alt[len(supp)] += 1
check(by[3] == [0, 0] and all(v[1] == 0 for v in by.values()), "cubic part vanishes")
per4 = F(by[0][0]) + F(by[2][0], 3) + F(by[4][0], 9)
check(per4 == F(8, 3), "per = 8/3")
check(alt == {0: 1, 2: 0, 3: 8, 4: 3}, "A4 cycle types")
# sum over A4 of |m_g| = 4/3 + 8/(3 sqrt 3) ; it exceeds 8/3 iff 8/(3 sqrt 3) > 4/3 iff 4 > 3
excess = per4 - (1 + F(3, 9))
check(excess == F(4, 3) and F(64, 27) > excess ** 2, "A4 violates absolute dominance")
# A4 is transitive with base size 2, so its base density is exactly 1/2
A4 = [p for p in permutations(range(4)) if sign(p) == 1]
check(all(sum(1 for g in A4 if g[a] == a and g[b] == b) == 1 for a in range(4) for b in range(4) if a != b), "A4 base")
check(all(sum(1 for g in A4 if g[a] == a) == 3 for a in range(4)), "A4 has no one point base")
# exponent 2 capacity: row sums of |A|^2 are 2, so |A|^2/2 is doubly stochastic, cap = 16, 16^(1/2) = 4 > 8/3
check(all(1 + sum(F(C[i][j][0] ** 2 + C[i][j][1] ** 2, 3) for j in range(4)) == 2 for i in range(4)), "row sums")
check(F(4) > per4, "exponent 2 capacity fails")
print("[4] order four witness: per = 8/3 < 4/3 + 8/(3 sqrt 3) = absolute sum over A4")


# ---------------------------------------------------------------- 5. group theory of the corollaries on examples
def comp(p, q):
    return tuple(p[i] for i in q)


def closure(gens):
    n = len(gens[0])
    e = tuple(range(n))
    seen = {e}
    todo = [e]
    while todo:
        x = todo.pop()
        for g in gens:
            y = comp(g, x)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def wreath_cyclic(d, m):
    n = d * m
    rot = tuple((x + 1) % d if x < d else x for x in range(n))
    sw = tuple(x + d if x < d else x - d if x < 2 * d else x for x in range(n))
    cy = tuple((x + d) % n for x in range(n))
    return closure([rot, sw, cy])


def density_ok(G, n, bases, bound):
    """bases: list of sets, uniform weights; every one is a base and every point is covered with density <= bound"""
    moved = [frozenset(i for i in range(n) if g[i] == i) for g in G if any(g[i] != i for i in range(n))]
    fix = set(moved)
    if any(any(B <= fx for fx in fix) for B in bases):
        return False
    return all(F(sum(1 for B in bases if i in B), len(bases)) <= bound for i in range(n))


W52 = wreath_cyclic(5, 2)
W53 = wreath_cyclic(5, 3)
check(len(W52) == 50 and len(W53) == 750, "orders of C5 wr S2, C5 wr S3")
pi = tuple(5 * (x // 5) + (x + 1) % 5 for x in range(15))
check(all(comp(g, pi) == comp(pi, g) for g in W53), "C5 wr S3 centralises the product of 5-cycles")
check(density_ok(W53, 15, [frozenset((a, 5 + b, 10 + c)) for a, b, c in product(range(5), repeat=3)], F(1, 5)), "transversal bases")
# holomorph of C10: normaliser of a regular cyclic group, bases {x, x+1}
units = [u for u in range(10) if u % 2 and u % 5]
HOL = {tuple((u * x + v) % 10 for x in range(10)) for u in units for v in range(10)}
check(len(HOL) == 40 and density_ok(HOL, 10, [frozenset((x, (x + 1) % 10)) for x in range(10)], F(1, 5)), "Hol(C10)")
# PGL(2,16) is sharply 3-transitive on 17 points: density 3/17 < 1/5
check(F(3, 17) < F(1, 5) < F(3, 14), "PGL(2,q) threshold q >= 16")
print("[5] base densities: C5 wr S3 (1/5), Hol(C10) (1/5), PGL(2,16) (3/17)")


# ---------------------------------------------------------------- 6. exact spot checks (sanity only, not part of the proof)
def permanent(A):
    n = len(A)
    row = [0] * n
    tot = 0
    g_old = 0
    for c in range(1, 1 << n):
        g = c ^ (c >> 1)
        b = (g ^ g_old).bit_length() - 1
        sg = 1 if g >> b & 1 else -1
        pr = 1
        for i in range(n):
            row[i] += sg * A[i][b]
            pr *= row[i]
        tot += pr if (n - bin(g).count("1")) % 2 == 0 else -pr
        g_old = g
    return tot


def rng(seed):
    x = seed
    while True:
        x = (x * 1103515245 + 12345) % (1 << 31)
        yield (x >> 16)


R = rng(20261228)
check(permanent([[1] * 5 for _ in range(5)]) == 120, "permanent code")
best = F(0)
for trial in range(24):
    d = 2 + trial % 4
    V = [[next(R) % 9 - 4 for _ in range(d)] for _ in range(10)]
    A = [[sum(a * b for a, b in zip(u, v)) for v in V] for u in V]
    P = permanent(A)
    S = 0
    for g in W52:
        pr = 1
        for i in range(10):
            pr *= abs(A[i][g[i]])
        S += pr
    check(S <= P, "spot check of the theorem for C5 wr S2")
    for k in (1, 4, 5):
        B = [r[:k] for r in A[:k]]
        D = [r[k:] for r in A[k:]]
        check(P >= permanent(B) * permanent(D), "spot check of Lieb block inequality")
    # star bound: A00^(k-1) per A[0..k] >= (k+1)! prod |A0j|^2 , homogeneous form
    for k in (2, 5, 9):
        pr = factorial(k + 1)
        for j in range(1, k + 1):
            pr *= A[0][j] ** 2
        check(A[0][0] ** (k - 1) * permanent([r[:k + 1] for r in A[:k + 1]]) >= pr, "spot check of star bound")
print("[6] exact spot checks on 24 integer Gram matrices of order 10: ok")
print("ALL CHECKS PASSED (%d)" % CHECKS)
