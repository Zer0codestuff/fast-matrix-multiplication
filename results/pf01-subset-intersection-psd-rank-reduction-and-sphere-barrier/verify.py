#!/usr/bin/env python3
"""Exact checks for PROOF.md (PF-01, real PSD rank of subset-intersection matrices).

Pure standard library, integer and rational arithmetic only, deterministic.
Run:  python3 -IB verify.py
The program refuses to run under -O or -OO (exit code 2).

What is machine checked: the algebraic identities, the finite integer
inequalities, and the rational inequalities used in the tails.  What is NOT
machine checked: the convexity, topology and Chern class arguments, which are
proved in PROOF.md.
"""
import sys

if sys.flags.optimize or not __debug__:
    sys.stderr.write("verify.py: refusing to run with -O or -OO\n")
    sys.exit(2)

from fractions import Fraction as Fr
from itertools import combinations
from math import comb, isqrt

COUNT = {}


def check(cond, group):
    if not cond:
        print("FAIL", group)
        sys.exit(1)
    COUNT[group] = COUNT.get(group, 0) + 1


def subsets(n, r):
    return list(combinations(range(n), r))


def rank_mod(rows, p=1000003):
    rows = [[x % p for x in row] for row in rows]
    rank, ncol = 0, len(rows[0])
    for c in range(ncol):
        piv = next((i for i in range(rank, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][c], p - 2, p)
        rows[rank] = [x * inv % p for x in rows[rank]]
        for i in range(rank + 1, len(rows)):
            f = rows[i][c]
            if f:
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


# ---------------------------------------------------------------- Section 1
def section_setup():
    """D_IK = |I \\ K| = sum_{i in I} [i not in K]; rank n; swap entries are 1."""
    for n in range(5, 10):
        r = n // 2
        subs = [frozenset(c) for c in subsets(n, r)]
        full = frozenset(range(n))
        for I in subs:
            for K in subs:
                J = full - K                       # original column of M^(n)
                check(len(J) == n - r, "column complement size")
                check(len(I & J) == r - len(I & K) == sum(i not in K for i in I),
                      "D = r - |I cap K| = |I cap J|")
        E = [[int(i in I) for i in range(n)] for I in subs]
        check(rank_mod(E) == n, "rank E = n (mod p lower bound, n columns)")
        # H = (1/r) 11^T - I is invertible: eigenvalues n/r - 1 and -1.
        check(Fr(n, r) - 1 > 0, "H invertible")
        D = [[r - len(I & K) for K in subs] for I in subs]
        check(rank_mod(D) == n, "rank D = n (mod p lower bound)")
        K = subs[0]
        for i in K:
            for j in full - K:
                check(len(((K - {i}) | {j}) - K) == 1, "D(K-i+j, K) = 1")


# ---------------------------------------------------------------- Section 2
def section_upper():
    """Known stereographic factors, checked exactly in Q(rho), rho^2 = 2r(n-r)/n.

    lambda_I = (rho - tau_I)/sqrt2, |Y_I|^2 = (rho^2 - tau_I^2)/2,
    tr(A_I B_K) = (|Y_I|^2 lam_K/lam_I + |Y_K|^2 lam_I/lam_K)/2 - <Y_I, Y_K>.
    Elements of Q(rho) are pairs (a, b) = a + b rho.
    """
    for n in range(5, 10):
        r = n // 2
        q = Fr(2 * r * (n - r), n)
        root = isqrt(q.numerator * q.denominator)
        is_square = root * root == q.numerator * q.denominator

        def mul(x, y):
            return (x[0] * y[0] + q * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

        def inv(x):
            d = x[0] * x[0] - q * x[1] * x[1]
            return (x[0] / d, -x[1] / d)

        data = []
        for c in subsets(n, r):
            ind = [int(i in c) for i in range(n)]
            tau = ind[0] - ind[1]
            ints = [sum(ind[:j]) - j * ind[j] for j in range(2, n)]
            data.append((set(c), tau, ints))
        for S, tau, ints in data:
            norm = sum(Fr(x * x, j * (j + 1)) for j, x in zip(range(2, n), ints))
            check(norm == (q - tau * tau) / 2, "transverse norm identity")
            check(q > tau * tau, "lambda positive")
        for S, tau, x in data:
            lam = (Fr(-tau), Fr(1))
            for S2, tau2, y in data:
                lam2 = (Fr(-tau2), Fr(1))
                a = mul(lam2, inv(lam))
                b = mul(lam, inv(lam2))
                na, nb = (q - tau * tau) / 2, (q - tau2 * tau2) / 2
                ip = sum(Fr(u * v, j * (j + 1))
                         for j, u, v in zip(range(2, n), x, y))
                re = (na * a[0] + nb * b[0]) / 2 - ip
                ir = (na * a[1] + nb * b[1]) / 2
                target = r - len(S & S2)
                check(ir == 0 and re == target, "exact trace product, known upper bound")
        # inverses above are legitimate also when rho is rational: tau^2 != q
        check(all(d[1] ** 2 != q for d in data), "no zero divisor used")
        if is_square:
            check(Fr(root, q.denominator) ** 2 == q, "rational rho consistent")


def ceil_2sqrt(d):
    k = 0
    while k * k < 4 * d:
        k += 1
    return k


# ---------------------------------------------------------------- Section 3
def m_of(c):
    """largest m with m(m-1)/2 <= c"""
    m = 1
    while (m + 1) * m // 2 <= c:
        m += 1
    return m


def section_lemma():
    """Dimension arithmetic of the rank reduction lemma: mu(mu-1)/2 > c
    is the same as mu(mu+1)/2 - c > mu."""
    for c in range(0, 60):
        for mu in range(1, 30):
            check((mu * (mu - 1) // 2 > c) == (mu * (mu + 1) // 2 - c > mu),
                  "d > mu equivalence")
        m = m_of(c)
        check(m * (m - 1) // 2 <= c < (m + 1) * m // 2, "m(c) definition")
        check((m - 1) ** 2 <= 2 * c, "m(c) <= 1 + sqrt(2c)")
    # Illustration on the diagonal size-n factorization A_I = diag(1_I),
    # B_K = diag(1_{K^c}).  Here c_1 = 0, and v = 1_{K^c} gives a rank-one
    # B' = v v^T with beta_i(B') = v_i^2, strictly separating K.
    for n in (5, 6, 7):
        r = n // 2
        for K in subsets(n, r):
            v = [int(i not in K) for i in range(n)]
            beta = [x * x for x in v]
            check(max(beta[i] for i in K) <
                  min(beta[j] for j in range(n) if j not in K),
                  "strict separation in the diagonal model")


# ---------------------------------------------------------------- Section 4
def N_series(M, n):
    """[z^M] (1-z)^(M+1) / (1-2z)^(n+1) by explicit power series."""
    a = [0] * (M + 1)
    a[0] = 1
    for _ in range(n + 1):                 # multiply by 1/(1-2z)
        for i in range(1, M + 1):
            a[i] += 2 * a[i - 1]
    for _ in range(M + 1):                 # multiply by (1-z)
        for i in range(M, 0, -1):
            a[i] -= a[i - 1]
    return a[M]


def N_binom(M, n):
    return sum((-1) ** i * comb(M + 1, i) * 2 ** (M - i) * comb(n + M - i, n)
               for i in range(M + 1))


def section_count():
    for M in range(1, 9):
        for n in range(1, 13):
            check(N_series(M, n) == N_binom(M, n), "two formulas for N(M,n)")
    for n in range(1, 40):
        check(N_binom(1, n) == 2 * n, "N(1,n) = 2n (sharp: 2n arcs of a circle)")
        # n ellipses, pairwise meeting in 4 points, triple points excluded,
        # cut the projective plane into 2n(n-1) + 2 regions for n >= 1.
        check(N_binom(2, n) >= (2 * n * (n - 1) + 2), "N(2,n) dominates n ellipses")


def params(n, k):
    K = k * (k + 1) // 2
    c = (K - n) // 2
    m = m_of(c)
    return m, k * m - m * (m - 1) // 2


def excluded(n, k):
    """True when Theorem A rules out a size-k factorization of M^(n)."""
    if k * (k + 1) // 2 < n:
        return True
    m, M = params(n, k)
    check(1 <= m <= k, "m <= k so that the triangular gauge exists")
    return comb(n, n // 2) > N_binom(M, n)


def section_finite():
    rows = []
    for k in range(9, 36):
        n = k * (k + 1) // 2 - 1
        check(excluded(n, k), "k >= 9: n = k(k+1)/2 - 1 excluded")
        while excluded(n - 1, k):
            n -= 1
        rows.append((k, k * (k + 1) // 2, n))
    for k in range(36, 132):
        n = 50 * (k * (k + 1) // 2) // 51 + 1
        check(51 * n > 50 * (k * (k + 1) // 2), "threshold arithmetic")
        check(n <= k * (k + 1) // 2 - 1, "threshold below triangular number - 1")
        check(excluded(n, k), "36 <= k <= 131: ratio 51/50")
    check(35 * 36 // 2 == 630, "630 = T(35)")
    for k in range(4, 9):
        n = k * (k + 1) // 2 - 1
        check(not excluded(n, k), "honesty: method silent for 4 <= k <= 8")
    return rows


# ---------------------------------------------------------------- Section 5
def section_tails():
    # logarithm bounds as integer inequalities
    check(10 ** 1000 < 2 ** 3322, "log2(10) < 3.322")
    check(11 ** 10000 < 2 ** 2896 * 9 ** 10000, "log2(11/9) < 0.2896")
    # sqrt(0.0408) - 0.01 < 0.192 and sqrt(2.04) < 1.43
    check(Fr(202, 1000) ** 2 > Fr(408, 10000), "sqrt(0.0408) < 0.202")
    check(Fr(143, 100) ** 2 > Fr(204, 100), "sqrt(2.04) < 1.43")
    slope = 1 - Fr(192, 1000) * Fr(3322, 1000) - Fr(2896, 10000)
    lin = Fr(143, 100) * Fr(3322, 1000)
    check(slope > Fr(725, 10000), "linear gain")
    check(lin < Fr(4751, 1000), "square root loss")
    s = 70
    # log2(n+1) + 0.2896 < 13 at n = 4900
    check(4901 ** 100 < 2 ** 1227, "log2(4901) < 12.27")
    check(Fr(725, 10000) * s * s - Fr(4751, 1000) * s > Fr(1227, 100) + Fr(2896, 10000),
          "tail inequality at n = 4900")
    # derivative in s=sqrt(n): 0.145 s - 4.751 - 3/s > 0 at s = 70 (3 > 2/ln 2)
    check(Fr(145, 1000) * s - Fr(4751, 1000) - Fr(3, s) > 0, "tail derivative")
    check(Fr(51, 50) * 4900 < 131 * 132 // 2, "finite range reaches the tail")
    # asymptotic constant 41/40, z = 2/21
    z = Fr(2, 21)
    check((1 - z) / z == Fr(19, 2) and 1 / (1 - 2 * z) == Fr(21, 17), "z = 2/21 data")
    check(2 * Fr(41, 40) * Fr(1, 40) == Fr(5125, 100000), "2(1+d)d at d = 1/40")
    check(Fr(22639, 100000) ** 2 > Fr(5125, 100000), "sqrt(0.05125) < 0.22639")
    e = 22639 - 1250
    check(e == 21389, "exponent 0.21389")
    check(19 ** e * 21 ** 100000 < 2 ** (100000 + e) * 17 ** 100000,
          "0.21389 log2(19/2) + log2(21/17) < 1")
    z = Fr(1, 11)
    check((1 - z) / z == 10 and 1 / (1 - 2 * z) == Fr(11, 9), "z = 1/11 data")
    # coefficient bound N(M,n) <= z^-M (1-z)^(M+1) (1-2z)^-(n+1), spot checks
    for n in (20, 44, 80):
        for M in range(1, 13):
            check(N_binom(M, n) <= z ** (-M) * (1 - z) ** (M + 1) * (1 - 2 * z) ** (-(n + 1)),
                  "coefficient bound spot check")


# ---------------------------------------------------------------- Section 6
def section_sphere():
    for k in range(2, 60):
        check(max(p * (k - p) for p in range(k + 1)) == k * k // 4,
              "max dim Gr(p,k) = floor(k^2/4)")
    for d in range(1, 400):
        k = ceil_2sqrt(d)
        check(k * k // 4 >= d and (k - 1) ** 2 // 4 < d,
              "least k with floor(k^2/4) >= d is ceil(2 sqrt d)")


def table(rows):
    print("Exclusions obtained from Theorem A (T = k(k+1)/2):")
    print("  k     T   every n >= this value needs size >= k+1")
    for k, T, n in rows:
        print("%3d %5d   %5d" % (k, T, n))
    print("Bounds for selected n:")
    print("  n   T(k)>=n+1 bound   new lower   known upper")
    excl = {k: n for k, _, n in rows}
    for n in (44, 45, 54, 65, 77, 90, 104, 119, 152, 168, 189, 371, 400, 460, 500, 627):
        old = 1
        while old * (old + 1) // 2 < n + 1:
            old += 1
        new = old
        while new in excl and n >= excl[new]:
            new += 1
        print("%4d %10d %15d %13d" % (n, old, new, ceil_2sqrt(n - 2)))


def main():
    section_setup()
    section_upper()
    section_lemma()
    section_count()
    rows = section_finite()
    section_tails()
    section_sphere()
    for g in sorted(COUNT):
        print("ok %8d  %s" % (COUNT[g], g))
    table(rows)
    print("TOTAL CHECKS", sum(COUNT.values()))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
