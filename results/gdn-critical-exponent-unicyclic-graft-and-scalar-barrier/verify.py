"""Exact verifier for PROOF.md (MF-15, sharp exponents on classes of GDN matrices).

Standard library only, deterministic, no network. Every decision is made with
integers, Fractions or outward rounded rational intervals. Finite checks
illustrate and test the lemmas; the statements for all n are proved in PROOF.md.
Run: python3 -IB verify.py
"""
import sys

if not __debug__:
    sys.stderr.write("verify.py must not be run with -O or -OO: assertions are required\n")
    raise SystemExit(2)

import random
from fractions import Fraction as F
from math import isqrt

RNG = random.Random(20261227)
LOG = []


def done(name, count):
    LOG.append((name, count))
    print("PASS  %-66s %6d checks" % (name, count))


# ---------------------------------------------------------------- matrices
def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def mul(A, B):
    cols = list(zip(*B))
    return [[sum((x * y for x, y in zip(r, c) if x and y), F(0)) for c in cols] for r in A]


def power(A, k):
    R, B = eye(len(A)), A
    while k:
        if k & 1:
            R = mul(R, B)
        B = mul(B, B)
        k >>= 1
    return R


def inverse(A):
    n = len(A)
    M = [list(r) + e for r, e in zip(A, eye(n))]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c])
        M[c], M[p] = M[p], M[c]
        q = M[c][c]
        M[c] = [x / q for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                t = M[r][c]
                M[r] = [x - t * y for x, y in zip(M[r], M[c])]
    return [r[n:] for r in M]


def shift(A, s):
    return [[x + (s if i == j else 0) for j, x in enumerate(r)] for i, r in enumerate(A)]


def K(A, m, s):
    """K_m = A^(m+1) (A+sI)^(-1), exact, m >= -1."""
    return mul(power(A, m + 1), inverse(shift(A, s)))


def nonneg(A):
    return all(x >= 0 for r in A for x in r)


def faddeev(A):
    """Characteristic polynomial (descending) and adj(zI-A)=sum z^(n-1-k) B_k."""
    n = len(A)
    c, B, M = [F(1)], [eye(n)], eye(n)
    for k in range(1, n + 1):
        AM = mul(A, M)
        ck = -sum(AM[i][i] for i in range(n)) / k
        c.append(ck)
        M = shift(AM, ck)
        if k < n:
            B.append(M)
    assert all(x == 0 for r in M for x in r)  # Cayley-Hamilton
    return c, B


def ev(p, x):
    v = F(0)
    for a in p:
        v = v * x + a
    return v


# ------------------------------------------------------ real root isolation
def sturm_count(p, a, b):
    """Number of distinct real roots of p in (a,b]."""
    def trim(q):
        while q and q[0] == 0:
            q = q[1:]
        return q
    d = len(p) - 1
    seq = [trim(p), [p[i] * (d - i) for i in range(d)]]
    while len(seq[-1]) > 1:
        r = list(seq[-2])
        q = seq[-1]
        while len(r) >= len(q):
            t = r[0] / q[0]
            r = [x - t * (q[i] if i < len(q) else 0) for i, x in enumerate(r)][1:]
        r = trim(r)
        if not r:
            break
        g = max(abs(x) for x in r)
        seq.append([-x / g for x in r])

    def var(x):
        s = [v for v in (ev(q, x) for q in seq) if v]
        return sum(1 for u, v in zip(s, s[1:]) if (u > 0) != (v > 0))
    return var(a) - var(b)


def isolate(p, bits=260):
    """Rational enclosures of all roots; None unless all are simple and positive."""
    n = len(p) - 1
    top = 1 + max(abs(x) for x in p[1:])
    if sturm_count(p, F(0), top) != n:
        return None
    stack, out = [(F(0), top, n)], []
    while stack:
        a, b, k = stack.pop()
        if k == 0:
            continue
        if k == 1 and a > 0:
            out.append((a, b))
            continue
        m = (a + b) / 2
        left = sturm_count(p, a, m)
        stack += [(a, m, left), (m, b, k - left)]
    res = []
    for a, b in sorted(out):
        fb = ev(p, b)
        if fb == 0:
            res.append((b, b))
            continue
        while (b - a) * 2 ** bits > a:
            m = (a + b) / 2
            # keep endpoints short: round m to a dyadic number inside (a,b)
            q = 1
            while (b - a) * q < 4:
                q *= 2
            m = F(round(m * q), q)
            fm = ev(p, m)
            if fm == 0:
                a = b = m
                break
            if (fm > 0) == (fb > 0):
                b = m
            else:
                a = m
        res.append((a, b))
    return res


# ------------------------------------------------------------- intervals
def rnd(lo, hi, bits=400):
    def e(x):
        return x.numerator.bit_length() - x.denominator.bit_length() if x else 0
    k = bits - max(e(lo), e(hi))
    if k > 0:
        q = 2 ** k
        return F((lo * q).__floor__(), q), F((hi * q).__ceil__(), q)
    return lo, hi


def iadd(x, y):
    return x[0] + y[0], x[1] + y[1]


def imul(x, y):
    v = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
    return rnd(min(v), max(v))


def iev(p, x):
    v = (F(0), F(0))
    for a in p:
        v = iadd(imul(v, x), (a, a))
    return v


def idiv(x, y):
    assert y[0] > 0 or y[1] < 0
    return imul(x, (1 / y[1], 1 / y[0]))


def isqrt_iv(x, bits=400):
    def lo(v):
        q = 4 ** bits
        return F(isqrt((v * q).__floor__()), 2 ** bits)
    return lo(x[0]), lo(x[1]) + F(1, 2 ** bits)


def half_power(x, twice_t):
    """x^(twice_t/2) for a positive interval."""
    k, odd = divmod(twice_t, 2)
    v = (x[0] ** k, x[1] ** k)
    return imul(v, isqrt_iv(x)) if odd else rnd(*v)


class Spec:
    """Certified spectral data of a rational matrix with simple positive spectrum."""

    def __init__(self, A, bits=260):
        self.n = len(A)
        self.p, self.B = faddeev(A)
        self.roots = isolate(self.p, bits)
        if self.roots is not None:
            n = self.n
            self.dp = [self.p[i] * (n - i) for i in range(n)]

    def entry(self, i, j, twice_t):
        num = [B[i][j] for B in self.B]
        tot = (F(0), F(0))
        for x in self.roots:
            c = idiv(iev(num, x), iev(self.dp, x))
            tot = iadd(tot, imul(c, half_power(x, twice_t)))
        return tot


# --------------------------------------------------------- families
def colbrook(n, eps):
    m = n - 2
    A = [[F(0)] * n for _ in range(n)]
    for i in range(m):
        A[i][i] = (i + 1) * eps
        A[i][i + 1] = eps
    A[m][m], A[m + 1][m + 1], A[m][m + 1], A[m + 1][0] = F(1), F(2), F(1), F(1, 4)
    return A


def gdn_scaled(D, N):
    """D + c N with c rational so that the spectrum is certified simple positive."""
    n, c = len(D), F(1)
    for _ in range(60):
        A = [[c * N[i][j] + (D[i] if i == j else 0) for j in range(n)] for i in range(n)]
        p, _B = faddeev(A)
        top = 1 + max(abs(x) for x in p[1:])
        if p[-1] != 0 and sturm_count(p, F(0), top) == n:
            return A
        c /= 2
    raise AssertionError("no admissible scaling")


def rand_q(lo, hi):
    return F(RNG.randint(lo, hi), RNG.choice((1, 2, 3, 5, 7)))


def distinct_loops(n, scale=1):
    vals = RNG.sample(range(1, 12 * n), n)
    return [F(v, scale) * RNG.choice((F(1), F(1, 10), F(1, 200))) + F(v, 10 ** 6) for v in vals]


def cyclic(n):
    N = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        N[i][(i + 1) % n] = rand_q(1, 40)
    return gdn_scaled(distinct_loops(n), N)


def lollipop(p, g, small_core=False):
    """Vertices 0..p-1 path, attachment p, cycle p -> p+1 -> ... -> n-1 -> p."""
    n = p + g
    N = [[F(0)] * n for _ in range(n)]
    for i in range(p):
        N[i][i + 1], N[i + 1][i] = rand_q(1, 20), rand_q(1, 20)
    for i in range(p, n):
        N[i][i + 1 if i + 1 < n else p] = rand_q(1, 40)
    D = distinct_loops(n)
    if small_core:
        D[p] /= 1000
    return gdn_scaled(D, N)


# --------------------------------------------------------- the checks
def dd(f, xs):
    t = [f(x) for x in xs]
    for k in range(1, len(xs)):
        t = [(t[i + 1] - t[i]) / (xs[i + k] - xs[i]) for i in range(len(t) - 1)]
    return t[0]


def h_complete(k, xs):
    """Complete homogeneous symmetric polynomial."""
    if k < 0:
        return F(0)
    row = [F(1)] + [F(0)] * k
    for x in xs:
        for r in range(1, k + 1):
            row[r] += x * row[r - 1]
    return row[k]


def check_divided_differences():
    c = 0
    for m in range(-1, 9):
        for _ in range(12):
            s = rand_q(1, 30)
            for k in range(0, m + 2):
                xs = [F(v, 7) for v in RNG.sample(range(0, 90), k + 1)]
                v = dd(lambda x: x ** (m + 1) / (x + s), xs)
                assert v >= 0
                c += 1
                if k == m + 1:
                    q = s ** (m + 1)
                    for x in xs:
                        q /= x + s
                    assert v == q
                    c += 1
    done("Lemma 2: divided differences of x^(m+1)/(x+s)", c)


def check_block_identity():
    c = 0
    for a in range(0, 6):
        for b in range(0, 6):
            m = a + b
            for _ in range(8):
                s, x, y = rand_q(1, 30), rand_q(1, 30), F(RNG.randint(1, 30), 11)
                if x == y:
                    continue
                lhs = dd(lambda z: z ** (m + 1) / (z + s), [x, y])
                rhs = sum((x ** (m - r) * y ** r / (x + s) for r in range(b)), F(0))
                rhs += sum((x ** r * y ** (m - r) / (y + s) for r in range(a)), F(0))
                rhs += s * x ** a * y ** b / ((x + s) * (y + s))
                assert lhs == rhs
                c += 1
    done("Lemma 6: block splitting identity", c)


def check_comparison():
    """psi alternates up to D-1 and is positive afterwards (Lemma 4, Theorem 5)."""
    c = 0
    for n in range(3, 8):
        for _ in range(2):
            A = cyclic(n)
            P = [power(A, k) for k in range(2 * n + 4)]
            for s in (F(1, 50), F(3), F(400)):
                R = inverse(shift(A, s))
                for i in range(n):
                    for j in range(n):
                        d = (j - i) % n
                        path = [(i + q) % n for q in range(d + 1)]
                        w = F(1)
                        for q in range(d):
                            w *= A[path[q]][path[q + 1]]
                        xs = [A[v][v] for v in path]
                        D = d + n
                        base = F(1)
                        for x in xs:
                            base /= x + s
                        kap, kp = R[i][j], w * (-1) ** d * base
                        psi = [kap - kp]
                        for m in range(0, D + 4):
                            am = P[m][i][j]
                            hm = w * h_complete(m - d, xs)
                            assert am >= hm and (am == hm) == (m < D)
                            kap, kp = am - s * kap, hm - s * kp
                            psi.append(kap - kp)
                            if m >= d - 1:
                                assert kp >= 0
                        for m in range(0, D):
                            assert psi[m + 1] == -s * psi[m] != 0
                        assert all(v > 0 for v in psi[D:])  # levels m >= D-1
                        c += 1
    done("Lemma 4: comparison function on random cyclic matrices", c)


def check_cyclic_levels():
    c = neg = 0
    for n in range(3, 10):
        mats = [cyclic(n) for _ in range(3)] + [colbrook(n, F(1, 10 ** (2 * n)))]
        for A in mats:
            for s in (F(1, 10 ** 6), F(1, 30), F(1), F(7, 2), F(10 ** 4)):
                for m in (2 * n - 4, 2 * n - 3):
                    assert nonneg(K(A, m, s))
                    c += 1
        B = K(mats[-1], 2 * n - 5, F(3, 2))
        assert B[0][n - 3] < 0
        neg += 1
    done("Theorem 5: K_(2n-4) >= 0 on cyclic supports, n = 3..9", c)
    done("Theorem 5: level 2n-5 already fails for Colbrook's matrix", neg)


def check_lower_bound():
    c = 0
    for n in range(3, 8):
        S = Spec(colbrook(n, F(1, 10 ** (3 * n))), 60 * n)
        assert S.roots is not None and len(S.roots) == n
        assert S.entry(0, n - 3, 2 * (2 * n - 4) - 1)[1] < 0
        assert S.entry(0, n - 3, 2 * (2 * n - 4) + 1)[0] > 0
        c += 2
    done("Lower bound: certified negative entry at t = 2n-9/2, n = 3..7", c)


def symmetrizable(n):
    """Diagonal scaling of an exact Gram matrix of nonnegative vectors."""
    V = [[F(RNG.randint(0, 6)) for _ in range(n)] for _ in range(n)]
    G = [[sum(x * y for x, y in zip(V[i], V[j])) for j in range(n)] for i in range(n)]
    d = [rand_q(1, 9) for _ in range(n)]
    return [[d[i] * G[i][j] / d[j] for j in range(n)] for i in range(n)]


def small_gdn(n):
    N = [[rand_q(0, 9) if i != j else F(0) for j in range(n)] for i in range(n)]
    return gdn_scaled(distinct_loops(n), N)


def check_blocks():
    c = 0
    for sizes in ((1, 1, 1), (3, 1), (1, 4), (3, 3), (2, 3, 1), (4, 1, 2), (4, 4), (6, 1), (1, 5, 3)):
        for _ in range(2):
            n = sum(sizes)
            A = [[F(0)] * n for _ in range(n)]
            o, tot = 0, 0
            for k in sizes:
                if k == 1:
                    B, l = [[rand_q(0, 9)]], 1
                elif k <= 4:
                    B, l = small_gdn(k), 2 * k - 2
                else:
                    B, l = cyclic(k), 2 * k - 2
                tot += l
                for i in range(k):
                    for j in range(k):
                        A[o + i][o + j] = B[i][j]
                    for j in range(o + k, n):
                        A[o + i][j] = rand_q(0, 5)
                o += k
            assert tot - 2 <= 2 * n - 5
            for s in (F(1, 40), F(2), F(60)):
                assert nonneg(K(A, tot - 2, s)) and nonneg(K(A, 2 * n - 5, s))
                c += 2
    for n in range(2, 8):
        for _ in range(3):
            A = symmetrizable(n)
            for s in (F(1, 40), F(2), F(60)):
                assert nonneg(K(A, n - 2, s))
                c += 1
    for n, l in ((2, 0), (3, 2), (4, 4)):
        for _ in range(12):
            A = small_gdn(n)
            for s in (F(1, 40), F(2), F(60)):
                assert nonneg(K(A, l, s))
                c += 1
    done("Theorem 7: levels for block, symmetrizable and small matrices", c)


def check_reducible_lower():
    c = 0
    for n in range(4, 8):
        B = colbrook(n - 1, F(1, 10 ** (3 * n)))
        S = Spec(B, 60 * n)
        # A = [[B,u],[0,0]] with u = e_(n-3): (A^t)_(1,n) = (B^(t-1) u)_1, t = 2n-5-1/2
        A = [r + [F(int(i == n - 4))] for i, r in enumerate(B)] + [[F(0)] * n]
        for k in range(1, 4):
            assert power(A, k)[0][n - 1] == power(B, k - 1)[0][n - 4]
        assert S.entry(0, n - 4, 2 * (2 * n - 5) - 1 - 2)[1] < 0
        c += 4
    x = [(F(v), F(v)) for v in (1, 2, 3)]  # t = 1/2, second divided difference
    r = [half_power(v, 1) for v in x]
    v = iadd(iadd(imul(r[0], (F(1, 2),) * 2), imul(r[1], (F(-1),) * 2)), imul(r[2], (F(1, 2),) * 2))
    assert v[1] < 0
    done("Theorem 7: reducible lower bound 2n-5, n = 3..7", c + 1)


def check_lollipop():
    c = below = negeig = 0
    for p, g in ((1, 3), (2, 3), (3, 3), (4, 3), (1, 4), (2, 4), (1, 5), (2, 5), (1, 6), (0, 4)):
        n, D = p + g, 2 * p + g
        for sc in (False, True):
            A = lollipop(p, g, sc)
            B = [r[:p + 1] for r in A[:p + 1]]
            PA = PB = None
            for k in range(D + 3):
                PA = eye(n) if PA is None else mul(PA, A)
                PB = eye(p + 1) if PB is None else mul(PB, B)
                diff = PA[0][0] - PB[0][0]
                assert diff >= 0 and (diff == 0) == (k < D)
                c += 1
            thr = D - 1 if g % 2 else D
            assert thr <= 2 * n - 4 and thr == (2 * n - g - 1 if g % 2 else 2 * n - g)
            S = Spec(A)
            assert S.roots is not None
            for tt in range(2 * thr + 1, 2 * thr + 10, 2):
                assert S.entry(0, 0, tt)[0] > 0
                c += 1
    # Barritz's grafts of [[0,1,0],[0,7,1],[36,0,7]] : sharpness for g = 3
    B = [[F(0), F(1), F(0)], [F(0), F(7), F(1)], [F(36), F(0), F(7)]]
    eps = F(1, 10 ** 4)
    for n in range(3, 7):
        S = Spec(B, 120 * n)
        assert S.roots is not None
        assert S.entry(0, 0, 2 * (2 * n - 4) - 1)[1] < 0
        for tt in (1, 3, 5, 9):
            assert S.entry(0, 0, 2 * (2 * n - 4) + tt)[0] > 0
        below += 5
        if n > 3:  # the path block has a negative eigenvalue, the hard case of the proof
            q = faddeev([r[:n - 2] for r in B[:n - 2]])[0]
            negeig += sturm_count(q, -1 - max(abs(x) for x in q), F(0)) == 1
        d = inverse(B)[0][0]
        d = F(max(1, int(2 * d) + 1)) if d > 0 else F(1)
        k = len(B)
        B = [[d * eps, eps] + [F(0)] * (k - 1)] + [[F(int(i == 0))] + r for i, r in enumerate(B)]
        eps = eps ** 3
    assert negeig == 3
    done("Theorem 8: marked diagonal of path-plus-cycle supports", c)
    done("Theorem 8: sharpness from Barritz's grafts, n = 3..6", below)


def check_scalar():
    """Theorem 9: order-four scalar return sequences with arbitrarily late dips."""
    c = 0
    for M in (5, 7, 12, 20):
        al, be = F(5, 4) / 2 ** (M + 1), F(9, 10) / 2 ** M
        mu = (F(1), F(1, 2), F(1, 4))
        b = (al * be, -(al + be), F(1))
        assert F(1, 2 ** (M + 1)) < al < be < F(1, 2 ** M)
        # dip at M+1/2: y = 2^(-M) / sqrt 2 lies strictly between al and be
        y = imul((F(1, 2 ** M),) * 2, idiv((F(1), F(1)), isqrt_iv((F(2), F(2)))))
        assert al < y[0] and y[1] < be
        delta = F(1, 100 * 2 ** (2 * M))
        # with x = 1/z: 1-F(x) = 1 - delta*sum b_i mu_i/(x-mu_i) = P(x)/Q(x)
        def lin(q, r):
            return [u - r * v for u, v in zip(q + [F(0)], [F(0)] + q)]
        Q = [F(1)]
        for r in mu:
            Q = lin(Q, r)
        P = list(Q)
        for i in range(3):
            q = [F(1)]
            for j in range(3):
                if j != i:
                    q = lin(q, mu[j])
            for k in range(3):
                P[k + 1] -= delta * b[i] * mu[i] * q[k]
        roots = isolate(P, 200)
        assert roots is not None and len(roots) == 3
        dP = [P[i] * (3 - i) for i in range(3)]
        # sum phi(k) x^(-k) = Q/P, so c_l = Q(l)/(l P'(l)) and the fourth eigenvalue is 0
        co = [idiv(iev(Q, r), imul(r, iev(dP, r))) for r in roots]
        f = [None] + [delta * (F(1, 2 ** k) - al) * (F(1, 2 ** k) - be) for k in range(1, M + 8)]
        assert all(v > 0 for v in f[1:])
        ph = [F(1)]
        for k in range(1, M + 8):
            ph.append(sum(f[r] * ph[k - r] for r in range(1, k + 1)))
            t = (F(0), F(0))
            for a, r in zip(co, roots):
                t = iadd(t, imul(a, half_power(r, 2 * k)))
            assert t[0] <= ph[k] <= t[1] and ph[k] > 0
            c += 1
        t = (F(0), F(0))
        for a, r in zip(co, roots):
            t = iadd(t, imul(a, half_power(r, 2 * M + 1)))
        assert t[1] < 0
        c += 1
    done("Theorem 9: scalar relaxation fails at t = 5.5, 7.5, 12.5, 20.5", c)


def main():
    check_divided_differences()
    check_block_identity()
    check_comparison()
    check_cyclic_levels()
    check_lower_bound()
    check_blocks()
    check_reducible_lower()
    check_lollipop()
    check_scalar()
    print("ALL PASS: %d groups, %d exact checks" % (len(LOG), sum(k for _, k in LOG)))


if __name__ == "__main__":
    main()
