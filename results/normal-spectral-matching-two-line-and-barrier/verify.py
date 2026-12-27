"""Exact arithmetic certificates. Run with python3 -B verify.py."""

if not __debug__:
    raise SystemExit("Assertions required. Remove -O or -OO.")

from fractions import Fraction as F
from math import factorial as fac, isqrt

Q = 1 << 60


def ceilroot(x):
    return F(isqrt(x.numerator * Q * Q // x.denominator) + 1, Q)


def down(x, q=10**12):
    return x.numerator * q // x.denominator


def bessel(n, t, m):
    # Return an upper bound on the absolute value.
    assert t * t < 4 * (m + 1) * (m + n + 1)
    u = F(t, 2) ** n / fac(n)
    v = u
    for j in range(1, m + 2):
        u *= F(-t * t, 4 * j * (j + n))
        if j <= m:
            v += u
    return abs(v) + abs(u)


def mass(n, p):
    return min(
        F(t ** (n - p + 1), 2**n * fac(n) * (n - p + 1))
        + ceilroot(F(1, 2 * n * (2 * p - 2) * t ** (2 * p - 2)))
        for t in range(1, 32)
    )


def poly_int(c):
    # One denominator for Horner evaluation.
    from math import gcd

    q = 1
    for a in c:
        q = q // gcd(q, a.denominator) * a.denominator
    return [int(a * q) for a in reversed(c)], q


def eval_int(c, x):
    v = 0
    for a in c:
        v = v * x + a
    return v


def upper():
    d = F(100, 189)
    H, T, M = 120, 224, 360
    eta = d / H
    A = [
        1545712,
        -914918,
        646927,
        -489226,
        378753,
        -293239,
        224553,
        -167945,
        118730,
        -76409,
        40566,
        -13504,
    ]
    B = [
        (4 + 2 * j, F(8 * (j + 1) * (j + 2) * (j + 3) * a, 10**6))
        for j, a in enumerate(A)
    ]
    variation = sum(abs(a) * (mass(n - 1, 3) + (n + 3) * mass(n, 4)) for n, a in B)
    assert variation < 35
    J = [bessel(j, T, M) for j in range(B[-1][0] + 1)]

    def tail(n):
        S = J[0] ** 2 + 2 * sum(j * j for j in J[1:n]) + J[n] ** 2
        return ceilroot(S / (8 * n * T**4))

    debit = sum(
        abs(a) * min(tail(n), J[n - 1] / T**3 + (d + F(abs(n - 4), T)) * tail(n - 1))
        for n, a in B
    )
    print("Tail debit in trillionths, rounded up", 1 + down(debit), flush=True)
    # Integrate each truncated series and combine before evaluation.
    co = [F(0)] * (M + len(B) + 1)
    err = F(0)
    for n, a in B:
        u = a / F((2 * H) ** n * fac(n)) * H**2
        for j in range(M + 1):
            p = n + 2 * j - 2
            co[p // 2] += u / p
            u /= -4 * H * H * (j + 1) * (j + n + 1)
        assert T * T < 4 * (M + 2) * (M + n + 2)
        err += abs(u) * (H * T) ** (p + 2) / (p + 2)
    assert err < F(1, Q)
    c, q = poly_int(co)
    w = []
    last = 0
    for i in range(1, H * T + 1):
        v = eval_int(c, i * i) * Q // q
        w.append(v - last)
        last = v
    assert sum(map(abs, w)) < F(7, 5) * Q
    N = 4 // eta + 2
    assert N * eta < 5
    assert F(5**42, fac(42)) < F(1, Q)
    cos = [
        down(sum((-1) ** k * (j * eta) ** (2 * k) / fac(2 * k) for k in range(21)), Q)
        for j in range(N + 1)
    ]
    v = [0] * (N + 1)
    for a in reversed(w):
        p = [v[0]] + v + [v[-1]]
        v = [a * b + min(x, y, z) for b, x, y, z in zip(cos, p, p[1:], p[2:])]
    cost = F(v[0] + min(v[0], v[1]), 2 * Q**2)
    loss = F(35, 8 * H**2) * d + F(4 * H * T, Q) + F(7, 5) * (eta**2 / 8 + F(2, Q))
    print(
        "DP costs",
        v[:2],
        "cost, loss, surplus in trillionths rounded down",
        down(cost),
        down(loss),
        down(cost - loss - debit),
        flush=True,
    )
    assert cost - loss - debit > F(1, 10000)


def barrier_data():
    r = list(map(F, [1, F(5, 4), F(3, 2), F(7, 4), 2, F(9, 4), F(5, 2)])) + list(
        map(F, range(3, 16))
    )
    a = [
        F(x, 10**9)
        for x in [
            1718592000,
            -610861575,
            -88806333,
            -42635831,
            0,
            10335863,
            57633485,
            -39741436,
            3853272,
            -4159617,
            0,
            -1598723,
            -92103,
            -820027,
            -188472,
            -388370,
            -101713,
            -267519,
            17531,
            -770400,
        ]
    ]
    a[-1] = (-1 - sum(w * (q * q - 1) for w, q in zip(a[:-1], r))) / (r[-1] ** 2 - 1)
    a[0] = 1 - sum(a[1:])
    return r, a


def barrier():
    r, a = barrier_data()
    d = F(61, 100)
    assert sum(a) == 1 and sum(w * x * x for w, x in zip(a, r)) == 0
    assert min(r) == 1 and max(r) == 15

    def moment(j):
        return sum(abs(w) * x**j for w, x in zip(a, r))

    c = -sum(w * x**4 for w, x in zip(a, r)) / 64
    e = moment(6) / 2304
    s = F(1, 8)
    assert c > e * s * s and (c + e * s * s) * s**4 < 1
    assert (4 * c + 6 * e * s * s) ** 2 * s * s / d**2 < (c - e * s * s) * (
        2 - (c + e * s * s) * s**4
    )
    H, T, M = 256, 16, 390
    tail = sum(
        abs(w) * x * ceilroot(bessel(0, T * x, M) ** 2 + bessel(1, T * x, M) ** 2) / d
        for w, x in zip(a, r)
    )
    assert tail < F(91, 100)
    err = moment(0) * F((15 * T) ** (2 * M + 2), 4 ** (M + 1) * fac(M + 1) ** 2)
    assert (15 * T) ** 2 < 4 * (M + 2) ** 2 and (1 + 2 * (M + 1) / d) * err < F(1, Q)
    # h(i/H) and h'(i/H), with a shared denominator.
    u = a[:]
    co = []
    for j in range(M + 1):
        co.append(sum(u))
        u = [-w * x * x / (4 * H * H * (j + 1) ** 2) for w, x in zip(u, r)]
    pol, q = poly_int(co)
    der = [(2 * M - 2 * k) * v * H for k, v in enumerate(pol[:-1])]
    pad = (moment(2) + moment(3) / d) / (8 * H**2) + F(1, Q)
    assert 0 < pad < 1
    lim = down(((1 - pad) * q * d.numerator) ** 2, 1)
    for i in range(H // 8, H * T + 1):
        h = eval_int(pol, i * i)
        g = eval_int(der, i * i) * i
        assert (h * d.numerator) ** 2 + (g * d.denominator) ** 2 < lim
    print("Planar obstruction certified for speed 61/100.")


def times():
    b, c = F(296277, 500000), F(74553, 200000)
    assert (1 - c) ** 2 - b * b > F(1, 25)

    def atan(k):
        a = sum(F((-1) ** j, (2 * j + 1) * k ** (2 * j + 1)) for j in range(180))
        return a, a + F(1, 361 * k**361)

    u, v = atan(5)
    w, x = atan(239)
    pl, ph = 16 * u - 4 * x, 16 * v - 4 * w
    assert 3 < pl < ph < 4 and F(120 * 239 - 119, 119 * 239 + 120) == 1
    # Integrate 2/sqrt(P) on [0,1] by an enclosing binomial polynomial.
    from math import comb

    P = [1 - b * b, -4 * c, 2 * (1 - b * b) + 4 * c * c, -4 * c, 1 - b * b]
    low = high = F(0)
    for i in range(48):
        h = F(1, 96)
        z = (2 * i + 1) * h
        p = [
            sum(P[j] * comb(j, k) * z ** (j - k) * h**k for j in range(k, 5))
            for k in range(5)
        ]
        assert p[0] > 0
        a = [x / p[0] for x in p[1:]]
        rho = sum(map(abs, a))
        assert rho < 1
        power = [F(1)]
        total = F(0)
        for k in range(21):
            total += F((-1) ** k * comb(2 * k, k), 4**k) * sum(
                val / (i + 1) for i, val in enumerate(power) if i % 2 == 0
            )
            out = [F(0)] * (len(power) + 4)
            for i, val in enumerate(power):
                for j, u in enumerate(a, 1):
                    out[i + j] += val * u
            power = out
        err = rho**21 / (1 - rho)
        assert total > err
        scale = 10**36
        root = isqrt(p[0].numerator * scale**2 // p[0].denominator)
        assert root > 0
        low += F(down(4 * h * (total - err) * scale / (root + 1), scale), scale)
        high += F(1 + down(4 * h * (total + err) * scale / root, scale), scale)
    T0, T1 = 2 * low / ph, 2 * high / pl
    print("pi and T times 10^22 rounded down", down(pl, 10**22), down(T0, 10**22))
    assert 2 < T0 < T1 < 3 and down(pl, 10**22) == down(ph, 10**22)
    assert down(T0, 10**22) == down(T1, 10**22)
    return b, c, F(down(T0, 10**22), 10**22), pl, ph


def lower():
    b, c, R, pl, ph = times()
    assert ph - pl < F(1, 10**200)
    assert R == F(26337525286023148827872, 10**22)
    assert (1 - b * b) * R**2 > 1 and 2 < R < 3
    assert 4 * c * 125 < 200 and 3 * 200 * 3 <= 1800
    M, D, K, L, N = 10**50, 10**180, 2048, 10**95, 10**500
    # Value and first derivative errors for the polynomial phase.
    delta = F(1, 10**25)
    sample = F(2000, D) + ph - pl
    coeff = sample + F(4 * (2 + 4 * M), D)
    phase = 200 * delta + F(4 * 8, M * delta) + 2 * M * M * coeff
    eps = F(1, 10**20)
    assert phase < eps and 4 * eps + F(2, 10**22) < F(1, 10**19)
    assert 4 + eps < 5
    # Approximation by the polar factor and freezing on local windows.
    tau = F(2 * 5 ** (K + 1), fac(K + 1))
    assert sum(F(5**k, fac(k)) for k in range(13)) + 2 * F(5**13, fac(13)) < 200
    assert tau < F(1, 10**3000)
    assert 4 * (K + 1) < L and 4 * L * tau < F(1, 10**100)
    width = 2 * K * M + 1
    assert 10 * width < L and 10 * L < N
    assert 4 * N * 5 * tau < F(1, 10**100)
    assert 4 * c * R < 8 and c * R < 2
    assert F(2 * 4 * 2 * L * 5 * 2, N) < F(200 * L, N)
    assert F(2 * 4 * 2 * L * 2, N) < F(200 * L, N)
    # Use integer arithmetic even when the ratio is very small.
    frozen = F(2 * 2 * 5 * L * 200 * L * 200, N) + F(5 * 200 * L, N) + 50 * L * tau
    assert frozen < F(1, 10**100)
    small = F(1, 10**100)
    normcap = R + F(1, 10**18)
    assert (R + F(1, 10**19) + 2 * small) ** 2 * F(L, L - 2 * width) < (
        normcap - small
    ) ** 2
    goal = F(10373054176426, 10**13)
    assert 1 + ((b + c) * R) ** 2 > (goal * normcap) ** 2
    assert goal > F(20000000, 19281027)
    assert ph / 40000 < F(1, 10**4)
    assert F(2, 1) > (F(1414, 1000) * (1 + F(1, 10**4))) ** 2
    assert F(61, 100) * ph < 2
    print("Finite algebraic construction certified. C_normal > 1.0373054176426.")


if __name__ == "__main__":
    lower()
    barrier()
    upper()
