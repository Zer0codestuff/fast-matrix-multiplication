"""Exact verification of a differential inequality on a unitary flow."""

from fractions import Fraction as F
from math import comb, factorial, lcm
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled")

D = F(100, 143)
T = F(241, 50)
N = 64
H = T/N
SCALE = 10**11
PREC = 10**14
DATA = Path(__file__).with_name("flow.txt")


def moment(j):
    """Integral of s^(2j) against the one-dimensional marginal."""
    return sum(c*(-1)**i*comb(m, i)*2/(2*j+2*i+1)
               for m, c in [(2, F(3, 16)*F(18, 25)), (3, F(5, 32)*F(7, 25))]
               for i in range(m+1))


def kernel(t):
    assert 0 <= t <= T
    k = sum((-1)**j*t**(2*j+1)*moment(j)/factorial(2*j) for j in range(18))
    return F((k*PREC)//1, PREC)


def kernel_error():
    assert moment(0)*T**37/factorial(36) < F(1, PREC)
    return T*((3+T)*moment(1)*H**3/192+F(4, PREC))


def positive(a):
    """Fraction-free elimination, with positive leading principal minors."""
    n = len(a)
    scale = lcm(*(x.denominator for row in a for x in row))
    m = [[int(x*scale) for x in row] for row in a]
    assert all(len(row) == n for row in m)
    assert all(m[i][j] == m[j][i] for i in range(n) for j in range(i))
    previous = 1
    for k in range(n):
        pivot = m[k][k]
        assert pivot > 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                m[i][j], rem = divmod(pivot*m[i][j]-m[i][k]*m[k][j], previous)
                assert rem == 0
        previous = pivot


def symmetric(values, n):
    out = [[0]*n for _ in range(n)]
    assert len(values) == n*(n+1)//2
    for j in range(n):
        for i in range(j+1):
            out[i][j] = out[j][i] = values[j*(j+1)//2+i]
    return out


def evaluate(controls, x):
    n = len(controls)-1
    weights = [comb(n, j)*x**j*(1-x)**(n-j) for j in range(n+1)]
    return [sum(c*w for c, w in zip(row, weights)) for row in zip(*controls)]


def inverse():
    """Inverse Bernstein collocation matrix at 0,1/5,...,1."""
    ident = [[int(i == j) for j in range(6)] for i in range(6)]
    m = [evaluate(ident, F(i, 5))+ident[i] for i in range(6)]
    for j in range(6):
        m[j] = [x/m[j][j] for x in m[j]]
        for i in range(6):
            if i != j:
                m[i] = [x-m[i][j]*y for x, y in zip(m[i], m[j])]
    assert [row[:6] for row in m] == ident
    return [row[6:] for row in m]


def linear(*terms):
    out = {}
    for c, v in terms:
        for i, a in v.items():
            out[i] = out.get(i, 0) + c*a
    return out


def form(t, k, v, dv, eq, moving, cap, high, gap):
    """Return twice the two coefficient matrices after subtracting the tests."""
    (a, e, u, da, de, du, ha, he, jf, mem, hm,
     f, df, hf, ja, je, ju, jm) = [{i: 1} for i in range(18)]
    X = [a, e, u, mem]
    DX = [da, de, du, linear((k, a))]
    HX = [ha, he, linear((1, da), (1, de), (1, du), (-1, ha), (-1, he)), hm]
    JX = [ja, je, ju, jm]
    S = linear((1, ja), (1, je), (1, ju))
    m = [[0]*18 for _ in range(18)]

    def add(c, x, y):
        for i, b in x.items():
            for j, d in y.items():
                m[i][j] += c*b*d
                m[j][i] += c*b*d

    for w in X[:3]:
        add(dv[0], w, w)
    for i, w in enumerate([e, u, mem], 1):
        add(dv[i], w, w)
        add(2*v[i], w, DX[i])
    add(dv[4], a, mem)
    add(v[4], da, mem)
    add(v[4]*k, a, a)
    for j, i in enumerate((0, 1, 3), 5):
        add(t*dv[j], X[i], jf)
        add(t*v[j], DX[i], jf)
        add(t*v[j], JX[i], df)
        add(v[j], HX[i], e)
        if i == 1:
            add(v[j], f, hf)
        add(-t*v[j], HX[i], jf)
        add(-t*v[j], JX[i], hf)

    # Orthogonal angular sectors, isometry on the first modes.
    it = iter(eq)
    for x in [a, da, mem]:
        for y in [e, de, u, du]:
            add(next(it), x, y)
    for x in [e, de]:
        for y in [u, du]:
            add(next(it), x, y)
    for x, y, z, w in [(f, f, e, e), (df, df, de, de), (f, df, e, de)]:
        c = next(it)
        add(c, x, y)
        add(-c, z, w)
    add(next(it), f, hf)
    for j in range(4):
        for i in range(j+1):
            c = next(it)
            add(c, X[i], HX[j])
            add(c, X[j], HX[i])
    for i in range(4):
        c = next(it)
        add(c, X[i], jf)
        add(-c, JX[i], f)
    assert next(it, None) is None
    for c, w in zip(moving, (f, df)):
        add(t*c, S, w)
        add(-c, f, w)

    # Angular high modes, derivative cap and the integer angular spectrum.
    add(-high*t*t, S, S)
    add(high, f, f)
    add(4*high, u, u)
    w = X+[f]
    even = HX+[jf]
    odd = JX+[hf]
    for i, row in enumerate(symmetric(cap, 5)):
        for j, c in enumerate(row):
            if (i == 4) == (j == 4):
                add(-D*D*c, w[i], w[j])
            add(c, even[i], even[j])
            add(c, odd[i], odd[j])
    w = [a, e, mem, f]
    R = [linear((-t, ja)), linear((1, f), (-t, je)),
         linear((-t, jm)), linear((1, e), (-t, jf))]
    for i, row in enumerate(symmetric(gap, 4)):
        for j, c in enumerate(row):
            if (i == 3) == (j == 3):
                add(-c, R[i], R[j])
            else:
                add(c, R[i], w[j])
    assert not any(m[i][j] for i in range(11) for j in range(11, 18))
    return [row[:11] for row in m[:11]], [row[11:] for row in m[11:]]


def certificate():
    inv = inverse()
    lines = DATA.read_text().splitlines()
    assert len(lines) == N
    initial = last = None
    for index, line in enumerate(lines):
        it = iter(map(int, line.split()))

        def controls(degree, size):
            return [[next(it) for _ in range(size)] for _ in range(degree+1)]

        p = controls(2, 8)
        eq = controls(5, 34)
        moving = controls(4, 2)
        cap = controls(5, 15)
        high = controls(3, 1)
        gap = controls(3, 10)
        assert next(it, None) is None
        if index == 0:
            initial = F(p[0][0], SCALE)
        else:
            assert p[0] == last
        last = p[-1]
        for rows, size in [(cap, 5), (high, 1), (gap, 4)]:
            for row in rows:
                positive(symmetric(row, size))
        dp = [[2*(b-a)/H for a, b in zip(left, right)] for left, right in zip(p, p[1:])]
        l = index*H
        y0, y1, y2 = [kernel(l+j*H/2) for j in range(3)]
        kp = [[y0], [2*y1-(y0+y2)/2], [y2]]
        samples = []
        for j in range(6):
            x = F(j, 5)
            samples.append(form(l+x*H, evaluate(kp, x)[0], evaluate(p, x), evaluate(dp, x),
                                evaluate(eq, x), evaluate(moving, x), evaluate(cap, x),
                                evaluate(high, x)[0], evaluate(gap, x)))
        for block, n in enumerate((11, 7)):
            for coeff in inv:
                positive([[sum(c*z[block][i][j] for c, z in zip(coeff, samples))
                           for j in range(n)] for i in range(n)])
    assert last == [0, 0, 0, SCALE, 0, 0, 0, 0]
    return initial


if __name__ == "__main__":
    value = certificate()
    error = kernel_error()
    assert value == F(72344909, 2000000000)
    assert error < F(21, 10**7)
    assert value > F(19019, 100000)**2
    print("Bernstein matrices checked", 2*6*N)
    print("Initial potential", value)
    print("Kernel error, upper bound in trillionths", error*10**12//1+1)
