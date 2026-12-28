"""Exact algebraic checks for the sampling constructions and obstructions."""

import sys

if not __debug__:
    sys.exit(2)

from fractions import Fraction
from math import comb, gcd
from itertools import combinations

# Gaussian integers are pairs of Python integers. Matrices are row-major tuples.
I = (0, 1)
ONE = (1, 0)
ZERO = (0, 0)


def mul(a, b):
    x, y = a
    u, v = b
    return (x * u - y * v, x * v + y * u)


def conj(a):
    return (a[0], -a[1])


def scale(c, row):
    return tuple(mul(c, z) for z in row)


def add(*rows):
    return tuple((sum(a for a, _ in xs), sum(b for _, b in xs)) for xs in zip(*rows))


def sub(a, b):
    return add(a, scale((-1, 0), b))


def outer(a, b):
    return tuple(mul(conj(x), y) for x in a for y in b)


def square(a):
    return outer(a, a)


def rows(n, t):
    real = tuple((t**j, 0) for j in range(n))
    empty = (ZERO,) * n
    return real + empty, empty + real


def pauli(a, b):
    ab, ba = outer(a, b), outer(b, a)
    return sub(square(a), square(b)), add(ab, ba), scale(conj(I), sub(ab, ba))


def matrix_checks(m, d, rank):
    assert len(m) == d * d and any(x != ZERO for x in m)
    assert all(m[i*d+j] == conj(m[j*d+i]) for i in range(d) for j in range(d))
    if rank >= 2:
        assert sum(m[i*d+i][0] for i in range(d)) == 0
    # Fraction-free Gaussian elimination, using complex pivots.
    a = [m[i*d:(i+1)*d] for i in range(d)]
    r = 0
    for j in range(d):
        pivot = next((i for i in range(r, d) if a[i][j] != ZERO), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        for i in range(r+1, d):
            a[i] = sub(scale(a[r][j], a[i]), scale(a[i][j], a[r]))
        r += 1
        assert r <= rank
    assert r == rank


def independent(matrices):
    pivots = {}
    for matrix in matrices:
        row = [a for z in matrix for a in z]
        while True:
            j = next((k for k, x in enumerate(row) if x), None)
            assert j is not None
            if j not in pivots:
                pivots[j] = row
                break
            p = pivots[j]
            row = [p[j]*u-row[j]*v for u, v in zip(row, p)]
            g = gcd(*row)
            if g > 1:
                row = [u//g for u in row]


def even(n):
    d = 2*n
    family, real = [], []
    for t in range(2*n-1):
        a, b = rows(n, t)
        triple = pauli(a, b)
        family.extend(triple)
        real.extend(triple[:2])
    for t in range(2*n-3):
        a, b = rows(n, t)
        c, e = rows(n, t+1)
        m = sub(square(add(a, scale(I, c))), square(sub(b, scale(I, e))))
        residual = sub(sub(m, family[3*t]), family[3*t+3])
        # Every coefficient of the two-point imaginary correlation.
        for i in range(d):
            for j in range(d):
                u, v = i % n, j % n
                value = t**u*(t+1)**v - t**v*(t+1)**u if i//n == j//n else 0
                assert residual[i*d+j] == (0, value)
        family.append(m)
    assert len(family) == (3 if n == 1 else 4*d-6)
    assert len(real) == 2*d-2 and all(y == 0 for m in real for _, y in m)
    for m in family:
        matrix_checks(m, d, 2)
        assert m[0][0]+m[n*d+n][0] == 0
    independent(family)
    return len(family)


def single(d):
    power = lambda t: tuple((t**j, 0) for j in range(d))
    family = [square(power(t)) for t in range(2*d-1)]
    for t in range(2*d-3):
        m = square(add(power(t), scale(I, power(t+1))))
        diff = sub(sub(m, family[t]), family[t+1])
        assert diff == tuple((0, t**i*(t+1)**j-t**j*(t+1)**i)
                             for i in range(d) for j in range(d))
        family.append(m)
    assert len(family) == 4*d-4
    for m in family:
        matrix_checks(m, d, 1)
    independent(family)


def polynomial_checks(n):
    # Coefficients in ascending order, including all cancelled high terms.
    degrees = set()
    for a in range(n):
        for b in range(a+1, n):
            f = [(comb(b, j-a) if j >= a else 0) -
                 (comb(a, j-b) if j >= b else 0) for j in range(a+b+1)]
            assert f[-1] == 0 and f[-2] == b-a
            degrees.add(len(f)-2)
    assert degrees == set(range(2*n-3))
    assert {a+b for a in range(n) for b in range(n)} == set(range(2*n-1))
    # Laurent monomial keys are exponents of (s, Z, conjugate Z).
    result = {}
    for i, a in [(1, 1), (0, -1)]:
        for j, b in [((1, 1, 0), 1), ((0, 0, 1), 1)]:
            k = (i+j[0], j[1], j[2])
            result[k] = result.get(k, 0) + a*b
    assert result == {(2, 1, 0): 1, (1, 1, 0): -1, (1, 0, 1): 1, (0, 0, 1): -1}


def k_theory(n):
    alpha = bin(n).count("1")
    s = n-alpha
    # Solve (1+u/2)^(n+1) P = 2^(s-1) by triangular recurrence.
    coeff = [1 << (s-1)]
    for j in range(1, n+1):
        coeff.append(-sum(comb(n+1, i)*coeff[j-i] for i in range(1, j+1)))
    normalized = [Fraction(c, 1 << j) for j, c in enumerate(coeff)]
    assert normalized[-1] == Fraction((-1)**n*comb(2*n, n), 1 << (alpha+1))
    assert normalized[-1].denominator == 2
    assert 4*n-2*alpha+2 == 2*n+2*s+2
    if alpha == 1:
        assert 4*n-2*alpha+2 == 4*(n+1)-4
    if alpha == 2 and n % 2:
        assert 4*n-2*alpha+2 == 4*(n+1)-6


def real_obstruction(p):
    # Bit j encodes the coefficient of x^j in F_2[x].
    mask = (1 << (p+1))-1
    tangent = (1 << p) | 1
    tangent = (tangent ^ (tangent << 1)) & mask
    inv = 1
    for j in range(1, p+1):
        if (inv ^ (inv << 1) ^ (inv << p)) & (1 << j):
            inv |= 1 << j
    assert tangent == (1 << p)+3 and inv == (1 << p)-1
    # Reduce a^2 b (a+b)^(2p-2) using b^(p+1) = sum a^j b^(p+1-j).
    # All polynomials are homogeneous of degree 2p+1, indexed by b power.
    poly = sum((comb(2*p-2, j) % 2) << (j+1) for j in range(2*p-1))
    relation = (1 << (p+2))-1
    while poly.bit_length() > p+1:
        poly ^= relation << (poly.bit_length()-p-2)
    assert poly >> p == 1
    assert (comb(2*p-2, p-1)+comb(2*p-2, p)) % 2 == 1


class Poly(dict):
    """Sparse integral polynomials with sorted monomials."""

    def __init__(self, x):
        if isinstance(x, str):
            x = {(x,): 1}
        if isinstance(x, int):
            x = {(): x}
        super().__init__((k, v) for k, v in x.items() if v)

    def __add__(self, other):
        result = dict(self)
        for k, v in Poly(other).items():
            result[k] = result.get(k, 0) + v
        return Poly(result)

    __radd__ = __add__

    def __mul__(self, other):
        result = {}
        for k, v in self.items():
            for j, w in Poly(other).items():
                key = tuple(sorted(k+j))
                result[key] = result.get(key, 0) + v*w
        return Poly(result)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other


def pf(k):
    a, b, c, d, e, f = k
    return a*f-b*e+c*d


def eight():
    edges = [(i, j) for i in range(4) for j in range(i+1, 4)]
    paulis = [m for t in range(7) for m in pauli(*rows(4, t))]
    basis = [tuple(ONE if i == j else ZERO for i in range(8)) for j in range(8)]
    js = [add(*(pauli(basis[i+r], basis[j+r])[2] for r in (0, 4))) for i, j in edges]
    independent(paulis+js)
    extra = [sub(js[2], scale((2, 0), js[0])), sub(js[2], scale((2, 0), js[5])),
             sub(js[3], scale((2, 0), js[5])),
             sub(add(js[1], js[2], js[3], js[4]), scale((4, 0), js[5]))]
    independent(paulis+extra)
    for m in extra:
        matrix_checks(m, 8, 4)
    a, b, c, d, e, f, u, v, w, t = map(Poly, "abcdefuvwt")
    assert pf((t, b, 2*t, 2*t, -b, t)) == 5*t*t+b*b
    for degree in (1, 2, 3):
        size = 4-degree
        g = [[Poly("G%d%d" % (min(i, j), max(i, j))) for j in range(size)]
             for i in range(size)]
        if degree == 2:
            g = [[u, v], [v, w]]
        pairs = [(i, j) for i, j in edges if j <= degree]
        p = dict(zip(pairs, (a, b, c, d, e, f)))
        def shifted(i, j):
            return g[i][j] if 0 <= i < size and 0 <= j < size else Poly(0)
        k = tuple(sum(z*(shifted(i-r, j-s)-shifted(i-s, j-r))
                      for (r, s), z in p.items()) for i, j in edges)
        if degree == 1:
            assert k == tuple(a*z for z in (g[0][0], g[0][1], g[0][2], g[1][1]-g[0][2],
                                            g[1][2], g[2][2]))
        if degree == 2:
            assert k == (u*a, u*b+v*a, v*b, u*c+v*b+w*a, v*c+w*b, w*c)
            assert pf(k) == (u*w-v*v)*(a*c-b*b)
            assert (k[0]+k[5], k[1]-k[4], k[2]+k[3]) == (
                u*a+w*c, (u-w)*b+v*(a-c), u*c+w*a+2*v*b)
        if degree == 3:
            assert k == tuple(g[0][0]*x for x in (a, b, c, d, e, f))
    # Schur inequality after writing a=x^2, f=y^2, c=d+2r.
    x, y, r = map(Poly, "xyr")
    assert (b*y+e*x)*(b*y+e*x)-4*b*e*x*y == (b*y-e*x)*(b*y-e*x)
    assert pf((x*x, b, d+2*r, d, e, y*y)) == (x*y-d)*(x*y-d)+2*d*(x*y+r)-b*e
    assert pf((f, -e, d, c, -b, a)) == pf((a, b, c, d, e, f))
    assert pf((a, b, c, -c, b, -a)) == -a*a-b*b-c*c
    # Change of variables on the trace-one disk, clearing denominator two.
    A, D, alpha, beta, s = map(Poly, "ADhks")
    aa, cc = A+D, A-D
    U, W = 1+alpha, 1-alpha
    assert U*aa+W*cc == 2*(A+alpha*D)
    assert (U-W)*b+beta*(aa-cc) == 2*(alpha*b+beta*D)
    assert U*cc+W*aa+2*beta*b == 2*(A-alpha*D+beta*b)
    assert beta*beta-alpha*(-s*alpha) == beta*beta+s*alpha*alpha
    # The explicit contraction of the line on the boundary of the disk.
    assert (1+alpha)*(1+alpha)+2*beta*beta+(1-alpha)*(1-alpha) == 2*(1+alpha*alpha+beta*beta)
    assert (x*x+y*y)+(x*x-y*y) == 2*x*x
    assert (x*x+y*y)-(x*x-y*y) == 2*y*y
    assert (x*x)*(y*y)-(x*y)*(x*y) == Poly(0)
    print("Dimension eight: 25 independent matrices, ambiguity formulas and disk obstruction passed")


def plus(*terms):
    return tuple(map(sum, zip(*terms)))


def times(x, z):
    return (x*z[0], x*z[1])


def cubic():
    b, eps, r = Fraction(1, 4), Fraction(1, 5), Fraction(3, 2)
    c = (2, 1)
    columns = [(ONE, (0, -2), ZERO, ZERO), (ZERO, ZERO, (2, -1), ZERO),
               (ZERO, (2, -1), ZERO, ZERO), ((2, -1), ZERO, ZERO, ZERO),
               ((1, 2), ZERO, (-1, 0), ZERO), (ZERO, ZERO, ZERO, (2, 0)),
               (ZERO, ZERO, ZERO, (0, 2))]
    independent(columns)
    for f in columns:
        assert mul(c, plus(f[2], times(eps*b, f[1]), times(eps, f[0])))[1] == 0

    def project(p):
        return (p[0], plus(p[1], times(b, conj(p[6]))),
                plus(p[2], times(-1, conj(p[6]))), p[3], p[4], plus(p[5], times(b, p[6])))

    for t in (ONE, I):
        p = (ZERO, times(-b, conj(t)), conj(t), ZERO, ZERO, times(-b, t), t)
        assert project(p) == (ZERO,)*6
    entries = []
    for f in columns:
        for g in columns:
            p = [plus(*(mul(f[j], g[k-j]) for j in range(4) if 0 <= k-j < 4))
                 for k in range(7)]
            entries.append([x for z in project(p) for x in z])
    assert all(x.denominator == 1 for row in entries for x in row)
    mats = [tuple((int(a), 0) for a in row) for row in zip(*entries)]
    assert len(mats) == 12 and max(abs(x) for row in entries for x in row) == 4
    for m in mats:
        assert all(m[7*i+j] == m[7*j+i] for i in range(7) for j in range(7))
    independent(mats)

    # Root list 0, b, gamma, i*gamma, -gamma, -i*gamma.
    # Work in Gaussian rational polynomials in gamma, with t*gamma^2 = i.
    units = (ONE, I, (-1, 0), (0, -1))
    roots = [(ZERO, 0), ((b, 0), 0)]+[(u, 1) for u in units]

    def factor(indices):
        coeff = [[ZERO]*4 for _ in range(4)]
        coeff[0][0] = ONE
        for j in indices:
            root, shift = roots[j]
            out = [[ZERO]*4 for _ in range(4)]
            for a in range(3):
                for h in range(4-shift):
                    z = coeff[a][h]
                    out[a+1][h] = plus(out[a+1][h], z)
                    out[a][h+shift] = plus(out[a][h+shift], times(-1, mul(z, root)))
            coeff = out
        return [plus(coeff[2][h], times(eps*b, coeff[1][h]), times(eps, coeff[0][h]))
                for h in range(4)]

    counts = [0, 0, 0]
    for j, k in combinations(range(1, 6), 2):
        left = {0, j, k}
        f, g = factor(left), factor(set(range(6))-left)
        if j == 1:
            counts[0] += 1
            u = units[k-2]
            assert f == [(-b, 0), times(-1+eps*b*b, u), ZERO, ZERO]
            assert g == [ZERO, u, times(eps*b, mul(u, u)), times(eps, mul(u, mul(u, u)))]
            assert abs(mul(mul(c, c), mul(I, mul(u, u)))[1]) == 3
        else:
            u, v = units[j-2], units[k-2]
            z = plus(u, v)
            assert f == [ZERO, times(-1, z), times(eps*b, mul(u, v)), ZERO]
            assert g == [(-b, 0), times(1-eps*b*b, z), ZERO, ZERO]
            if z == ZERO:
                counts[2] += 1
                assert abs(mul(mul(c, c), mul(I, mul(f[2], g[0])))[1]) == 3*eps*b*b
            else:
                counts[1] += 1
                assert mul(z, conj(z))[0] == 2 < r*r
                assert abs(mul(mul(c, c), mul(I, mul(z, z)))[1]) == 8
    assert counts == [4, 4, 2]
    a, e = b+eps*b*b, eps*(1+b)
    assert 5*(a+e+a*e) == Fraction(185, 64) < 3
    assert 5*(r*(eps*b+b+r*eps*b*b)+eps*b*(b+r*eps*b*b)) < 8
    print("Real dimension seven: 12 independent integral matrices of height 4, all 10 partitions passed")


def main():
    cubic()
    eight()
    counts = [even(n) for n in range(1, 11)]
    for d in range(3, 13):
        single(d)
    print("Exact rank, trace, independence and correlation checks passed")
    print("Even complex dimensions 2 through 20, counts", counts)
    for n in range(2, 65):
        polynomial_checks(n)
    for n in range(2, 129):
        k_theory(n)
    for j in range(1, 11):
        real_obstruction(1 << j)
    print("Polynomial degrees through n=64, K-theory through N=128, flag reductions through p=1024 passed")


if __name__ == "__main__":
    main()
