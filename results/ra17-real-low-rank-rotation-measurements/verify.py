"""Exact finite checks for the rotation construction. No external dependencies."""
import sys
if not __debug__:
    sys.exit(2)

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, prod


def det(a):
    a = [list(map(F, row)) for row in a]
    value = F(1)
    for j in range(len(a)):
        k = next((i for i in range(j, len(a)) if a[i][j]), None)
        if k is None:
            return F(0)
        if k != j:
            a[j], a[k] = a[k], a[j]
            value *= -1
        value *= a[j][j]
        for i in range(j + 1, len(a)):
            t = a[i][j] / a[j][j]
            if t:
                a[i] = [x - t*y for x, y in zip(a[i], a[j])]
    return value


# Integer polynomials in named variables, with ~ representing sqrt(-1).
class Poly(dict):
    def __init__(self, x=0):
        if isinstance(x, str):
            x = {(x,): 1}
        if isinstance(x, int):
            x = {(): x}
        super().__init__((k, v) for k, v in x.items() if v)

    def __add__(self, other):
        out = self.copy()
        for k, v in Poly(other).items():
            out[k] = out.get(k, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        out = {}
        for k, v in self.items():
            for j, w in Poly(other).items():
                key = sorted(k + j)
                if key.count("~") == 2:
                    key = key[:-2]
                    w = -w
                key = tuple(key)
                out[key] = out.get(key, 0) + v*w
        return Poly(out)

    __rmul__ = __mul__

    def conj(self):
        return Poly({k: -v if "~" in k else v for k, v in self.items()})

    def at(self, values):
        return sum((v * prod(values.get(x, Poly(x)) for x in k)
                    for k, v in self.items()), Poly())


def tr(a):
    return [list(row) for row in zip(*a)]


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in tr(b)] for row in a]


def det2(a):
    return a[0][0]*a[1][1] - a[0][1]*a[1][0]


def small_pencil():
    i = Poly("~")
    assert i*i == Poly(-1)
    variables = [f"v{j}" for j in range(17)]
    x = list(map(Poly, variables))
    p = [[Poly() for _ in range(3)] for _ in range(3)]
    for j, h in enumerate((x[0], x[1], -x[0]-x[1])):
        p[j][j] = h + i*x[8]
    for k, (j, l) in enumerate(combinations(range(3), 2)):
        p[j][l] = x[2+2*k]+i*x[3+2*k]
        p[l][j] = p[j][l].conj()
    z = [x[j]+i*x[j+1] for j in (9, 11, 13)]
    s = x[15]+i*x[16]
    skew = [[0, -z[2], z[1]], [z[2], 0, -z[0]], [-z[1], z[0], 0]]
    q = [[(z[j]+s if j == k else 0)+s+(1+i)*skew[j][k]
          for k in range(3)] for j in range(3)]
    assert mm(q, [[v] for v in z]) == mm(tr(q), [[v] for v in z]) == [
        [v*v+s*(v+sum(z))] for v in z]
    rows = []
    for j, k in product(range(3), repeat=2):
        plus, minus = p[j][k]+q[j][k], p[j][k]-q[j][k]
        for w, sign, imag in ((plus, 1, False), (minus, -1, True),
                              (plus, 1, True), (minus, 1, False)):
            rows.append([sign*w.get((v, "~") if imag else (v,), 0)
                         for v in variables])
    assert len(rows) == 36 and det(mm(tr(rows), rows)) == 287079137280000
    a, b, d, e, f, g, t = map(Poly, "abdefgt")
    assert a*a+a+3*a == a*(a+4)
    eq = a*a+a+2*a+b
    assert (eq-(b*b+b+2*a+b)) == (a-b)*(a+b+1)
    reduced = eq.at({"b": -1-a})
    assert reduced == a*a+2*a-1
    assert 2**2-4*(-1) > 0
    assert all(reduced.at({"a": v}) for v in (-1, 0))
    assert det([[2 if j == k else 1 for k in range(3)] for j in range(3)]) == 4
    h = [[a, b+i*d], [b-i*d, -a]]
    norm = a*a+b*b+d*d
    assert mm(h, h) == [[norm, Poly()], [Poly(), norm]]
    assert det2(h) == -norm
    w = (1+i)*t
    bmat = [[e, f-w], [f+w, g]]
    assert det2(bmat) == e*g-f*f+2*i*t*t
    left = mm(mm(h, bmat), tr(h))
    assert left[1][0]-left[0][1] == -2*norm*w
    adj = [[g, -f+w.conj()], [-f-w.conj(), e]]
    assert adj[1][0]-adj[0][1] == -2*w.conj()
    print("PASS 6x6 integer pencil, 17 independent columns, common-line and skew identities")


def words_anticommute(words, real):
    for w in words:
        if real:
            assert w.count("J") % 2 == 1
        else:
            assert not set(w) - set("IXYZ")
    for a, b in combinations(words, 2):
        assert sum(x != y and "I" not in (x, y) for x, y in zip(a, b)) % 2


def clifford():
    i = Poly("~")
    matrices = {"I": [[1, 0], [0, 1]], "J": [[0, -1], [1, 0]],
                "X": [[0, 1], [1, 0]], "Y": [[0, -i], [i, 0]],
                "Z": [[1, 0], [0, -1]]}
    for key, a in matrices.items():
        sign = -1 if key == "J" else 1
        assert [[Poly(v).conj() for v in row] for row in tr(a)] == [
            [Poly(sign*v) for v in row] for row in a]
        assert [[Poly(v) for v in row] for row in mm(a, a)] == [
            [Poly(sign), Poly()], [Poly(), Poly(sign)]]
    for group in ("XYZ", "XJZ"):
        for x, y in combinations(group, 2):
            a, b = matrices[x], matrices[y]
            assert mm(a, b) == [[-v for v in row] for row in mm(b, a)]
    base = "JII XJI XXJ XZJ ZIJ ZJX ZJZ".split()
    words_anticommute(base, True)
    words_anticommute(["X"+w for w in base]+["JIII"], True)
    for c in range(1, 9):
        k = c*c
        words_anticommute(["Z"*j+w+"I"*(k-j-1) for j in range(k)
                           for w in "XY"], False)
    print("PASS real and complex Clifford identities")


def seeds_and_charts():
    for n in range(2, 15):
        for r in range(1, n):
            c = n-r
            a, b = 2*c*c+1, c*c
            assert a == (c-1)**2+(c+1)**2-1
            filt = [(-1)**j*comb(r, j) for j in range(r+1)]
            for offset in range(c):
                for k in range(r):
                    assert sum(t*(offset+j)**k for j, t in enumerate(filt)) == 0
            assert sum(max(0, n-abs(t)-r) for t in range(1-n, n)) == b
            inv = [comb(r+j-1, j) for j in range(n)]
            assert max(inv) <= 4**n
            for j in range(n):
                assert sum(filt[k]*inv[j-k] for k in range(min(r, j)+1)) == (j == 0)
            N = 2*n*n*(a+b)
            D = 4*r*(2*n-r)
            assert D == (2*n-2*r)*2*r+2*r*2*n
            assert N-4*n*n+D+a+2*b-2 == N-1
            assert (2*n)**2-(a+2*b) == D-1
            assert 2*N*4**(N-1) > N*4**(N-1)
            M = (2*n)**(4*n)
            assert 2*(2*n*n+1)*2**(n+1) < M
            assert n*4**n < M and n**n < M
            assert 2*(n+1)**2+n < M*M//4
            for h in range(2, n+1):
                assert factorial(h)*(1+h)*M**(h-1) < 10*factorial(n)*M**n
    # Inverse conversion between real and complex coordinates.
    a, b, c, d = map(Poly, "abcd")
    pr, pi, qr, qi = a+d, c-b, a-d, c+b
    assert [pr+qr, qi-pi, pi+qi, pr-qr] == [2*a, 2*b, 2*c, 2*d]
    print("PASS moment filters, inverse filters, chart counts and pure error estimates")

def chart_replay(n, r):
    # A symbolic entry of each solved column. The chart indices can be
    # permuted, so take the first x and y as the normalized coordinates.
    c = n-r
    a, b = 2*c*c+1, c*c
    N = 2*n*n*(a+b)
    M = (2*n)**(4*n)
    unit = Poly("~")
    y = Poly("y")
    def uv(j, k):
        return sum(Poly(f"u{j}.{l}")*Poly(f"v{l}.{k}") for l in range(2*r))
    aa, ab, ba, bb = (uv(j, k) for j, k in product((0, n), repeat=2))
    twice_p = aa+bb+unit*(ba-ab)
    twice_q = aa-bb+unit*(ba+ab)
    other_p = sum((Poly(f"ap{j}")+unit*Poly(f"ai{j}"))*Poly(f"x{j}")
                  for j in range(1, a))
    other_q = sum(((Poly(f"bp{j}")+unit*Poly(f"bi{j}")) *
                   (Poly(f"yp{j}")+unit*Poly(f"yi{j}")) for j in range(1, b)), Poly())
    num_p = y*(twice_p-2*other_p)
    num_q = twice_q-2*other_q
    den = 2*y
    assert num_p+den*other_p == y*twice_p
    assert y*num_q+den*other_q == y*twice_q
    for numerator in (num_p, num_q, den*Poly("free")):
        shifted = numerator-den*M*(1+unit)
        assert max(len(k)-("~" in k) for k in shifted) <= 3
        assert sum(map(abs, shifted.values())) <= 100*N*N*M
    assert N-4*n*n+4*r*(2*n-r)+a-1+2*b-1 == N-1


def hermitian_seed(n):
    # Column-by-column check of the transpose pairing on the seed.
    cols = []
    for t in range(2*n-1):
        diagonal = [(j, t-j) for j in range(n) if 0 <= t-j < n]
        for j in range(len(diagonal)-2):
            col = [0]*(n*n)
            for (p, q), coeff in zip(diagonal[j:j+3], (1, -2, 1)):
                col[p*n+q] = coeff
            cols.append(tuple(col))
    basis = set(cols)
    assert len(basis) == len(cols) == (n-2)**2
    count = 0
    while basis:
        col = basis.pop()
        transpose = tuple(col[j*n+i] for i, j in product(range(n), repeat=2))
        count += 1
        if transpose != col:
            basis.remove(transpose)
            count += 1
    assert count + n*n-1 == 2*(n-1)**2+1
    if n <= 6:
        assert det(mm(cols, tr(cols))) > 0


def stiefel_whitney():
    # Degree one and two as polynomials over F2 in the real splitting roots.
    def classes(roots):
        w1, w2 = set(), set()
        for root in roots:
            for a in w1:
                for b in root:
                    w2.symmetric_difference_update({tuple(sorted((a, b)))})
            w1.symmetric_difference_update(root)
        return w1, w2

    for n in range(2, 10):
        for r in range(1, n):
            roots = [{i} for i in range(2*r)]
            tensor = [a ^ b for a in roots for b in roots]
            square = {(i, i) for i in range(2*r)}
            assert classes(tensor) == (set(), square)
            w, z = classes(roots*(2*n))
            assert not w and z == (square if n % 2 else set())
            assert z ^ classes(tensor)[1] == (square if (n-1) % 2 else set())
            assert comb(2*n, 2) % 2 == n % 2
    print("PASS mod-two Whitney products")


def binomial(x, k):
    return prod(x-j for j in range(k))/F(factorial(k))


def hankel(n, r):
    return det([[2**(i+j)*binomial(F(i+j-1, 2), n-1)
                 for j in range(r)] for i in range(r)])


def rising(a, j):
    return prod((a+i for i in range(j)), start=F(1))


def block(n, m, z):
    N = n-1
    return binomial(z, N)**m * prod(
        factorial(j)*rising(z+1, j)*rising(-N, j)/rising(z-N+1, m+j-1)
        for j in range(m))


def localize(n, r):
    # Direct torus sum from tangent weights, series variable is the square
    # of a common scaling parameter. This does not use the Hankel moments.
    top = r*(n-r)

    def mul(a, b):
        return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(top+1)]

    def inverse(a):
        assert a[0] == 1
        b = [F(1)]
        for k in range(1, top+1):
            b.append(-sum(a[j]*b[k-j] for j in range(1, k+1)))
        return b

    def series(weight, odd):
        return [F(weight, 2)**(2*j)/factorial(2*j+odd) for j in range(top+1)]

    nodes = set(range(1, n+1))
    value = F()
    for I in combinations(sorted(nodes), r):
        den = [F(1)]+[F()]*top
        euler = 1
        for i in I:
            for _ in range(2*n):
                den = mul(den, series(i, 0))
            for j in nodes-set(I):
                euler *= i*i-j*j
                den = mul(mul(den, series(i-j, 1)), series(i+j, 1))
        value += inverse(den)[top]/euler
    return value


def val(x):
    def order(j):
        assert j
        return (j & -j).bit_length()-1
    return order(abs(x.numerator))-order(x.denominator)


def bits(x):
    return bin(x).count("1")


def prefix(n):
    total = 0
    while n:
        k = n.bit_length()-1
        n -= 1 << k
        total += (k*(1 << k))//2+n
    return total


def exponent(n, r):
    def S(m):
        return prefix(n)-prefix(n-m)-prefix(m)
    return 2*r*(n-r)+r-r%2-S((r+1)//2)-S(r//2)


def lower(n, r):
    q = max(0, exponent(n, r))
    return 4*n*r+2*q+q%2


def bounds():
    for k in range(501):
        assert prefix(k) == sum(map(bits, range(k)))
    for n in range(2, 21):
        for r in range(1, n):
            J = hankel(n, r)
            assert isinstance(J, F) and isinstance(block(n, 1, F(1, 2)), F)
            assert J == 2**(r*(r-1))*block(n, (r+1)//2, F(-1, 2))*block(n, r//2, F(1, 2))
            assert -val(J) == exponent(n, r)
            if n <= 6:
                assert abs(localize(n, r)) == abs(J)
            if r == n-1:
                assert abs(J) == F(n, 2**(2*n-2))
    for n in range(2, 257):
        a = val(2*n)
        assert lower(n, n-1) == 4*n*n-2*a-1-a%2
    for c in range(1, 21):
        for u in range(8):
            if c == 1 and u % 2:
                continue
            r = 1+(u << (c*c))
            n = r+c
            assert exponent(n, r) == 2*r*c-bits(c)
            assert lower(n, r) == 4*r*(2*n-r)-2*bits(c)+bits(c)%2
    for j in range(1, 65):
        n = 1 + (1 << (j-1))
        assert lower(n, 1) == 8*n-5
    for d, r, value in [(4, 1, 11), (6, 1, 19), (10, 1, 35), (12, 5, 139),
                        (16, 7, 247), (38, 17, 1427)]:
        assert lower(d//2, r) == value
        assert d*d-value == (9 if d == 16 else (d-2*r)**2+1)
    print("PASS localization, Hankel determinants, binary valuations, family and endpoints")


if __name__ == "__main__":
    small_pencil()
    clifford()
    seeds_and_charts()
    for size in range(2, 15):
        hermitian_seed(size)
    for size, rank in ((2, 1), (3, 1), (5, 1), (6, 5), (19, 17)):
        chart_replay(size, rank)
    print("PASS Hermitian seed and symbolic mixed chart reconstruction")
    stiefel_whitney()
    bounds()
    print("PASS finite exact checks")

