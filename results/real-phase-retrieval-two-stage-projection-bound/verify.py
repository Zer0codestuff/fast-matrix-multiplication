"""Finite exact checks for the two-stage projection proof. Python 3.8+."""
import sys

if not __debug__ or sys.flags.optimize:
    raise SystemExit("REFUSED: checks require an unoptimized interpreter")

from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def powers():
    # Exponents relative to K. Common P_25 is removed in the last bounds.
    m, R, T, s, eta, lam, t = 980, 40, 265, -34, -215, -2, 11
    require(Q(m, 1000) < 1, "planar logarithms")
    require(2 * Q(2, 5) + Q(1, 5) == 1, "four ratios")
    require(Q(2, 5) / 2 == Q(1, 5), "lower tail")
    require(2 * Q(1, 5) < 1, "shell integrability")
    require(0 < t < R < T < m, "widths")
    require(R - m + 4 < s and R - m < -3, "angular cutoffs")
    require(lam + 2 == 0, "hinge threshold")
    require(R - eta < T - 1, "turning error")
    error = 3 + Q(T - m, 5)
    irregular = max(2 + 2 + max(-R, error), 2 - 4*m)
    require(irregular == -36 and 2 + irregular / 3 < 0, "three-space discard")
    pairs = s - 2
    require(1 - R < pairs, "diagonal")
    require(2 + 3 + Q(eta, 5) < pairs, "ill-conditioned pairs")
    deletion = pairs - 2
    require(deletion == -38, "deletion law")
    q = 24
    require(2 - 41 < deletion and q - 63 < deletion, "product tails")
    require(s + Q(41, 2) + t < lam and t > 1, "empty marked slab")
    lower = deletion - 63
    upper = q + max(-t*q//2, error, -2*q*m)
    require((lower, upper) == (-101, -108), "contradiction powers")
    for h, order in ((3, 2), (25, q)):
        require(order < h and order % 2 == 0 and order >= h-1, "shell and net")
        for distinct in range(1, order+1):
            if distinct > order//2:
                require(2*distinct > order, "singleton cancellation")
            else:
                require(distinct-order <= -order//2, "repeat contribution")
    # Exact nested-list counts, including the two deletion stages.
    def fall(n, k):
        return factorial(n) // factorial(n-k)
    for d, e in ((27, 26), (31, 49), (49, 31)):
        for h in range(1, 26):
            for j in range(h+1):
                require(comb(d+e, d-h)*fall(e+h, j) ==
                        comb(d+e, d-h+j)*fall(d-h+j, j), "list multiplicities")
        require(fall(d-1, 2)*fall(d-3, 22) == fall(d-1, 24), "two deletions")
    print("Powers and sampling counts PASS. Lower K^-101, upper K^-108 up to logs.")


def coefficients(c):
    """Integer coefficients of det(xI+C), highest first, by Newton identities."""
    n = len(c)
    z = c
    traces, out = [0], [1]
    columns = list(zip(*c))
    for k in range(1, n+1):
        traces.append(sum(z[i][i] for i in range(n)))
        total = sum((-1)**(j-1)*traces[j]*out[k-j] for j in range(1, k+1))
        require(total % k == 0, "Newton divisibility")
        out.append(total//k)
        if k != n:
            z = [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in z]
    return out


def paley(p, score, ratio=None, smallest=None, largest=None, block=None):
    n = (p+1)//2
    squares = {i*i % p for i in range(1, p)}
    c = [[0 if i == j else 1 if (i-j) % p in squares else -1
          for j in range(p)] for i in range(p)]
    for i in range(p):
        require(sum(c[i]) == 0, "constant eigenspace")
        for j in range(p):
            require(sum(x*y for x, y in zip(c[i], c[j])) == p*(i == j)-1,
                    "conference identity")
    # Ring elements a+b*sqrt(p) as integer pairs. All squared minors
    # have a common positive denominator (sqrt(p))**n.
    def mul(x, y):
        return (x[0]*y[0]+p*x[1]*y[1], x[0]*y[1]+x[1]*y[0])

    def sub(x, y):
        return (x[0]-y[0], x[1]-y[1])

    def scale(x, a):
        return (x[0]*a, x[1]*a)

    def positive(x):
        a, b = x
        if b == 0:
            return a > 0
        if b > 0:
            return a >= 0 or p*b*b > a*a
        return a > 0 and a*a > p*b*b

    def shifted(poly, cutoff):
        # det(xI + C + sqrt(p)(1-cutoff^2)I) has only real
        # roots. All coefficients strictly positive iff all roots negative.
        r = 1 - cutoff**2
        for j in range(n+1):
            value = (0, 0)
            for i, a in enumerate(poly[:n-j+1]):
                k = n-i-j
                b = comb(n-i, j)*a*p**(k//2)*r.numerator**k*r.denominator**i
                value = sub(value, (0, -b) if k % 2 else (-b, 0))
            if not positive(value):
                return False
        return True

    def bracket(value):
        eps = Q(1, 2*10**len(value.split(".")[1]))
        return Q(value)-eps, Q(value)+eps

    def check_root(x, y, value):
        lo, hi = bracket(value)
        for t, sign in ((lo, 1), (hi, -1)):
            require(positive(scale(sub(scale(x, t.denominator**2),
                                       scale(y, t.numerator**2)), sign)), value)

    low, high = bracket(score)
    if block is not None:
        mask, j = block
        require(not mask & (1 << j) and mask < 1 << (p+1), "exterior label")
        # Send exterior j to infinity by x -> -1/(x-j).
        b = [0 if i == p else -pow(i-j, -1, p) % p
             for i in range(p+1) if mask & (1 << i)]
        require(len(set(b)) == n, "half set")
        poly = coefficients([[c[i][j] for j in b] for i in b])
        require(shifted(poly, low) and not shifted(poly, high), "witness score")
        print(f"Paley n={n} single block PASS. Least singular value rounds to {score}.")
        return
    witness = False
    dets = {}
    seen = 0
    for b in combinations(range(p), n):
        key = sum(1 << i for i in b)
        if key in dets:
            continue
        seen += 1
        poly = coefficients([[c[i][j] for j in b] for i in b])
        require(shifted(poly, low), "Paley score lower bound")
        if not shifted(poly, high):
            witness = True
        value = (0, 0)
        for a in poly:
            value = (value[1]*p+a, value[0])
        require(positive(value), "full spark")
        for u in squares:
            for v in range(p):
                mask = sum(1 << ((u*i+v) % p) for i in b)
                require(dets.setdefault(mask, value) == value, "affine orbit")
    require(witness and len(dets) == comb(p, n), "score upper bound and coverage")
    minimum = maximum = next(iter(dets.values()))
    for v in dets.values():
        if positive(sub(minimum, v)):
            minimum = v
        if positive(sub(v, maximum)):
            maximum = v
    denom = (0, p**(n//2))
    check_root(minimum, denom, smallest)
    check_root(maximum, denom, largest)
    # Each common (n-1)-set gives an entire clique of adjacent minors.
    best = ((1, 0), (1, 0))
    bits = [1 << i for i in range(p)]
    for common in combinations(bits, n-1):
        h = sum(common)
        values = [dets[h+i] for i in bits if not h & i]
        lo = hi = values[0]
        for v in values:
            if positive(sub(lo, v)):
                lo = v
            if positive(sub(v, hi)):
                hi = v
        if positive(sub(mul(hi, best[1]), mul(lo, best[0]))):
            best = (hi, lo)
    check_root(*best, ratio)
    # All three-term Plucker tests up to translation. If X,Y,Z are
    # squared products, the unsigned identity is (X-Y-Z)^2 = 4YZ.
    full = (1 << p)-1
    tests = 0
    for common in combinations(bits, n-2):
        h = sum(common)
        if any((((h << i) & full) | (h >> (p-i))) < h for i in range(1, p)):
            continue
        for a, b, d, e in combinations([i for i in bits if not h & i], 4):
            x = mul(dets[h+a+b], dets[h+d+e])
            y = mul(dets[h+a+d], dets[h+b+e])
            z = mul(dets[h+a+e], dets[h+b+d])
            diff = sub(sub(x, y), z)
            require(mul(diff, diff) == scale(mul(y, z), 4), "Plucker identity")
            tests += p
    require(tests == comb(p, n-2)*comb(n+1, 4), "Plucker coverage")
    print(f"Paley n={n} PASS. {seen} orbits, {len(dets)} blocks, {tests} Plucker tests.")


def square_order(r):
    # F_r[u] / (u^2 - 2) for r=3,5. The norm tests square class.
    require(2 not in {i*i % r for i in range(r)}, "irreducible polynomial")
    points = [(a, b) for a in range(r) for b in range(r)]
    def chi(a, b):
        norm = (a*a-2*b*b) % r
        return 0 if not norm else 1 if pow(norm, (r-1)//2, r) == 1 else -1
    lines = [v for v in [(1, i) for i in range(r)] + [(0, 1)] if chi(*v) == -1]
    def indicator(v, x):
        return int((v[0]*x[1]-v[1]*x[0]) % r == 0)
    z = [indicator(lines[0], x)-indicator(lines[1], x) for x in points]
    support = sum(bool(t) for t in z)
    require(0 < support <= (r*r+1)//2, "small support")
    for (a, b), t in zip(points, z):
        require(r*t + sum(chi(a-c, b-d)*v for (c, d), v in zip(points, z)) == 0,
                "Paley square null vector")
    print(f"Paley n={(r*r+1)//2} singular PASS. Null vector support {support}.")


if __name__ == "__main__":
    powers()
    paley(5, "0.324919696", "1.618034", "0.4702282", "0.7608452")
    paley(13, "0.054069325", "7.605551", "0.0494595", "0.3761666")
    paley(17, "0.013504329", "29.930870", "0.0095664", "0.2863309")
    square_order(3)
    square_order(5)
    # Half sets from Abdul-Hadi, orbits.tex, section Five Paley classes.
    paley(29, "0.00006844377", block=(537050815, 6))
    paley(37, "0.00000447389", block=((1 << 38)-1-137459788159, 18))
