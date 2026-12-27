#!/usr/bin/env python3
"""Exact finite checks for PROOF.md. Requires only the Python standard library."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb, isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def determinant(matrix):
    n = len(matrix)
    total = 0
    for p in permutations(range(n)):
        term = (-1) ** sum(a > b for i, a in enumerate(p) for b in p[i+1:])
        for i, j in enumerate(p):
            term *= matrix[i][j]
        total += term
    return total


def exterior():
    # Coordinates in the three-dimensional quotient by the center.
    e, f, g = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    wedge = [(0, 1), (0, 2), (1, 2)]
    def block(entries):
        return [[(entries[i][j][a] * (k == b) - entries[i][j][b] * (k == a))
                 for j in range(2) for k in range(3)]
                for i in range(2) for a, b in wedge]
    assert abs(determinant(block([[e, f], [g, (-1, 0, 0)]]))) == 1
    singular = block([[(0, 0, 0), e], [f, g]])
    assert not any(singular[2])
    assert any(abs(determinant([row[:j] + row[j+1:] for row in singular[:2] + singular[3:]])) == 1
               for j in range(6))
    # Polynomial equality in n of degree at most three, affine in b.
    for n, b in product(range(4), range(2)):
        a = 16 - b
        q = 4*comb(n+3, 3) - comb(n+2, 3)
        p = 6*comb(n+3, 3) - 4*comb(n+2, 3) + comb(n+1, 3)
        assert 32*(p-q) == 16*(n+4)*(n+1)
        assert 48*(q-comb(n+3, 3)) - 32*q == 8*(n+4)*(n+1) - a*(n+1) - b*(n+4) + 3*b
    print("Exterior minors and Hilbert identities OK")


def lists(r, total, last=Fraction(-1)):
    if not r:
        if not total:
            yield ()
        return
    for m in range(1, r+1):
        for s in range(total*m//r+1):
            d = Fraction(s, m)
            if d <= last or (last >= 0 and d > last+4):
                continue
            for tail in lists(r-m, total-s, d):
                yield ((d, m),) + tail


def degrees(p, slack):
    if not p:
        yield ()
        return
    d, m = p[0]
    s = int(d*m)
    bound = isqrt(int(slack*m))
    for delta in range(-bound, bound+1):
        if (s+delta) % 2 or (d == 0 and delta):
            continue
        u = (s+delta)//2
        v = s-u
        zmax = u*v//m
        loss = m*d*d - 4*zmax
        if loss <= slack:
            for tail in degrees(p[1:], slack-loss):
                yield ((u, v, zmax),) + tail


def enumerate_profiles():
    count = 0
    survivors = []
    cases = Counter()
    for p in lists(8, 16):
        count += 1
        moment = sum(m*d*d for d, m in p)
        if moment < 96:
            continue
        expanded = tuple(d for d, m in p for _ in range(m))
        survivors.append(expanded)
        for data in degrees(p, moment-96):
            b = sum(v for u, v, z in data)
            deficit = sum(z for u, v, z in data) - 3*b
            if b < 8 or deficit < 0:
                continue
            if any(d-D == 4 and m == n == 1 and u-U != 2
                   for ((D, n), (U, _, _)), ((d, m), (u, _, _))
                   in zip(zip(p, data), zip(p[1:], data[1:]))):
                continue
            tail = tuple(int(d) for d in expanded[-3:])
            pairs = [(u, v) for u, v, _ in data]
            if tail == (1, 5, 9):
                assert b == 8 and pairs[-2:] in ([(3, 2), (5, 4)], [(2, 3), (4, 5)])
                assert 3*b - sum(z for u, v, z in data[-2:]) == -2
            elif tail == (2, 5, 9):
                if pairs[1] == (1, 1):
                    assert pairs[2:] == [(2, 3), (4, 5)] and deficit == 0
                else:
                    assert max(a-c for a, c in zip(pairs[2], pairs[1])) > 2
            elif tail == (2, 6, 8):
                assert pairs == [(0, 0), (1, 1), (3, 3), (4, 4)] and deficit == 2
            elif tail == (3, 5, 8):
                assert pairs[1:3] in ([(1, 2), (3, 2)], [(2, 1), (2, 3)])
                assert pairs[-1] == (4, 4) and deficit == 0
            else:
                assert tail == (4, 4, 8) and pairs == [(0, 0), (4, 4), (4, 4)] and deficit == 0
            cases[tail] += 1
    expected = {(Fraction(0),)*(5-m) + (Fraction(1, m),)*m + (1, 5, 9) for m in range(1, 6)}
    expected.update((0,)*5 + tail for tail in [(2, 5, 9), (2, 6, 8), (3, 5, 8), (4, 4, 8)])
    assert len(survivors) == 9 and set(survivors) == expected
    assert cases == {(1, 5, 9): 10, (2, 5, 9): 3, (2, 6, 8): 1, (3, 5, 8): 2, (4, 4, 8): 1}
    print(count, "slope lists,", len(survivors), "pass moment,", sum(cases.values()), "degree lists")
    print("Counts by last three slopes", dict(sorted(cases.items())))
    defects = sorted((h, p, q, d) for h, p, q, d in product(range(3), repeat=4)
                     if h+p+q+d == 2 and p >= q and p > 0)
    assert defects == [(0, 1, 0, 1), (0, 1, 1, 0), (0, 2, 0, 0), (1, 1, 0, 0)]
    print("Initial defect candidates (H, B, C, J)", defects)


def line_checks():
    for uv in [[(0, 0), (1, 2), (3, 2), (4, 4)], [(0, 0), (2, 1), (2, 3), (4, 4)]]:
        for j in range(1, 4):
            for i in range(j):
                a, b = [v-u for u, v in zip(uv[i], uv[j])]
                assert min(a, b) >= 0
                h1 = max(a-1, 0)*max(1-b, 0) + max(b-1, 0)*max(1-a, 0)
                normal = max(3-a, 0)*max(3-b, 0)
                if j-i > 1:
                    assert h1 == normal == 0
                else:
                    assert (h1, normal) == [(0, 2), (1, 3), (0, 2)][i]
        x = [i for i, (u, v) in enumerate(uv) if u <= i]
        y = [i for i, (u, v) in enumerate(uv) if v <= i]
        # Rows give coefficients modulo s^4 of s^i(1-s)^3 and s^j.
        matrix = [[(-1)**(n-i)*comb(3, n-i) if n >= i else 0 for n in range(4)] for i in x]
        matrix += [[int(n == i) for n in range(4)] for i in y]
        det = determinant(matrix)
        assert abs(det) == 8
        print("Chart indices", x, y, "determinant", det)


def residual_example():
    degrees = [0, 1, 3, 4]
    assert all(v-u <= 2 for u, v in zip(degrees, degrees[1:]))
    tx = [3-u+i for i, u in enumerate(degrees)]
    ty = [i-v for i, v in enumerate(degrees)]
    assert tx == [3, 3, 2, 2] and ty == [0, 0, -1, -1]
    matrix = [[1, 0, 0, 0], [0, 1, 0, 0]]
    matrix.extend([(-1)**(n-i)*comb(3, n-i) if n >= i else 0 for n in range(4)]
                  for i in [0, 1])
    assert abs(determinant(matrix)) == 6
    lost = [i for i in range(4) if tx[i] >= 3 and ty[i] >= 0]
    assert lost == [0, 1]
    assert sum(degrees) == 8 and sum(u*u for u in degrees) - len(lost) == 24
    print("Residual chart determinant", determinant(matrix), "defective indices", lost)


def line(a, b):
    # H^0, H^1, H^2 on P^1 x P^1
    x, y = max(a+1, 0), max(b+1, 0)
    u, v = max(-a-1, 0), max(-b-1, 0)
    return x*y, x*v+u*y, u*v


def hilbert():
    assert 48 - 32 == 16 and 4*16-48 == 16
    for d in range(5):
        linear = 16*(comb(d+3, 3)-comb(d+2, 3))
        assert linear == 16*comb(d+2, 2)
        assert linear == sum((d+4-j)*(d+1-j) for j in [0]*5+[1, 3, 4])-2
    assert line(2, -1) == (0, 0, 0)
    assert line(0, 0) == (1, 0, 0)
    assert line(1, 1)[0] == 4 and line(2, 2)[0] == 9
    for j in (1, 3, 4):
        assert line(3-j, -j)[0] == 0
    assert sum(5-2*j for j in (0, 1, 3, 4)) == 4
    for d in (-1, -2):
        assert -4 < d-1 <= d < 0
    for j in (3, 4):
        assert line(2-j, 2-j)[0] == 0
    assert line(1+2-4, 1+2-4)[0] == 0
    print("Presentation, slope ratios, twist and cohomology checks OK")


def coefficient(i, j, power):
    # coefficient of s^j in (1-s)^power s^i
    return (-1)**(j-i)*comb(power, j-i) if 0 <= j-i <= power else 0


def chart_tests():
    for m in (0, 1):
        u = [0]*m+[0, 1, 3, 4]
        n = len(u)
        thresholds = [i-v for i, v in enumerate(u)]
        assert thresholds == [m-1]*m+[m, m, m-1, m-1]
        assert all(0 <= j-i <= 2 for i, j in zip(u, u[1:]))
        # The corner obstruction has a unit at either end of each
        # surviving side-only order. Its determinant works away from 2,3.
        indices = [i for i in range(n) if thresholds[i] >= m]
        assert indices == [m, m+1]
        rows = [[coefficient(i, j, p) for j in range(m, n)]
                for p in (0, 3) for i in indices]
        assert abs(determinant(rows)) == 6
        assert sum(u) == 8 and sum(x*x for x in u)-len(indices) == 24
        assert u[m+1]-u[m] == 1
        assert m+1 > max(thresholds)
        assert 3+thresholds[0] >= 0 and thresholds[m] >= 0
        # e is available on the two sides. At a=b=0, w^0=s^0.
        assert 0 in [i for i in range(n) if thresholds[i] >= 0]
        if m == 0:
            for i, j in enumerate(u):
                for b in (0, 1):
                    for k in range(b+1):
                        if i+k < 4:
                            assert -2-j+2*i+k <= 0
                    assert b-j+2*i-5 <= 0
        print("Z%d thresholds" % n, thresholds, "corner determinant", determinant(rows))
    assert 4*2-3 == 5
    u = [0, 1, 3, 4]
    assert [min(2+u[j]-2*j for j in range(4-i))-2*i
            for i in range(4)] == [0, -1, -3, -4]
    assert 5+u[3]-2*3 == 3
    assert -2-u[1]+2+2 == 1
    assert [comb(b, 2) for b in (2, 3)] == [1, 3]
    assert all(line(2-i, -1-i)[0] == 0 for i in u)
    assert sum((3-i)*(-i) for i in u)-2 == 0
    assert all(max(u[j]-u[i], v[j]-v[i]) > 2
               for u, v in [([0, 1, 3, 4], [0, 2, 2, 4]),
                            ([0, 2, 2, 4], [0, 1, 3, 4]), (u, u)]
               for i in range(2) for j in range(i+2, 4))
    # Free-top cases and equal ideals exhaust the other defect lists.
    cases = [(h, p, q, d) for h, p, q, d in product(range(3), repeat=4)
             if h+p+q+d == 2 and p >= q and p > 0]
    equal = [e for e in cases if e[1] == e[2]]
    free = [e for e in cases if e[1] != e[2] and e[0] == 0]
    assert equal == [(0, 1, 1, 0)]
    assert free == [(0, 1, 0, 1), (0, 2, 0, 0)]
    assert set(cases)-set(equal)-set(free) == {(1, 1, 0, 0)}
    print("Remaining tuple (1, 1, 0, 0), obstruction exponents OK")


if __name__ == "__main__":
    exterior()
    enumerate_profiles()
    line_checks()
    residual_example()
    hilbert()
    chart_tests()
