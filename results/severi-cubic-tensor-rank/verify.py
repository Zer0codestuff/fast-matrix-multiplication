#!/usr/bin/env python3
"""Exact coefficient checks for the four cubic models. Python 3.10+."""

from collections import defaultdict
from itertools import permutations, product
import json
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


class Polynomial(dict):
    """Sparse polynomials over Z with sorted tuples of variable indices."""

    def __add__(self, other):
        out = defaultdict(int, self)
        for key, value in other.items():
            out[key] += value
        return Polynomial((key, val) for key, val in out.items() if val)

    def __neg__(self):
        return Polynomial((key, -val) for key, val in self.items())

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        out = defaultdict(int)
        for left, a in self.items():
            for right, b in other.items():
                out[tuple(sorted(left + right))] += a * b
        return Polynomial((key, val) for key, val in out.items() if val)


def variables(n):
    return [Polynomial({(i,): 1}) for i in range(n)]


def combine(x, y, sign=1):
    return [a + (b if sign == 1 else -b) for a, b in zip(x, y, strict=True)]


def times(a, x):
    return [a * b for b in x]


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), Polynomial())


def cross(u, v):
    return [u[i-2] * v[i-1] - u[i-1] * v[i-2] for i in range(3)]


def zorn(x, y):
    r, u, v, s = x[0], x[1:4], x[4:7], x[7]
    a, b, c, e = y[0], y[1:4], y[4:7], y[7]
    top = combine(combine(times(r, b), times(e, u)), cross(v, c), -1)
    bot = combine(combine(times(a, v), times(s, c)), cross(u, b))
    return [r*a + dot(u, c), *top, *bot, s*e + dot(v, b)]


def norm(x):
    if len(x) == 1:
        return x[0] * x[0]
    mid = len(x) // 2
    return x[0] * x[-1] - dot(x[1:mid], x[mid:-1])


def contraction(y, z):
    if len(y) == 1:
        return [y[0]*z[0]]
    if len(y) == 2:
        return [y[1]*z[1], y[0]*z[0]]
    if len(y) == 4:
        return [z[i]*y[j+2] - z[i+2]*y[j] for i in range(2) for j in range(2)]
    p = zorn(y, z)
    return [p[-1], *[-s for s in p[1:7]], p[0]]


def sign(p):
    return (-1) ** sum(a > b for i, a in enumerate(p) for b in p[i+1:])


def matchings(nodes):
    if not nodes:
        yield (), 1
        return
    for i in range(1, len(nodes)):
        for rest, s in matchings(nodes[1:i] + nodes[i+1:]):
            yield ((nodes[0], nodes[i]),) + rest, s * (-1)**(i-1)


def model(d):
    v = variables(3 + 3*d)
    a, b, c = v[:3]
    x, y, z = (v[3+j*d:3+(j+1)*d] for j in range(3))
    h = contraction(y, z)
    assert norm(h) == norm(y)*norm(z)
    t = norm(combine(x, h)) - norm(x) - norm(h)
    f = a*b*c - a*norm(x) - b*norm(y) - c*norm(z) + t
    assert a*f == (a*b-norm(z))*(a*c-norm(y))-norm(combine(times(a, x), h, -1))
    if d == 8:
        w = zorn(zorn(x, y), z)
        assert t == w[0] + w[7]
        assert norm(zorn(x, y)) == norm(x)*norm(y)
    if d == 4:
        table = {(0, 1): a, (2, 3): b, (4, 5): c}
        for left, right, block in ((0, 2, z), (0, 4, y), (2, 4, x)):
            for i, j in product(range(2), repeat=2):
                table[left+i, right+j] = block[2*i+j]
        pf = Polynomial()
        for pairs, s in matchings(tuple(range(6))):
            term = prod((table[p] for p in pairs), start=Polynomial({(): s}))
            pf = pf + term
        assert f == pf and len(f) == 15
    if d <= 2:
        rows = [[a, z[0], y[-1]], [z[-1], b, x[0]], [y[0], x[-1], c]]
        det = Polynomial()
        for p in permutations(range(3)):
            term = prod((rows[i][p[i]] for i in range(3)), start=Polynomial({(): sign(p)}))
            det = det + term
        assert f == det
    return f


def tensor(f):
    out = defaultdict(int)
    for indices, val in f.items():
        for ordered in permutations(indices):
            out[ordered] += val
    return out


def upper(d, f):
    # Verify integral multiples, using i^2 = -1 or w^2 = -1-w.
    n = 3 + 3*d
    one = (1, 0)
    zero = (0, 0)
    unit = (0, 1)
    wires = []
    if d == 1:
        scale = 16
        for e in product((-1, 1), repeat=3):
            if prod(e) == 1:
                wires.append((-1, [one]*3 + [(-2*a, 0) for a in e]))
        for j, s in product(range(3), (-1, 1)):
            v = [(2*int(k == j)-1, 0) for k in range(3)] + [zero]*3
            v[3+j] = (0, 2*s)
            wires.append((2, v))
        wires.append((8, [one]*3 + [zero]*3))
    else:
        scale = 3
        rows = [[0, 7, 6], [8, 1, 3], [5, 4, 2]]
        powers = [one, unit, (-1, -1)]
        for p in permutations(range(3)):
            for j in range(3):
                v = [zero]*9
                for i in range(3):
                    v[rows[i][p[i]]] = powers[(i*j) % 3]
                wires.append((sign(p), v))

    def mul(x, y):
        a, b = x
        c, e = y
        return a*c-b*e, a*e+b*c-(d-1)*b*e

    target = tensor(f)
    for i, j, k in product(range(n), repeat=3):
        a = b = 0
        for weight, v in wires:
            x, y = mul(mul(v[i], v[j]), v[k])
            a += weight*x
            b += weight*y
        assert (a, b) == (scale*target[i, j, k], 0), (i, j, k, a, b)
    assert len(wires) == 7*d+4
    return dict(terms=len(wires), ordered_entries=n**3, scale=scale)


report = {}
for d in (1, 2, 4, 8):
    f = model(d)
    n = 3 + 3*d
    assert 2*n-(2*d+2) == 2*n-(d+2)-d == n+d+1
    assert n-1 > d+3
    assert n+4*(d+1) > 2*n+d-3
    assert 4*n+3*d > 2*(2*n+d-3)
    record = dict(dimension=n, cubic_monomials=len(f), composition_and_pivot=True)
    if d in (1, 2):
        record["upper"] = upper(d, f)
    report[d] = record
print(json.dumps(report, sort_keys=True, indent=2))
