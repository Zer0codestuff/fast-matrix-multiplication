"""Exact local identities and common-input lower bounds for ADVERSARIAL.md."""
from fractions import Fraction as Q
import gzip
import itertools
import json
from math import isqrt

import sympy as sp

from period6 import DEN, P, ROOT, controller, ref


def stationary(terms):
    z = sp.Symbol("z", positive=True)
    f2 = z**2/(1-z**2)
    y = 1/(2*z)
    weights = [1, y, 1/y, 1/y, y, 1, 1]
    for g in range(4):
        active = [r for r, (_, _, _, w) in enumerate(terms) if g in w]
        if g in (1, 2):
            assert len(active) == 2
            assert all(sorted(map(len, terms[r][1:3])) == [1, 2] for r in active)
            continue
        assert len(active) == 4
        # Second coordinates are in units of sqrt(1-z^2). Complement both bits for C11.
        inputs = [[(z, 1), (-z, 1), (0, 0), (1, 0)],
                  [(z, 1), (0, 0), (z, -1), (1, 0)]]
        slacks = [[1, -1, 0, -1/y], [1, 0, 1, -1/y]]
        values = []
        for side, (points, slack) in enumerate(zip(inputs, slacks)):
            assert all(sp.expand(a*a + (1-z*z)*b*b) in (0, 1) for a, b in points)
            gram = sp.zeros(4)
            norms2 = []
            for r in active:
                form = terms[r][1+side]
                u = sp.Matrix([form.get(i ^ g, 0) for i in range(4)])
                weight = sp.S(weights[r])**(1-2*side)
                scale = weight * f2**(len(form)-1)
                gram += scale * u * u.T
                a, b = u.T * sp.Matrix(points)
                norms2.append(sp.cancel(scale * (a*a + (1-z*z)*b*b)))
            h = sp.Matrix(slack)
            diag = (gram + f2*y*h*h.T).applyfunc(sp.cancel)
            assert diag.is_diagonal()
            assert sp.cancel(diag.trace() - 4*f2*(1+1/z)) == 0
            assert sp.cancel(sum(norms2) - diag.trace()) == 0
            values.append(norms2)
        assert values[0] == values[1]
    print("Both heavy digits: rank-one slack, trace and pathwise equality verified")
    print("Both light digits: two singleton/pair products verified")


def orientations(terms):
    for bits in itertools.product(range(2), repeat=7):
        perms = [[x, 1-x] for x in bits[:3]]
        signs = [[1, (-1)**x] for x in bits[3:6]]
        row = ref.apply_sym_square(terms, 2, *perms, *signs, bits[6])
        assert ref.verify_brent(2, 2, 2, row) == 64
        total = {2: 0, 3: 0, 4: 0}
        for g in range(4):
            active = [(u, v) for _, u, v, w in row if g in w]
            assert len(active) in (2, 4)
            for u, v in active:
                degree = len(active)//2 + len(u)+len(v)-2
                total[degree] += sp.sqrt(len(u)*len(v))
        assert total == {2: 4*sp.sqrt(2), 3: 4*sp.sqrt(2), 4: 8}
    print("128 symmetry codes: Brent equations and averaged masses verified")


def unpack(record):
    ids, rows = record
    assert all(type(i) is int and 0 <= i < 4**P for i in ids)
    assert ids == sorted(set(ids))
    data = [[0]*24] * 4**P
    for i, vector in zip(ids, rows, strict=True):
        assert len(vector) == 24 and all(type(x) is int for x in vector)
        assert sum(x*x for x in vector) <= DEN**2
        data[i] = vector
    return data


def encode(data, form):
    size = len(data)//4
    assert size and 4*size == len(data)
    pieces = [data[i*size:(i+1)*size] for i in form]
    signs = list(form.values())
    return [[sum(s*x for s, x in zip(signs, column)) for column in zip(*rows)]
            for rows in zip(*pieces)]


def shared():
    packet = json.loads(gzip.decompress((ROOT / "shared6.json.gz").read_bytes()))
    assert packet["word"] == [1, 0, 0, 1, 1, 0]
    left, right = map(unpack, packet["inputs"])
    orient, trans = controller()
    sums = [[[0]*(4*P+1) for _ in range(2)] for _ in range(2)]

    def visit(start, state, j, x, y, degree):
        if j == P:
            assert state in (0, 1) and len(x) == len(y) == 1
            a, b = (sum(i*i for i in row) for row in (x[0], y[0]))
            sums[start][state][degree] += isqrt(a*b)
            return 1
        active = [(r, u, v) for r, (_, u, v, w) in enumerate(orient[state])
                  if packet["word"][j] in w]
        q = len(active)//2
        return sum(visit(start, trans[state][r], j+1, encode(x, u), encode(y, v),
                         degree+q+len(u)+len(v)-2) for r, u, v in active)

    assert sum(visit(s, s, 0, left, right, 0) for s in range(2)) == 1458
    print("Shared inputs, word 100110, numerators over 2^48:",
          [[sum(entry) for entry in row] for row in sums])
    for f, bound in [(Q(1), "6.286228"), (Q(2049, 2048), "6.296306")]:
        a, b, c, d = [sum(x*f**k for k, x in enumerate(entry))/DEN**2
                      for row in sums for entry in row]
        target = Q(bound)**P
        assert min(a, b, c, d) > 0 and (target-a)*(target-d) < b*c
        print(f"Both starts: per-level lower bound > {bound} at f={f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    scheme = ref.strassen_2x2()[-1]
    stationary(scheme)
    orientations(scheme)
    shared()
