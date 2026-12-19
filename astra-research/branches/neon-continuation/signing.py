"""Exact finite part of SIGNING.md. Only the Python standard library is needed."""
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sys
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "neon-stability-theorem"))
import verify_all as ref

BASE = Q(1241, 250)
SCALE = 10**6
BITS = (0, 1)


class Edge(NamedTuple):
    start: int
    digit: int
    term: int
    end: int
    supports: tuple


def rule(state, signs=(1, 1, 1)):
    """Pre-transpose signs, with the original trace order on all legs."""
    order = [state, 1-state]
    terms = ref.strassen_2x2()[-1]
    return ref.apply_sym_square(terms, 2, [0, 1], order, order,
                                *([1, s] for s in signs), state)


def child(state, term):
    return ((13, 19)[state] >> term) & 1


def edges():
    out = []
    for state in BITS:
        row = rule(state)
        variants = [rule(state, signs) for signs in product((-1, 1), repeat=3)]
        for variant in variants:
            assert ref.verify_brent(2, 2, 2, variant) == 64
            input_adds = sum(len(u)+len(v)-2 for _, u, v, _ in variant)
            output_adds = sum(len(w) for _, _, _, w in variant)-4
            assert (input_adds, output_adds) == (10, 8)
            for (c, *legs), (_, *original) in zip(variant, row, strict=True):
                assert c == 1
                for a, b in zip(legs, original, strict=True):
                    assert a.keys() == b.keys() and set(map(abs, a.values())) == {1}
        for r, (_, u, v, _) in enumerate(row):
            for side, form in enumerate((u, v)):
                assert 1 <= len(form) <= 2
                for i, j in product(form, repeat=2):
                    if i != j:
                        assert sum(a[r][1+side][i]*a[r][1+side][j] for a in variants) == 0
            rr = (0, 4, 3, 2, 1, 6, 5)[r]
            assert child(state, r) == child(state, rr)
            for x, y in zip(row[r][1:], row[rr][1:], strict=True):
                assert {i ^ 3 for i in x} == set(y)
        for digit in BITS:
            for r, (_, u, v, w) in enumerate(row):
                if digit in w:
                    out.append(Edge(state, digit, r, child(state, r),
                                    (tuple(sorted(u)), tuple(sorted(v)))))
    assert len(out) == 12
    return out


def domains(E, side, digit, end=None):
    return sorted({a for e in E if e.digit == digit and end in (None, e.end)
                   for a in e.supports[side]})


def tables(E, side, record):
    domain = [domains(E, side, g) for g in BITS]
    assert list(map(len, domain)) == [3, 3]
    transitions, potentials = {}, {}
    index = [(p, g, h, a) for p, g, h in product(BITS, repeat=3) for a in domain[p]]
    for key, row in zip(index, record["transition"], strict=True):
        assert all(type(x) is int and x > 0 for x in row) and sum(row) <= SCALE
        transitions[key] = dict(zip(domain[key[1]], row, strict=True))
    for (p, e), row in zip(product(BITS, E), record["potential"], strict=True):
        assert all(type(x) is int and x >= 0 for x in row)
        for a, x in zip(domain[p], row, strict=True):
            if a in domains(E, side, p, e.start):
                assert 400000 <= x <= 1600000
                potentials[p, e, a] = x
            else:
                assert x == 0
    return transitions, potentials


def check():
    E = edges()
    for g, t in product(BITS, repeat=2):
        sizes = [len(e.supports[0])*len(e.supports[1]) for e in E
                 if e.digit == g and e.end == t]
        assert sorted(sizes) == [2, 2, 4]
    assert BASE**2 > 24  # also greater than (2+2 sqrt(2))^2
    data = json.loads((ROOT / "signing.json").read_text())
    sides = [tables(E, side, row) for side, row in zip(BITS, data, strict=True)]
    ratios = []
    for p, e, q in product(BITS, E, E):
        if e.end != q.start:
            continue
        joint = Q(1)
        for side, (d, phi) in enumerate(sides):
            def ratio(a):
                row = d[p, e.digit, q.digit, a]
                return sum(Q(SCALE*phi[e.digit, q, b], row[b]*phi[p, e, a])
                           for b in e.supports[side])
            joint *= max(ratio(a) for a in domains(E, side, p, e.start))
        ratios.append(joint)
    assert len(ratios) == 144
    assert max(ratios) < BASE**2
    print("16 local formulas, sign averages, complement and masses verified")
    print("All 144 potential inequalities hold. Largest squared ratio:", max(ratios))
    print("Certified first-order signing bound:", BASE)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
