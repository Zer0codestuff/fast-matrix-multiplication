#!/usr/bin/env python3
"""Check the rational identities and their termwise integral specialization."""

import ast
import json
import operator
from itertools import product

import sympy as sp

from verify import HERE, read_corners, verify

x, y, z, u, v, a, b, s = sp.symbols("x y z u v a b s")
symbols = {str(q): q for q in (x, y, z, u, v, a, b)}
operations = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
              ast.Div: operator.truediv, ast.Pow: operator.pow}


def expression(node):
    if isinstance(node, ast.Name):
        return symbols[node.id]
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return sp.Integer(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -expression(node.operand)
    if isinstance(node, ast.BinOp):
        return operations[type(node.op)](expression(node.left), expression(node.right))
    raise ValueError(ast.dump(node))


def degree(d, i, weights):
    r, c = divmod(i, 10)
    p, q, t = weights
    if d == 0:
        return p[r] + q[c]
    if d == 1:
        return -q[r] + t[c]
    return -p[r] - t[c]


def check_family(family):
    weights = ({1: 0, 2: 0}, {1: -2, 2: -2, 3: 1, 4: 0}, {1: 0, 2: 2})
    assert len(family) == 11
    equations = {}
    for term in family:
        assert len(term) == 3 and 11 not in term[0]
        for ix in product(*term):
            if sum(degree(d, i, weights) for d, i in enumerate(ix)) <= 0:
                value = sp.prod(f[i] for f, i in zip(term, ix))
                equations[ix] = equations.get(ix, 0) + value
    expected = {(10*i+k, 10*k+j, 10*i+j)
                for i, k, j in product((1, 2), range(1, 5), (1, 2))
                if (i, k) != (1, 1)}
    assert expected <= equations.keys() and len(equations) == 67
    for ix, value in equations.items():
        assert sp.cancel(value - int(ix in expected)) == 0, ix
    print(len(equations), "active equations over Q(x,y,z,u,v,a,b) verified")


def check_curve(family):
    weights = ({1: 0, 2: -1}, {1: -1, 2: -1, 3: 1, 4: 0}, {1: 0, 2: 2})
    replacements = {x: s**2, y: s, z: s, u: 1, v: 1, a: 0, b: 0}
    tape = read_corners()[4]
    # The third product needs a pivot change before restricting to z = y.
    pivot = family[2][2][22]
    family[2][1] = {i: sp.cancel(q * pivot) for i, q in family[2][1].items()}
    family[2][2] = {i: sp.cancel(q / pivot) for i, q in family[2][2].items()}
    checked = 0
    for term, stored in zip(family, tape):
        values = []
        for d, f in enumerate(term):
            row = {}
            for i, q in f.items():
                value = sp.cancel(q.xreplace(replacements) * s**degree(d, i, weights))
                assert not value.has(sp.zoo, sp.nan)
                row[i] = value
            values.append(row)
        polynomials = []
        for row, f in zip(values, stored):
            p = dict.fromkeys(row, 0)
            for i, e, c in f:
                p[i] += c * s**e
            polynomials.append(p)
        # Equality of the individual three-way products through degree zero
        # allows a change of scalar units among their three factors.
        for ix in product(*values):
            exact = sp.prod(f[i] for f, i in zip(values, ix))
            finite = sp.prod(f[i] for f, i in zip(polynomials, ix))
            num, den = sp.cancel(exact - finite).as_numer_denom()
            if num != 0:
                assert sp.Poly(num, s).terms()[-1][0] > sp.Poly(den, s).terms()[-1][0]
            checked += 1
    verify(tape, 4, True)
    print(checked, "term coordinates agree through degree zero on the integral curve")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    data = json.loads((HERE / "family.json").read_text())
    family = [[{int(i): expression(ast.parse(q, mode="eval").body) for i, q in f.items()}
               for f in term] for term in data]
    check_family(family)
    check_curve(family)
