"""Local diagonal extensions of the ordinary LITA edge pair over Q."""
import itertools
from fractions import Fraction
from pathlib import Path
import sys

import numpy as np
import sympy as sp

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "neon-lita-omega" / "ref" / "lita-repo" / "scripts"))
import lita


def variables(tag):
    return sp.symbols(" ".join(k+tag for k in "a b c d A B C D ui uj g ri Ri ci Ci rj Rj cj Cj".split()))


def pair(legs, diagonals):
    # The third vertex of an ordinary pair has total weight 2-1-1 = 0.
    def values(v, diag):
        a, b, c, d, A, B, C, D, ui, uj, g, ri, Ri, ci, Ci, rj, Rj, cj, Cj = v
        y = ((diag[0], (a, b, c, d)), ((A, B, C, D), diag[1]))
        rows = ((ri, -ri, -Ri, Ri), (rj, -rj, -Rj, Rj))
        cols = ((ci, -Ci, -ci, Ci), (cj, -Cj, -cj, Cj))
        return y, rows, cols

    data = [values(*p) for p in zip(legs, diagonals)]
    total = 0
    for i, j, k in itertools.product(range(2), repeat=3):
        if i == j == k:
            continue
        for u, v, w in itertools.product(range(2), repeat=3):
            total += ((-1)**(u+v+w) * data[0][0][i][j][2*u+v] *
                      data[1][0][j][k][2*v+w] * data[2][0][k][i][2*w+u])

    for i, j in [(0, 1), (1, 0)]:
        for b, a, c, sign in [(0, 2, 1, 1), (3, 1, 2, -1)]:
            factors = []
            for y, rows, cols in data:
                edge = y[i][j]
                r = [rows[j][t] - y[j][i][t] - y[j][j][t] for t in range(4)]
                q = [cols[i][t] - y[j][i][t] - y[i][i][t] for t in range(4)]
                factors.append([(edge[b], r[b]+q[b]), (-edge[b], r[a]+q[c]),
                                (edge[a], r[c]-q[b]), (edge[c], q[a]-r[b])])
            # Keep just the terms using the chosen directed edge in two factors.
            for pattern in [(0, 0, 0), (1, 2, 3), (3, 1, 2), (2, 3, 1)]:
                for slot in range(3):
                    total -= sign * sp.prod(factors[m][t][int(m == slot)]
                                            for m, t in enumerate(pattern))
    return sp.expand(total)


def rotations(templates):
    return [t[j:] + t[:j] for t in templates for j in range(3)]


def reference(v):
    a, b, c, d, A, B, C, D, ui, uj, g, ri, Ri, ci, Ci, rj, Rj, cj, Cj = v
    return rotations([
        (-c-d, b+d, 2*(D+g)-Rj-Ci), (c+d, b+C-g, B+D+a+c+ui),
        (a+c, 2*(A+g)-rj-ci, a+b), (-a-c, A+B+c+d+uj, b+C-g),
        (-C-D, B+D, 2*(d+g)-Ri-Cj), (C+D, B+c-g, b+d+A+C+uj),
        (A+C, 2*(a+g)-ri-cj, A+B), (-A-C, a+b+C+D+ui, B+c-g),
    ])


def ordinary(v):
    ui, uj, g = v[8:11]
    return [(g, u-g, -g, g) for u in (ui, uj)]


def pooled(legs):
    def term(x, y, z):
        a, b, c, d, A, B, C, D = y[:8]
        ui, uj = z[8:10]
        return x[10]*(-(a+c)*uj-(A+C)*ui+(z[2]+z[3])*y[8]+(z[6]+z[7])*y[9])
    return sp.expand(sum(term(*triple) for triple in rotations([legs])))


def coefficients(poly, rows, cols):
    return sp.Matrix([poly.coeff(a).coeff(b) for a in rows for b in cols])


def classify():
    legs = [variables(tag) for tag in "123"]
    diag = list(map(ordinary, legs))
    target = pair(legs, diag)
    terms = list(map(reference, legs))
    actual = sum(x[0]*y[1]*z[2] for x, y, z in zip(*terms))
    difference = sp.expand(target-actual)
    assert difference == pooled(legs)
    assert len(sp.Add.make_args(difference)) == 24

    # Each of the 24 factors on the first leg may shift independently.
    # Pooling is unrestricted on monomials with fewer than two edge entries.
    h = sp.symbols("h0:8")
    shifted = pair(legs, [[h[:4], h[4:]], diag[1], diag[2]])
    x, y = legs[1][:8], legs[2][:8]
    dyads = sp.Matrix.hstack(*(coefficients(sp.expand(a[1]*b[2]), x, y)
                              for a, b in zip(terms[1], terms[2])))
    directions = sp.Matrix.hstack(*(coefficients(shifted.coeff(t), x, y) for t in h))
    assert dyads.rank() == 24 and dyads.row_join(directions).rank() == 27
    allowed = sp.eye(8)[:, [1, 2, 5, 6]].row_join(sp.Matrix([1, 0, 0, 1, 1, 0, 0, 1]))
    correction = dyads.gauss_jordan_solve(directions*allowed)[0]
    assert dyads*correction == directions*allowed
    # pi in each direction occurs twice. Both copies see only the common shift.
    assert correction[[4, 11, 16, 23], :] == sp.ones(4, 1)*sp.Matrix([[0, 0, 0, 0, -1]])
    print("Reference residual: 24 monomials, all accounted for by pooling")
    print("Dyads: rank 24, augmented rank 27; five allowed diagonal directions")
    print("pi shifts:", list(correction[4, :]))


def pivot(lift, i, j):
    x = lift.signed_entry
    return x(0, i, i) + x(1, i, j) + x(2, j, i) + x(3, j, j)


def check_reference():
    lift = lita._Lift(32)
    s, t = lift.D, lift.t
    y = lift.entry
    keys = set()
    zeros = []
    for i, j in itertools.permutations(range(s), 2):
        f = pivot(lift, i, j)
        keys.add(tuple(sorted(f.numerators.items())))
        pi = y(1, i, j) + y(2, j, i) - lift.g
        assert not (pi - (f-3*lift.g))
        if not pi:
            zeros.append((i, j))
    assert len(keys) == 240 and zeros == [(0, 1)]
    for i in range(s):
        p = lambda j: y(0, j, i) + y(2, j, i)
        q = lambda j: y(2, i, j) + y(3, i, j)
        for form in (p, q):
            assert not form(i)
            assert not (lita._Form.sum(form(j) for j in range(s) if j != i) - t*form(s))
    scheme = lita.lita(32)
    catalog = Path(lita.__file__).resolve().parents[1] / "schemes/32x32x32_r14180.npz"
    with np.load(catalog, allow_pickle=False) as src:
        for axis, name in zip((scheme.U, scheme.V, scheme.W), "uvw"):
            for key, array in axis.arrays(name).items():
                assert np.array_equal(array, src[key]), key
    assert scheme.rank == 14180
    baseline = itertools.chain.from_iterable(f(lift) for f in (
        lita._triangles, lita._ordinary_edges, lita._boundary_edges, lita._center))
    assert unit_entry(baseline) == (14180, 1)
    print("32x32: all 240 pivot forms distinct, pooled sums verified; all 12 catalog arrays match")


def cycle_candidate():
    lift = lita._Lift(32)
    s, t = lift.D, lift.t
    x = lift.signed_entry
    g = [None]*s
    # Each odd cycle solves g_i + g_j = 2 pivot(i,j)/3 without a consistency constraint.
    for cycle in (list(range(3)), list(range(3, s))):
        edges = list(zip(cycle, cycle[1:] + cycle[:1]))
        rhs = [2*pivot(lift, i, j)/3 for i, j in edges]
        g[cycle[0]] = lita._Form.sum((-1)**i * f for i, f in enumerate(rhs))/2
        for (i, j), f in zip(edges[:-1], rhs):
            g[j] = f-g[i]
        assert not (g[cycle[-1]] + g[cycle[0]] - rhs[-1])
    lift.g = lita._Form.sum(g)/s
    for i in range(s):
        lift.column0[i] = x(2, i, i) + g[i]
        lift.column1[i] = x(3, i, i) - g[i]
    lift.column1[s] = -lift.g - x(1, s, s) - lift.rho[s]
    lift.column0[s] = lita._Form.sum(lift.column0[:s]+lift.column1[:s])/t - lift.column1[s]
    lift._adjusted.clear()
    y = lift.entry
    for b in (0, 3):
        for i in range(s+1):
            lift.rows[b][i] = lita._Form.sum(lift.weight(j)*y(b, i, j) for j in range(s+1))
            lift.columns[b][i] = lita._Form.sum(lift.weight(j)*y(b, j, i) for j in range(s+1))

    yield from lita._triangles(lift)
    for i, j in itertools.permutations(range(s), 2):
        a, b, c, d = (y(k, i, j) for k in range(4))
        A, B, C, D = (y(k, j, i) for k in range(4))
        avg = (g[i]+g[j])/2
        pi = b+C-avg
        yield from lita._cyclic(-c-d, b+d, 2*(D+avg-lift.half_sum(3, i, j)))
        yield from lita._cyclic(a+c, 2*(A+avg-lift.half_sum(0, i, j)), a+b)
        if pi:
            yield from lita._cyclic(c+d, pi, B+D+a+c+y(1, i, i)+g[i])
            yield from lita._cyclic(-a-c, A+B+c+d+y(1, j, j)+g[j], pi)
    yield from lita._boundary_edges(lift)
    yield from lita._center(lift)


def unit_entry(terms):
    count = 0
    value = Fraction(0)
    for row in terms:
        assert all(row)
        count += 1
        value += Fraction(sp.prod(f.numerators.get(0, 0) for f in row),
                          sp.prod(f.denominator for f in row))
    return count, value


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    classify()
    check_reference()
    count, value = unit_entry(cycle_candidate())
    assert (count, value) == (14090, Fraction(-56501, 37632))
    print(f"Rejected {count} products: E00 times E00 gives entry (0,0) = {value}, expected 1")
