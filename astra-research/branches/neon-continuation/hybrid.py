"""Finite checks and exact budget selection for HYBRID.md. All arithmetic is rational."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, isqrt, lcm

import numpy as np

from schatten import choose, ref

REGULAR2 = Q(64, 27)


def mass2(h, centers):
    return 4**centers * REGULAR2**(h-centers)


def leaf_count(depth, threshold2):
    """Stop when the squared ideal path cost first reaches threshold2."""
    @cache
    def descend(h, centers):
        if h == depth:
            return 1
        if mass2(h, centers) >= threshold2:
            return 8**(depth-h)
        return descend(h+1, centers+1) + 6*descend(h+1, centers)
    return descend(0, 0)


def choose_threshold(depth, budget):
    if depth < 1 or budget < 7**depth:
        raise ValueError("Require depth >= 1 and at least 7**depth bilinear products")
    values = sorted({mass2(h, j) for h in range(depth+1) for j in range(h+1)})
    lo, hi = -1, len(values)-1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if leaf_count(depth, values[mid]) <= budget:
            hi = mid
        else:
            lo = mid
    assert leaf_count(depth, values[hi]) <= budget
    assert lo < 0 or leaf_count(depth, values[lo]) > budget
    return values[hi]


def direct_count(depth, threshold2):
    # At h, an unswitched rank-seven prefix has only seven children.
    # Count by first crossing from a prefix strictly below the threshold.
    if threshold2 <= 1:
        return 8**depth
    count = 0
    for h in range(depth):
        for j in range(h+1):
            x = mass2(h, j)
            if x >= threshold2:
                continue
            prefix_count = comb(h, j)*6**(h-j)
            for factor, copies in ((4, 1), (REGULAR2, 6)):
                if x*factor >= threshold2 or h+1 == depth:
                    count += prefix_count*copies*8**(depth-h-1)
    return count


def log_bounds(q):
    """Enclose natural log via the odd series for twice the inverse hyperbolic tangent."""
    assert 1 < q <= 3
    x = (q-1)/(q+1)
    part = 2*sum(x**i/i for i in range(1, 101, 2))
    return part, part + 2*x**101/(101*(1-x*x))


def exp_bounds(x):
    assert 0 < x < 1
    term = total = Q(1)
    for i in range(1, 24):
        term *= x/i
        total += term
    return total, total + 2*term*x/24


def check_exponents():
    two, three, ratio = map(log_bounds, (Q(2), Q(3), Q(8, 7)))
    regular = [3*two[i]-Q(3, 2)*three[1-i] for i in (0, 1)]
    s = Q("0.28404316829738"), Q("0.28404316829739")
    for j in (0, 1):
        i = 1-j
        mass = exp_bounds(s[j]*two[i])[i]+6*exp_bounds(s[j]*regular[i])[i]
        assert (mass < 8 if j == 0 else mass > 8)
    beta = [ratio[i]/(s[1-i]*two[1-i]) for i in (0, 1)]
    assert Q("0.678224648377") < beta[0] <= beta[1] < Q("0.678224648378")
    z = exp_bounds(s[0]*two[0])[0]/8
    critical = z+(1-z)*regular[0]/two[1]
    assert critical > Q("0.6800033") > beta[1]
    print("0.28404316829738 < s < 0.28404316829739")
    print("0.678224648377 < beta < 0.678224648378")


def basis(depth):
    """Dyadic determinant-one approximation to the equilateral basis."""
    d = 1 << (10+2*depth.bit_length())
    a = Q(isqrt(isqrt(4*d**4//3)), d)
    b = Q(isqrt(isqrt(3*d**4//4)), d)
    assert a**4 <= Q(4, 3) < (a+Q(1, d))**4
    assert b**4 <= Q(3, 4) < (b+Q(1, d))**4

    def shear(x):
        return np.array([[1, x], [0, 1]], dtype=object)

    p = shear(a-1)@shear(1).T@shear(b-1)@shear(-a).T@shear(Q(1, 2))
    inv = np.array([[p[1, 1], -p[0, 1]], [-p[1, 0], p[0, 0]]], dtype=object)
    assert np.array_equal(p@inv, np.eye(2, dtype=object))
    return p, inv


def kernel(depth):
    p, inv = basis(depth)
    terms = []
    for weight, *legs in ref.strassen_2x2()[-1]:
        fields = []
        for form in legs:
            x = p@np.array([form.get(i, 0) for i in range(4)], dtype=object).reshape(2, 2)@inv
            fields.append({j: Q(v) for j, v in enumerate(x.flat) if v})
        terms.append((weight, *fields))
    for _, *legs in terms:
        for form in legs:
            for x in form.values():
                assert x.denominator.bit_count() == 1
    assert ref.verify_brent(2, 2, 2, terms) == 64
    return terms


def shifted(terms, code):
    bits = [(code >> i) & 1 for i in range(6)]
    perm = [[b, 1-b] for b in bits[:3]]
    signs = [[1, 1-2*b] for b in bits[3:]]
    return ref.apply_sym_square(terms, 2, *perm, *signs)


def projectors(terms, depth):
    # Two families suffice for the Frobenius, Frobenius to spectral endpoint.
    # Include the cyclic orders as an additional check and reuse the six-family chooser.
    family = np.empty((6, 7, 8, 8), dtype=object)
    for r, (_, *forms) in enumerate(terms):
        legs = [np.array([leg.get(i, Q(0)) for i in range(4)], dtype=object).reshape(2, 2)
                for leg in forms]
        for j in range(3):
            u, v, w = legs[j:]+legs[:j]
            lam = Q(1) if r == 0 else (w*w).sum()
            value2 = (u*u).sum()*(v*v).sum()*lam
            if r == 0:
                assert value2 == 4
            else:
                assert value2 <= REGULAR2*(1+Q(1, depth**2))**2
            for side, (leg, gram) in enumerate(((u, w@w.T), (v, w.T@w))):
                assert np.array_equal(gram@gram, lam*gram)
                f = np.kron(np.outer(leg, leg), gram) / ((leg*leg).sum()*lam)
                assert np.array_equal(f.T, f) and np.array_equal(f@f, f)
                assert np.trace(f) == (2 if r == 0 else 1)
                family[2*j+side, r] = f
    return family


def build(depth):
    terms = kernel(depth)
    base = projectors(terms, depth)
    scale = lcm(*(x.denominator for x in base.flat))
    scaled = np.array([int(x*scale) for x in base.flat], dtype=object).reshape(base.shape)
    p = np.empty((64, *base.shape), dtype=object)
    for code in range(64):
        assert ref.verify_brent(2, 2, 2, shifted(terms, code)) == 64
        transforms = []
        for i in range(3):
            transform = np.zeros((2, 2), dtype=object)
            for j in (0, 1):
                transform[j ^ (code >> i & 1), j] = (-1)**(j*(code >> (i+3) & 1))
            transforms.append(transform)
        for leg in range(3):
            a, b, c = transforms[leg:]+transforms[:leg]
            for side, transform in enumerate((np.kron(np.kron(a, b), c), np.kron(np.kron(b, c), a))):
                i = 2*leg+side
                p[code, i] = transform@scaled[i]@transform.T
    assert all(np.array_equal(m, 64*scale*np.eye(8, dtype=object)) for m in p.sum(axis=(0, 2)))
    for code in (1, 26, 47, 63):
        assert np.array_equal(p[code], scale*projectors(shifted(terms, code), depth))
    return terms, p, scale


def replay():
    from verify_execution_exact import matmul_ref, mul_block_fsm, rand_mat
    depth = 4
    terms, p, scale = build(depth)
    schedule = choose(2, p, scale)
    classic = [(Q(1), {2*i+j: 1}, {2*j+k: 1}, {2*k+i: 1})
               for i, j, k in product(range(2), repeat=3)]
    budget = 7**depth+4**depth
    threshold2 = choose_threshold(depth, budget)
    rows, transitions = {}, {}

    def visit(path, centers, classical):
        h = len(path)
        if h == depth:
            return
        classical = classical or mass2(h, centers) >= threshold2
        node = classic if classical else shifted(terms, schedule[path[h-h%2:]])
        rows[path] = node
        transitions[path] = [path+(r,) for r in range(len(node))]
        for r, child in enumerate(transitions[path]):
            visit(child, centers+(r == 0), classical)

    visit((), 0, False)
    assert {len(t) for t in rows.values()} == {7, 8}
    a, b = rand_mat(16, 888), rand_mat(16, 889)
    counts = {"mults": 0, "adds": 0}
    assert mul_block_fsm(a, b, (), 2, rows, transitions, counts) == matmul_ref(a, b)
    assert counts["mults"] == leaf_count(depth, threshold2) <= budget
    print("Mixed 16 by 16 replay, bilinear leaf products:", counts["mults"], "budget:", budget)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_exponents()
    for depth in (1, 2, 4, 8, 16, 32, 64):
        for extra in (0, 1, 4**depth, 7**depth//depth, 8**depth-7**depth):
            bound = 7**depth+extra
            threshold = choose_threshold(depth, bound)
            assert leaf_count(depth, threshold) == direct_count(depth, threshold) <= bound
    print("35 budget checks by two separate counts")
    replay()
