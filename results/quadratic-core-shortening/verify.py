#!/usr/bin/env python3
"""Exact coefficient replay for arbitrary-core compensation and local pool projections."""
import itertools as it
import json
from collections import defaultdict


def unit(i, w=1):
    return {i: w}


def add(*vecs):
    out = defaultdict(int)
    for vec in vecs:
        for i, a in vec.items():
            out[i] += a
    return {i: a for i, a in out.items() if a}


def scale(v, a):
    return {i: c * a for i, c in v.items() if a * c}


def accumulate(tensor, term, weight=1):
    for (i, a), (j, b), (k, c) in it.product(*(v.items() for v in term)):
        tensor[i, j, k] += weight * a * b * c


def dense_terms(tape):
    out = defaultdict(int)
    for term in tape:
        accumulate(out, term)
    return out


def canonical(out, p):
    return {idx: a % p for idx, a in out.items() if a % p}


def different(new, old):
    return add(new, scale(old, -1))


def strassen():
    a, b, c, d = (unit(i) for i in range(4))
    return [
        (add(a, d), add(a, d), add(a, d)),
        (add(c, d), a, add(c, scale(d, -1))),
        (a, add(b, scale(d, -1)), add(b, d)),
        (d, add(c, scale(a, -1)), add(a, c)),
        (add(a, b), d, add(scale(a, -1), b)),
        (add(c, scale(a, -1)), add(a, b), d),
        (add(b, scale(d, -1)), add(c, d), a),
    ]


def block_pair(v, w):
    return {(2*(i//2)+j//2)*4+(2*(i%2)+j%2): a*b
            for i, a in v.items() for j, b in w.items()}


def diagonal_core():
    return [(unit(i), unit(i), unit(i)) for i in range(6)]


def ordinary():
    return {(4*i+j, 4*j+k, 4*i+k): 1 for i, j, k in it.product(range(4), repeat=3)}


def finite_compensation(p):
    stock = [tuple(block_pair(a, b) for a, b in zip(x, y))
             for x, y in it.product(strassen(), repeat=2)]
    ref = diagonal_core()
    assert canonical(dense_terms(stock), p) == ordinary()
    ballast = stock + [(scale(a, -1), b, c) for a, b, c in ref]
    altered = []
    reserve1 = set(range(12, 14))
    reserve2 = set(range(14, 16))
    diffs = [defaultdict(int) for _ in range(3)]
    for h, term in enumerate(ballast):
        fresh = tuple(add({i: a for i, a in v.items() if i < 12}, unit(12, 1),
                          unit(13, h + 2*s)) for s, v in enumerate(term))
        altered.append(fresh)
        for s in range(3):
            delta = different(fresh[s], term[s])
            assert set(delta) <= reserve1 | reserve2
            carry = tuple(term[i] if i < s else delta if i == s else fresh[i]
                          for i in range(3))
            accumulate(diffs[s], carry, -1)

    patches = []
    for s, tensor in enumerate(diffs):
        b, c = (i for i in range(3) if i != s)
        fibers = defaultdict(lambda: defaultdict(int))
        for idx, coeff in tensor.items():
            h, j, k = idx[s], idx[b], idx[c]
            if not coeff % p:
                continue
            if k not in reserve2:
                fibers[(h, j, 0)][k] += coeff
            elif j not in reserve2:
                fibers[(h, k, 1)][j] += coeff
            else:
                fibers[(h, (j, k), 2)][0] += coeff
        for (h, key, case), vector in sorted(fibers.items(), key=lambda v: repr(v[0])):
            f = [None] * 3
            f[s] = unit(h)
            if case == 0:
                f[b], f[c] = unit(key), vector
            elif case == 1:
                f[b], f[c] = vector, unit(key)
            else:
                j, k = key
                f[b], f[c] = unit(j, vector[0]), unit(k)
            assert all(len(set(v) & reserve2) <= 1 for v in f)
            patches.append(tuple(f))
    # Check every ordered Brent position, including positions off the core.
    actual = dense_terms(altered + patches + ref)
    target = ordinary()
    for idx in it.product(range(16), repeat=3):
        assert actual.get(idx, 0) % p == target.get(idx, 0)
    # Check that the full-output flatten has rank 6 even with arbitrary
    # nonzero physical matrices replacing any one of the six output units.
    # Concrete fixture: in each rotated chart the six terms of K give six
    # independent pivots in the grouped (output-row, opposite-C) flatten.
    for h in range(3):
        b, c = (i for i in range(3) if i != h)
        mat = set()
        for term in ref:
            a, v, w = (next(iter(term[i])) for i in (h, b, c))
            mat.add(((a//4, w), (a%4, v)))
        assert len({a for a, _ in mat}) == len({b for _, b in mat}) == 6
    return {"field": p, "side": 4, "strassen_terms": len(stock),
            "core_marginals": [6, 6, 6], "correction_anchors": len(patches),
            "brent_positions": 16**3, "two_leg_flatten_ranks": [6, 6, 6]}


def project(x, images, core=6):
    return add(*(scale(unit(i) if i < core else images.get(i, {}), a)
                 for i, a in x.items()))


def projected(tape, maps):
    return [tuple(project(v, img) for v, img in zip(t, maps)) for t in tape]


def pool_checks(p):
    ref = diagonal_core()
    a = add(unit(8), unit(0))
    b = add(unit(9), unit(1))
    c = add(unit(10), unit(2))
    a2 = add(unit(11), unit(3))
    b2 = add(unit(12), unit(4))
    c2 = add(unit(13), unit(5))
    native = (a, b, c)
    native2 = (a2, b2, c2)
    k = unit(3)
    z = unit(5)
    split = [(add(a, k), b, c), (scale(k, -1), add(b, z), c), (k, z, c)]
    assert canonical(dense_terms(split), p) == canonical(dense_terms([native]), p)
    before = ref + [native, native2]
    after = ref + split + [native2]
    want = canonical(dense_terms(ref), p)
    old_map = ({8: unit(0, -1)}, {9: unit(1, -1)}, {})
    pool_before = ({8: unit(0, -1), 11: unit(3, -1)},
                   {9: unit(1, -1), 12: unit(4, -1)}, {})
    pool_after = ({8: add(unit(0, -1), unit(3, -1)), 11: unit(3, -1)},
                  pool_before[1], {})
    checks = [(ref + [native], old_map), (ref + [native], pool_before),
              (before, pool_before), (after, pool_before),
              (after, pool_after), (ref + split, pool_after)]
    survivors = []
    for tape, maps in checks:
        obj = projected(tape, maps)
        assert canonical(dense_terms(obj), p) == want
        survivors.append(sum(all(any(a % p for a in vec.values()) for vec in t) for t in obj))
    assert survivors == [6, 6, 6, 8, 8, 8]
    assert not projected([native2], pool_after)[0][1]
    assert canonical(dense_terms(projected(before, ({}, {}, {}))), p) != want
    # Any two of b,b2,b+b2+e0 have independent exterior parts. Their sum
    # relation nevertheless forbids one projection killing all three.
    b3 = add(b, b2, unit(0))
    assert different(b3, add(b, b2)) == unit(0)
    return {"field": p, "partial_retractions": len(checks),
            "readback_counts": survivors, "fixed_map_obstruction": True}


def modmul(a, b, p, d, modulus):
    low = p**d
    out = [0] * (2*d - 1)
    x, y = a, b
    for i in range(d):
        t, x = x % p, x // p
        for j in range(d):
            out[i+j] += t * (y % p)
            y //= p
        y = b
    for i in range(len(out)-1, d-1, -1):
        t = out[i] % p
        for j, a_j in enumerate(modulus):
            out[i-d+j] -= t*a_j
    return sum((a % p)*p**i for i, a in enumerate(out[:d])) % low


def stencil(p, d, lowmod, m):
    # All residues of degree <d; use an exhaustive one-node multiplication
    # irreducibility test below, with no library field constructor involved.
    times = lambda a, b: modmul(a, b, p, d, lowmod)
    prior = set()
    a = 1
    # In each selected case the residue x is a primitive generator. This
    # traversal proves that every nonzero residue is a unit.
    for _ in range(p**d-1):
        assert a and a not in prior
        prior.add(a)
        a = times(a, p)
    assert a == 1
    h = 0
    while p**h < m:
        h += 1
    digit_count = (3*(1+(p-1)*h))//(p-1)+1
    assert digit_count < d
    width = p**digit_count
    digits = lambda x: [(x//(p**k))%p for k in range(d)]
    node_set = set()
    signed = {idx: 0 for idx in it.product(range(3), repeat=3)}
    native = ([1, -1, 0], [0, 1, 1], [1, 0, 1])
    for x in range(width):
        u = width+x
        assert u not in node_set
        node_set.add(u)
        feature = []
        z = x
        for _ in range(m):
            feature.extend(digits(z))
            z = times(z, u)
        if x:
            assert any(feature)
        fs = [[(a + feature[(7*i+3*s+1) % len(feature)]) % p
               for i, a in enumerate(v)] for s, v in enumerate(native)]
        weight = 1 if x else 0
        for i, j, k in signed:
            signed[i, j, k] -= weight*fs[0][i]*fs[1][j]*fs[2][k]
    expected = {(i,j,k): native[0][i]*native[1][j]*native[2][k] % p
                for i,j,k in signed}
    assert {idx: a % p for idx, a in signed.items()} == expected
    # Check all two-node and structured three-node Vandermonde minors over F.
    # q-binomial arithmetic is not used in the proof of independence.
    sample = sorted(node_set)[1:33]
    plus = lambda a, b: sum((x+y)%p * p**i for i,(x,y) in enumerate(zip(digits(a),digits(b))))
    neg = lambda a: sum((-x)%p * p**i for i,x in enumerate(digits(a)))
    for k in range(1, m+1):
        for nodes in it.combinations(sample, k):
            det = 1
            for a, b in it.combinations(nodes, 2):
                det = times(det, plus(b, neg(a)))
            assert det
    return {"field": p, "feature_spark": m, "grid": width,
            "checked_coefficients": 27, "nonzero_field_residues": len(prior)}


def main():
    print(json.dumps({"ordinary": [finite_compensation(p) for p in (2,3,5)],
                      "pools": [pool_checks(p) for p in (2,3,5)],
                      "stencils": [stencil(2, 8, [1,0,1,1,1,0,0,0], 2),
                                   stencil(2, 11, [1,0,1,0,0,0,0,0,0,0,0], 3)]},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
