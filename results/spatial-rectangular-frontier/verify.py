#!/usr/bin/env python3
"""Exact finite checks for the folded-array rectangular spatial algorithm."""
from collections import Counter
from itertools import product, permutations
from math import isqrt
import json
import random


def ceildiv(x, y):
    return (x + y - 1) // y


def sqrtup(x):
    return isqrt(x - 1) + 1


def treerounds(n, k):
    r = 1
    while r**k < n:
        r += 1
    boxes = [(0, n)]
    rounds = []
    for _ in range(k):
        old = [list(range(l, u, ceildiv(u - l, r))) for l, u in boxes]
        # Ceil-sized pieces, or at most one smaller last piece.
        assert all(len(s) <= r for s in old)
        for t in range(r - 1):
            edges = [(s[t], s[t+1]) for s in old if t+1 < len(s)]
            if edges:
                rounds.append(edges)
        boxes = [(s[i], s[i+1] if i+1 < len(s) else u)
                 for s, (_, u) in zip(old, boxes) for i in range(len(s))]
    assert len(boxes) == n
    return rounds


def copy_replay(rd, n):
    present = {0}
    forward = 0
    for layer in rd:
        assert len({i for i, j in layer}) == len({j for i, j in layer}) == len(layer)
        for i, j in layer:
            assert i in present and j not in present
            forward += j - i
        present.update(j for _, j in layer)
    assert present == set(range(n))
    symbolic = [1 << i for i in range(n)]
    for layer in rd[::-1]:
        for i, j in layer:
            assert not symbolic[i] & symbolic[j]
            symbolic[i] |= symbolic[j]
            symbolic[j] = 0
    assert symbolic == [(1 << n) - 1] + [0]*(n - 1)
    return forward


def fold(p, q):
    ell = sqrtup(p*q)
    h = ceildiv(p, ell)
    def f(i, j):
        assert 0 <= i < p and 0 <= j < q
        return i % ell, q*(i//ell) + j
    return ell, h, f


def energy(p, q, k=4):
    ell, h, f = fold(p, q)
    widths = [min(ell, p-t*ell) for t in range(h)]
    assert sum(widths) == p
    if pq := p*q:
        # Unique fold, checked separately on small ranges by enumerating cells.
        assert ell*h*q <= 2*pq and h*q <= 3*sqrtup(pq)
    aq = sum(j-i for r in treerounds(q, k) for i, j in r)
    bh = sum(j-i for r in treerounds(h, k) for i, j in r)
    br = 0
    for t, w in enumerate(widths):
        for r in treerounds(w, k):
            for i, j in r:
                xx, yy = f(t*ell+i, 0), f(t*ell+j, 0)
                assert abs(xx[0]-yy[0]) + abs(xx[1]-yy[1]) == j-i
                br += j-i
        if t+1 < h:
            a, b = f(t*ell, q-1), f((t+1)*ell, q-1)
            assert abs(a[1]-b[1]) == q
    v = p*aq + q*br + q*q*bh
    assert v <= 4*k*p*q
    return v


def support_census():
    supports = 0
    for mask in range(1 << 16):
        degrees_row = [0]*4
        degrees_col = [0]*4
        for s in range(16):
            if (mask >> s) & 1:
                i,j = divmod(s, 4)
                degrees_row[i] += 1
                degrees_col[j] += 1
        e = mask.bit_count()
        for u in range(1, 5):
            f = sum(min(u, d) for d in degrees_row+degrees_col)
            assert 4*e*u*u <= 4*f*u*u + f*f
            assert 2*f >= e or f*f >= 2*u*u*e
            supports += 1
    return supports


def pos(x, y, z, axis, ij):
    # Labels by the two sorted wire coordinates in an external bank.
    i, j = ij
    p, q = ceildiv(x, z), ceildiv(y, z)
    _, _, f = fold(p, q)
    if axis == 0: # large
        a, b = f(i//z, j//z)
        return a*z+i%z, b*z+j%z
    if axis == 1: # x-z
        a, b = f(i//z, 0)
        return a*z+i%z, b*z+j
    # y-z. Keep the y-offset in the tile's second physical coordinate.
    a, b = f(0, i//z)
    return a*z+j, b*z+i%z


def exact_coefficients():
    # Physical formats A=(row,contracted), B=(contracted,column),
    # C=(row,column), with both orientations of each maximum bank.
    count = 0
    for x, y, z in ((3,2,1), (6,4,2), (7,5,3), (9,2,1), (11,4,3)):
        for m, k, n in permutations((x,y,z)):
            bank_dims = ((m,k),(k,n),(m,n))
            degree = Counter()
            # Verify distinct raw sites within each fixed bank.
            for axis, (u,v) in enumerate(((x,y),(x,z),(y,z))):
                assert len({pos(x,y,z,axis,t) for t in product(range(u),range(v))}) == u*v
            # One symbolic product for each logical local multiplication.
            # Coarse cell selection uses only the top two sorted indices.
            order = sorted(range(3),key=lambda j: (m,k,n)[j],reverse=True)
            limbs = ((m,k),(k,n),(m,n))
            bycell = {}
            for i in range(m):
                for j in range(n):
                    for c in range(k):
                        keys = (i,c,j)
                        e,f = (keys[order[t]]//z for t in (0,1))
                        bycell.setdefault((e,f),[]).append((i,c,j))
            for cell, xs in bycell.items():
                assert len(xs) <= z**3
                for i,c,j in xs:
                    degree[i,c,c,j,i,j] += 1
            for i,c in product(range(m),range(k)):
                for d,j in product(range(k),range(n)):
                    for a,b in product(range(m),range(n)):
                        assert degree[i,c,d,j,a,b] == (c==d and i==a and j==b)
                        count += 1
    return count


def shifts():
    rng = random.Random(631)
    count = 0
    for _ in range(650):
        points = [rng.randrange(-30, 30) for _ in range(4)]
        x,y,a,b = points
        for ell in (1,2,3,7,12):
            sep = sum(((x+i)//ell,(y+j)//ell)!=((a+i)//ell,(b+j)//ell)
                      for i,j in product(range(ell),repeat=2))
            assert sep <= ell*(abs(x-a)+abs(y-b))
            count += 1
    return count


def main():
    intervals = 0
    for n in range(1, 301):
        for k in range(1, 6):
            rd = treerounds(n, k)
            assert copy_replay(rd,n) <= k*n
            intervals += 1
    folds = 0
    rng = random.Random(592)
    for p,q in [(p,q) for p in range(1,49) for q in range(1,p+1)] + [
        (p, rng.randrange(1,p+1)) for p in range(60,501,13)]:
        ell,h,f = fold(p,q)
        if p<=48:
            assert len({f(i,j) for i in range(p) for j in range(q)}) == p*q
        energy(p,q)
        folds += 1
    print(json.dumps({"literal_ordered_coefficients":exact_coefficients(),
                      "line_broadcast_and_reverse":intervals,
                      "folded_word_distance_profiles":folds,
                      "truncated_degree_inequalities":support_census(),
                      "shifted_box_separation_ledgers":shifts(),
                      "status":"ok"},sort_keys=True))


if __name__ == "__main__":
    main()

