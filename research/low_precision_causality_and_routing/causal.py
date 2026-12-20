"""Finite checks for CAUSAL.md. Uses only NumPy and the archived 248-term scheme."""
from collections import defaultdict
from itertools import permutations, product
from math import comb

import numpy as np

from prefix_witness import read_scheme


def rn(x, p):
    """Integer input, binary round to nearest, ties to even, no exponent limit."""
    a = abs(int(x))
    unit = 1 << max(0, a.bit_length() - int(p))
    q, r = divmod(a, unit)
    q += (2*r > unit or (2*r == unit and q % 2 == 1))
    return (1 if x >= 0 else -1) * q * unit


def strassen():
    # Row-major U, V, output C. Return W in trace convention.
    u = [[1,0,0,1], [0,0,1,1], [1,0,0,0], [0,0,0,1],
         [1,1,0,0], [-1,0,1,0], [0,1,0,-1]]
    v = [[1,0,0,1], [1,0,0,0], [0,1,0,-1], [-1,0,1,0],
         [0,0,0,1], [1,1,0,0], [0,0,1,1]]
    c = [[1,0,0,1], [0,0,1,-1], [0,1,0,1], [1,0,1,0],
         [-1,1,0,0], [0,0,0,1], [1,0,0,0]]
    a, b, d = np.asarray([u, v, c], dtype=np.int64).reshape(3, 7, 2, 2)
    return a, b, d.transpose(0, 2, 1)


def verify_scheme(u, v, w):
    r, n, _ = u.shape
    assert all(np.max(np.abs(x)) == 1 for x in (u, v, w))
    for i, j in product(range(n), repeat=2):
        lhs = u.reshape(r, -1).T @ (w[:, j, i, None] * v.reshape(r, -1))
        expect = np.zeros_like(lhs)
        for l in range(n):
            expect[i*n+l, l*n+j] = 1
        assert np.array_equal(lhs, expect)
    # If identical signed left forms have independent right factors, then
    # no nonempty subclass feeding a row can cancel there for every B.
    classes = defaultdict(list)
    for a, b in zip(u, v):
        key = a.flatten()
        key *= key[np.flatnonzero(key)[0]]
        classes[tuple(key)].append(b.flatten())
    for vectors in classes.values():
        if len(vectors) > 1:
            assert len(vectors) == 2
            a, b = vectors
            assert (a @ a)*(b @ b) > (a @ b)**2
    return len(classes)


def endpoints(u, w):
    return (np.any(u, axis=2), np.any(w, axis=1))


def hazard(u, w):
    a, c = endpoints(u, w)
    return (a.shape[1]-1-np.argmax(a[:, ::-1], axis=1)) > np.argmax(c, axis=1)


def widths(sizes, bound=127):
    return np.array([(int(s)*bound-1).bit_length() for s in sizes])


def differences():
    # Independently form the columns h_p(j) of Section 5 on a finite grid.
    # A nonzero minor modulo 1009 implies full column rank over the reals.
    prime = 1009
    checked = 0
    for s in (2, 3, 7, 16, 18, 33, 129, 257):
        m = 16
        points = range(-s*m, s*m+1)
        ps = list(range(4, (s*m-1).bit_length()))
        data = np.array([[rn(x, p)-x for p in ps] for x in points], dtype=np.int64)
        for r in sorted({1, s//2 | 1, s if s % 2 else s-1}):
            diff = data
            for t in range(s):
                if t < r:
                    diff = (diff[2:] - diff[:-2]) % prime
                else:
                    diff = (diff[2:] + diff[:-2] - 2*diff[1:-1]) % prime
            assert np.array_equal(diff, diff[::-1])
            a = diff[len(diff)//2:].copy()
            for j in range(len(ps)):
                pivot = j + np.flatnonzero(a[j:, j])[0]
                a[[j, pivot]] = a[[pivot, j]]
                a[j] = (a[j] * pow(int(a[j, j]), -1, prime)) % prime
                a[j+1:] = (a[j+1:] - a[j+1:, j, None]*a[j]) % prime
            checked += 1
    print("Full column rank for", checked, "mixed-precision difference systems.")


def exhaustive_small():
    # p=2, alphabet [-3,3]. Compare every pair of later row assignments,
    # all matrix-unit B and all 128 choices of 2 or 3 bits on the seven forms.
    u, v, w = strassen()
    assert verify_scheme(u, v, w) == 7
    a = np.array(list(product(range(-3, 4), repeat=4)))
    exact = a @ u.reshape(7, 4).T
    low = np.vectorize(rn)(exact, 2)
    good = 0
    for bits in product((2, 3), repeat=7):
        z = np.where(np.array(bits) == 2, low, exact)
        y = np.einsum("ar,rbc,rj->ajbc", z, v, w[:, :, 0]).reshape(49, 49, -1)
        invariant = np.all(y == y[:, :1, :])
        assert invariant == (bits[0] == bits[6] == 3)
        good += int(invariant)
    assert good == 32
    print("Small Strassen: 32/128 prefix-invariant precision schedules, exact enumeration.")


def recursion():
    u0, v0, w0 = strassen()
    u, w = u0, w0
    for depth in range(1, 5):
        if depth > 1:
            u = np.kron(u, u0)
            w = np.kron(w, w0)
        bad = hazard(u, w)
        sizes = np.abs(u).sum((1, 2))
        for j in range(depth+1):
            assert np.count_nonzero(bad & (sizes == 2**j)) == comb(depth, j)*(5**j * 2**(depth-j) - 3**j)
        extra = int((widths(sizes)[bad] - 7).sum())
        assert extra == depth*(5*7**(depth-1)-3*4**(depth-1))
        print(f"Strassen L={depth} R={len(u)} extra bits={extra} peak={7+depth}")
    # Direct inclusion-exclusion on a diagonal for B=E11. No expansion of
    # 7^depth terms is needed; only local products 1 and 4 can contribute.
    for depth in range(1, 10):
        p = 6 + depth
        n = 2**depth
        a = np.full(n, 64, dtype=np.int64)
        a[0], a[-1] = 1, 127
        assert a.sum() == (1 << p)
        # Add a unit to a later entry; at n=2 redistribute first.
        if n == 2:
            a[:] = (2, 126)
        for change in (0, 1):
            b = a.copy()
            b[1] += change
            assert max(b) <= 127
            total = 0
            for mask in range(n):
                term = sum(int(b[j]) for j in range(n) if (j & mask) == mask)
                total += (-1)**mask.bit_count() * rn(term, p)
            assert total == a[0]-change
    print("Diagonal one-unit witnesses verified through depth 9.")


def probe_check(u, v, w):
    # In every dangerous lane, reduce the minimal permitted width by one,
    # keeping the others at their certified widths. Target that lane alone.
    bad = hazard(u, w)
    need = widths(np.abs(u).sum((1, 2)))
    p = np.where(bad, need, 7)
    checked = 0
    for r in np.flatnonzero(bad & (need > 7)):
        i = np.flatnonzero(w[r].any(axis=0))[0]
        h, f = np.argwhere(u[r] != 0)[-1]
        assert h > i
        j = np.flatnonzero(w[r, :, i])[0]
        b, c = np.argwhere(v[r] != 0)[0]
        budget = (1 << (int(p[r])-1)) + 1
        a = np.sign(u[r])
        budget -= np.count_nonzero(a)
        for x, y in np.argwhere(a != 0):
            step = min(126, budget)
            a[x, y] *= 1+step
            budget -= step
        assert budget == 0
        base = a.copy()
        base[h, f] -= u[r, h, f]
        def evaluate(data, precisions):
            z = np.einsum("rxy,xy->r", u, data)
            q = np.array([rn(zr, pr) for zr, pr in zip(z, precisions)])
            return int(q @ (v[:, b, c]*w[:, j, i]))
        lower = p.copy()
        lower[r] -= 1
        x = evaluate(base, p)
        assert evaluate(a, p) == evaluate(base, lower) == x
        assert abs(evaluate(a, lower)-x) == 1
        checked += 1
    return checked


def archive():
    u, v, w = read_scheme()
    orders = np.array(list(permutations(range(7))))
    all_scores = []
    for k in range(3):
        for reverse, (a, b, c) in enumerate(((u, v, w), tuple(x.transpose(0, 2, 1) for x in (v, u, w)))):
            classes = verify_scheme(a, b, c)
            left, out = endpoints(a, c)
            danger = (6 - left[:, orders[:, ::-1]].argmax(axis=2)) > out[:, orders].argmax(axis=2)
            need = widths(np.abs(a).sum((1, 2)))
            cost = danger.T @ (need-7)
            promotions = [danger.T @ (need > p).astype(np.int64) for p in range(7, 13)]
            peak = np.max(np.where(danger, need[:, None], 7), axis=0)
            scores = np.stack([cost, peak, *promotions], axis=1)
            all_scores.append(scores)
            probes = probe_check(a, b, c)
            assert probes == promotions[0][0]
            print("role", 2*k+reverse, "classes", classes, "identity", scores[0].tolist(),
                  "one-lane probes", probes)
        u, v, w = v, w, u
    scores = np.concatenate(all_scores)
    assert scores.shape == (30240, 8)
    assert scores[0].tolist() == [457, 12, 179, 142, 93, 33, 10, 0]
    assert scores.min(axis=0).tolist() == [416, 12, 168, 128, 76, 27, 5, 0]
    assert scores.max(axis=0).tolist() == [522, 13, 203, 167, 107, 47, 12, 1]
    print("Columns: extra bits, peak p, promotions above p=7,8,9,10,11,12")
    print("min", scores.min(axis=0).tolist(), "max", scores.max(axis=0).tolist())
    for col in (0, 1, 2, 3, 6):
        role, index = divmod(int(scores[:, col].argmin()), len(orders))
        print("minimum column", col, "role", role, "order", (orders[index]+1).tolist(),
              "scores", all_scores[role][index].tolist())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    differences()
    exhaustive_small()
    recursion()
    archive()
