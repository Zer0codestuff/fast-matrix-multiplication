"""Exact finite replays for PROOF.md. All indices in this file start at 1 for labels."""
import sys

if not __debug__ or sys.flags.optimize:
    print("Assertions must be enabled.", file=sys.stderr)
    raise SystemExit(2)

from collections import Counter
from itertools import product
from math import comb, gcd, isqrt
from fractions import Fraction


def defect(k, r):
    return sum(i**(k-1) for i in range(1, r+1)) - r - k*comb(r, 2)


def near(x):
    return max(Counter(x).values()) >= len(x)-1


def weights(k, r, m=0):
    if isinstance(m, str):
        assert len(m) == r and all(0 <= int(c) < k for c in m)
        return [{i: k**i * (1-k if j == int(m[i-1]) else 1)
                 for i in range(1, r+1)} for j in range(k)]
    return [{i: k**i * (1-k if j == int(i <= m) else 1)
             for i in range(1, r+1)} for j in range(k)]


def score(w, x):
    return sum(a[i] for a, i in zip(w, x))


def check_core(k, r, m):
    w = weights(k, r, m)
    words = list(product(range(1, r+1), repeat=k))
    neg = set()
    for x in words:
        s = score(w, x)
        assert (s == 0) == (len(set(x)) == 1)
        if len(set(x)) > 1:
            assert (s < 0) == (x[int(max(x) <= m)] == max(x))
        if s < 0 and not near(x):
            neg.add(x)
    assert len(neg) == defect(k, r)
    # Check the torus packing and the exact attainment per orbit.
    todo = {x for x in words if not near(x)}
    while todo:
        x = min(todo)
        a = sorted(set(x))
        orbit = {tuple(a[(a.index(i)+t) % len(a)] for i in x)
                 for t in range(len(a))}
        assert len(orbit) == len(a) and orbit <= todo
        assert sum(score(w, z) for z in orbit) == 0
        assert len(orbit & neg) == 1
        todo -= orbit
    if not m:
        for i in range(1, r+1):
            h = sum(t**(k-2) for t in range(i, r+1))-1-2*(r-i)-(k-2)*(i-1)
            assert h == sum(x[1] == i for x in neg)
    # Orbit differential at I. Each column has a single 1.
    counts = Counter()
    for j in range(k):
        for a, b in product(range(1, r+1), repeat=2):
            x = tuple(b if l == j else a for l in range(k))
            counts[x] += 1
    assert set(counts) == {x for x in words if near(x)}
    assert all(v == (k if len(set(x)) == 1 else 1) for x, v in counts.items())
    assert k*r*r - len(counts) == (k-1)*r
    assert sum(score(w, x) < 0 for x in counts) == k*comb(r, 2)


def check_binary():
    words = list(product((1, 2), repeat=4))
    patterns = set()
    for a, b, c in product((-1, 1), repeat=3):
        v = (a+b+c, a-b-c, b-a-c, c-a-b)
        assert sum(v) == 0
        w = [{1: 0, 2: i} for i in v]
        neg = frozenset(x for x in words if not near(x) and score(w, x) < 0)
        assert len(neg) == 3
        assert all((x in neg) != (tuple(3-i for i in x) in neg)
                   for x in words if not near(x))
        patterns.add(neg)
    assert len(patterns) == 8


def insert(x, j, a):
    return x[:j]+(a,)+x[j:]


def jacobian(k, r, m, positive, tails):
    # Quotient by the free outside and positive coordinates.
    w = weights(k, r, m)
    assert all(score(w, x) > 0 for x in positive)
    core = [(i,)*k for i in range(1, r+1)] + positive
    cols = [{(a,)*k: 1} for a in range(1, r+1)]
    for j in range(k):
        for a, b in product(range(1, r+1), repeat=2):
            if w[j][b] < w[j][a]:
                col = Counter()
                for x in core:
                    if x[j] == a:
                        y = x[:j]+(b,)+x[j+1:]
                        if score(w, y) <= 0:
                            col[y] += 1
                cols.append(dict(col))
    for j, tail in tails:
        for a in range(1, r+1):
            col = Counter(insert(x, j, a) for x in tail)
            cols.append({x: v for x, v in col.items() if score(w, x) <= 0})
    return cols


def rank(cols, p=0):
    # Integer elimination only uses units. A successful replay exhibits
    # a minor of determinant +1 or -1. Modular runs do independent elimination.
    basis = {}
    for c in cols:
        c = {x: (v % p if p else v) for x, v in c.items() if (v % p if p else v)}
        for i, row in basis.items():
            if i not in c:
                continue
            a = c[i]
            for x, b in row.items():
                t = c.get(x, 0) - a*b
                if p:
                    t %= p
                if t:
                    c[x] = t
                else:
                    c.pop(x, None)
        assert not c.keys() & basis.keys()
        if c:
            i = min(c) if p else min(c, key=lambda x: (abs(c[x]), x))
            assert p or abs(c[i]) == 1
            a = pow(c[i], -1, p) if p else c[i]
            basis[i] = {x: (a*b % p if p else a*b) for x, b in c.items()}
            assert basis[i][i] == 1
    return len(basis)


def certify(k, r, m, positive, tails):
    cols = jacobian(k, r, m, positive, tails)
    base = r + k*comb(r, 2)
    target = base + min(defect(k, r), r*len(tails))
    assert len(cols) == base + r*len(tails)
    for p in (0, 2, 3, 127):
        got = rank(cols, p)
        assert got == target, (k, r, m, tails, p, got, target)
    return target-base


def simplex(s, d):
    assert len(s) == d+1
    return [(s[i], s[-1]) for i in range(d)]


def triple(r, ds):
    m = r-3
    x, y, z = ds
    assert r >= sum(ds)+8
    C = list(range(1, x+2))
    K = list(range(x+2, x+y+3))
    J = list(range(x+y+3, x+y+z+4))
    assert J[-1] <= m-2
    pos = [(J[0], m-1, m), (r-2, m-1, r), (r-2, r, m-1)]
    tails = [(0, [(m, c) for c in pair]) for pair in simplex(C, x)]
    tails += [(1, [(r, c) for c in pair]) for pair in simplex(K, y)]
    tails += [(2, [(i, j) for j in pair for i in (r, r-1)])
              for pair in simplex(J, z)]
    return certify(3, r, m, pos, tails)


def lines(k, r, a):
    m = r-1
    low, high = range(1, a+1), range(a+1, m)
    tails, seen = [], set()
    w = weights(k, r, m)
    for j in range(k):
        sets = [low]*k
        if not j:
            sets[1], sets[3] = [m], high
        else:
            sets[0], sets[1+j % (k-1)] = [r], high
        sets.pop(j)
        for t in product(*sets):
            tails.append((j, [t]))
            for i in range(1, r+1):
                u = insert(t, j, i)
                assert u not in seen and not near(u) and score(w, u) < 0
                seen.add(u)
    assert len(tails) == k*(r-2-a)*a**(k-3)
    return certify(k, r, m, [], tails)


def one_extra_mode(r, d):
    tails = [(1, [(r, c) for c in pair]) for pair in simplex(list(range(1, d+2)), d)]
    return certify(3, r, 0, [(r-1, i, r) for i in range(1, r-1)], tails)


def determinant_mod(cols, rows, prime):
    # Recompute the selected subdeterminant with independent modular pivots.
    index = {x: j for j, x in enumerate(rows)}
    basis = {}
    det = 1
    for col in cols:
        c = {index[x]: v % prime for x, v in col.items() if x in index and v % prime}
        while c:
            i = min(c)
            if i not in basis:
                a = c[i]
                det = det * a % prime
                inv = pow(a, -1, prime)
                basis[i] = {j: t*inv % prime for j, t in c.items()}
                break
            a = c[i]
            for j, t in basis[i].items():
                v = (c.get(j, 0) - a*t) % prime
                if v:
                    c[j] = v
                else:
                    c.pop(j, None)
        else:
            return 0
    assert len(basis) == len(index)
    return det  # Up to row permutation sign.


def minor(cols, target):
    # Process columns in order. With earlier pivot rows cleared the scale
    # times the stored primitive vector equals the Schur complement column.
    basis = {}
    chosen = []
    det = Fraction(1)
    for col in cols:
        c = dict(col)
        scale = Fraction(1)
        for i, v in basis.items():
            if i not in c:
                continue
            a, b = c[i], v[i]
            if b != 1:
                c = {j: t*b for j, t in c.items()}
            for j, t in v.items():
                z = c.get(j, 0) - a*t
                if z:
                    c[j] = z
                else:
                    c.pop(j, None)
            if c:
                g = gcd(*c.values())
                if g > 1:
                    c = {j: t//g for j, t in c.items()}
                scale *= Fraction(g, b)
        if c:
            assert not c.keys() & basis.keys()
            i = min(c, key=lambda x: (abs(c[x]), x))
            if c[i] < 0:
                c = {j: -t for j, t in c.items()}
            det *= abs(scale)*c[i]
            assert det.denominator == 1
            basis[i] = c
            chosen.append(col)
            if len(basis) == target:
                for p in (2, 127):
                    t = determinant_mod(chosen, basis, p)
                    assert det.numerator % p in (t, -t % p)
                return det.numerator
    return 0


def example(r, ds, m, seed):
    # Fixed integer recurrence for a reproducible 0/1 support.
    def take():
        nonlocal seed
        seed = (48271*seed) % 2147483647
        return seed % 2
    w = weights(3, r, m)
    words = list(product(range(1, r+1), repeat=3))
    assert all((score(w, u) == 0) == (len(set(u)) == 1) for u in words)
    assert sum(score(w, u) < 0 and not near(u) for u in words) == defect(3, r)
    pos = [u for u in words if not near(u) and score(w, u) > 0 and take()]
    L = list(product(range(1, r+1), repeat=2))
    tails = [(j, [u for u in L if take()]) for j, d in enumerate(ds) for _ in range(d)]
    target = r+3*comb(r, 2)+min(defect(3, r), sum(ds)*r)
    return jacobian(3, r, m, pos, tails), target


def odd_block(cols, target):
    # Select a nonsingular submatrix modulo two, retaining the integer entries.
    basis = {}
    keep = []
    for col in cols:
        c = {x for x, v in col.items() if v % 2}
        while c:
            i = min(c)
            if i not in basis:
                basis[i] = c
                keep.append(col)
                break
            c ^= basis[i]
        if len(keep) == target:
            return [{x: v for x, v in u.items() if x in basis} for u in keep]
    return []


def equal_formats():
    # A negative seed selects the odd submatrix before exact elimination.
    cases = {
        (3, 1): [1],
        (4, 1): [1, 3],
        (5, 1): [6, 7],
        (5, 2): [1, 2],
        (6, 2): [1, 7, 19, -1],
        (6, 3): [1, 2, 3, 5, 8],
        (7, 3): [2, 3, 10],
        (7, 4): [2, 3],
        (8, 4): [1, 2, 7, 15],
        (8, 5): [1, 2, 7],
        (9, 6): [4, 7, -7],
        (9, 7): [1, 2, -1],
        (10, 8): [1, 2, 16],
    }
    assert set(cases) == {(r, d) for r in range(3, 11)
                           for d in (defect(3, r)//(3*r), (defect(3, r)+3*r-1)//(3*r))
                           if d}
    for n in range(1, 21):
        q = isqrt(9*n+7)-3
        assert 1 <= q <= min(n, 10)
        assert defect(3, q) <= 3*q*(n-q)
        assert defect(3, q+1) > 3*(q+1)*(n-q-1)
    for (r, d), seeds in cases.items():
        m = r-1 if r < 9 else 7 if r == 9 else "0001022110"
        common = 0
        for seed in seeds:
            cols, target = example(r, (d,)*3, m, abs(seed))
            if seed < 0:
                cols = odd_block(cols, target)
            value = minor(cols, target)
            assert value and (seed > 0 or value % 2)
            common = gcd(common, value)
            if common == 1:
                break
        print("Equal triple r", r, "n", r+d, "minor size", target, "gcd", common)
        assert common == 1


def main():
    equal_formats()
    check_binary()
    for k, last in [(3, 7), (4, 5), (5, 4), (6, 3), (7, 2)]:
        for r in range(1, last+1):
            for m in {0, r//2}:
                check_core(k, r, m)
    print("Cyclic packing, stabilizer, flags, fibers and 8 binary sign patterns passed")
    assert certify(3, 3, 0, [], [(1, [(3, 1), (3, 2)])]) == 2
    assert certify(4, 2, 0, [], [(1, [(2, 1, 2), (2, 1, 1)])]) == 2
    assert certify(4, 2, 0, [], [(1, [(2, 1, 2), (2, 1, 1)]),
                                   (2, [(2, 1, 1)])]) == 3
    assert certify(4, 2, 0, [], [(1, [(2, 1, 2), (2, 1, 1)]),
                                   (1, [(2, 2, 1)])]) == 3
    print("Small full and deficient cases passed")
    for r in range(4, 13):
        assert one_extra_mode(r, r-2) == r*(r-2)
    for ds in product(range(3), repeat=3):
        assert triple(sum(ds)+8, ds) == (sum(ds)+8)*sum(ds)
    for k, r, a in [(4, 4, 1), (4, 7, 3), (5, 6, 2), (6, 5, 2)]:
        print("Line packing", k, r, a, "independent columns", lines(k, r, a))
    print("Integer unit pivots and ranks modulo 2, 3, 127 passed")


if __name__ == "__main__":
    main()
