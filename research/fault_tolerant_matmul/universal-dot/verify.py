#!/usr/bin/env python3
"""Exact signed-cube construction and independent binary rank replay."""
from itertools import combinations, product
from random import Random


def subsets(g):
    s = g
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & g


def setup(h, f):
    t = (2 * f).bit_length() - 1
    assert (h - t - 1) % 2 == 0
    d = (h - t - 1) // 2
    pts = range(1 << h)
    info = tuple(g for g in pts if g.bit_count() <= d)
    mom = tuple(g for g in pts if g.bit_count() <= t)
    erased = tuple(g for g in reversed(pts) if g not in info)[:(1 << (t+1))-2*f-1]
    return pts, info, mom, erased


def sign(g):
    return -1 if g.bit_count() & 1 else 1


def enc_coeff(g, s, d):
    if s & g != s:
        return 0
    return sum(sign(q) for q in subsets(g ^ s) if (s | q).bit_count() <= d)


def tensor_check(h, f):
    pts, info, mom, erased = setup(h, f)
    d = max(g.bit_count() for g in info)
    T = [[enc_coeff(g, s, d) for s in info] for g in pts]
    for i, g in enumerate(info):
        assert T[g] == [int(i == j) for j in range(len(info))]
    n = len(info)
    for Q in mom:
        terms = [(sign(g), T[g]) for g in pts if g & Q == Q]
        for i in range(n):
            for j in range(i + 1):
                assert sum(w * v[i] * v[j] for w, v in terms) == 0
    return len(mom) * n * (n + 1) // 2


class Ring:
    zero = (0, 0, 0, 0)

    def __init__(self, mod):
        self.mod = mod

    def reduce(self, a):
        return tuple(v % self.mod for v in a) if self.mod else tuple(a)

    def add(self, a, b):
        return self.reduce(x + y for x, y in zip(a, b))

    def integral(self, n, a):
        return self.reduce(n * x for x in a)

    def mul(self, a, b):
        return self.reduce(sum(a[2*i+k] * b[2*k+j] for k in range(2))
                           for i in range(2) for j in range(2))

    def total(self, vals):
        x = self.zero
        for y in vals:
            x = self.add(x, y)
        return x


def coeffs(raw, R):
    return {t: R.total(R.integral(sign(t ^ s), raw[s]) for s in subsets(t))
            for t in raw}


def vals(coeff, pts, R):
    return {g: R.total(v for s, v in coeff.items() if s & g == s) for g in pts}


def moments(errors, mom, R):
    return {Q: R.total(e for g, e in errors.items() if g & Q == Q) for Q in mom}


def isolate(S, syn, R):
    """Integer elimination given a support of size below the distance."""
    if not S:
        return {}
    if len(S) == 1:
        return {S[0]: syn[0]}
    active = 0
    for g in S:
        active |= g ^ S[0]
    bit = active & -active
    z = tuple(g for g in S if not g & bit)
    o = tuple(g for g in S if g & bit)
    b = len(o) <= len(z)
    tiny, big = (o, z) if b else (z, o)
    local = {Q: syn[Q | bit] if b else
             R.add(syn[Q], R.integral(-1, syn[Q | bit]))
             for Q in syn if not Q & bit and Q | bit in syn}
    solved = isolate(tiny, local, R)
    effect = moments(solved, syn, R)
    remainder = {Q: R.add(v, R.integral(-1, effect[Q]))
                 for Q, v in syn.items()}
    solved.update(isolate(big, remainder, R))
    return solved


def decode(received, pts, mom, erased, f, R):
    y = {g: R.integral(sign(g), a) for g, a in received.items()}
    syn = moments(y, mom, R)
    # Pad the erased responses by zero. During support enumeration require
    # every syndrome, not only the equations used by isolation.
    for j in range(f + 1):
        for unknown in combinations(received, j):
            sol = isolate(erased + unknown, syn, R)
            if moments(sol, mom, R) == syn:
                return {g: R.add(received.get(g, R.zero),
                                 R.integral(-sign(g), sol.get(g, R.zero)))
                        for g in pts}
    raise AssertionError('no explanation found')


def physical(h, f, mod, exhaustive=False):
    R = Ring(mod)
    pts, info, mom, erased = setup(h, f)
    rng = Random(21*h+mod+f)
    def data():
        return {g: R.reduce(rng.randint(-6, 6) for _ in range(4)) for g in info}
    A, B = data(), data()
    expected = R.total(R.mul(A[g], B[g]) for g in info)
    assert any(R.mul(A[g], B[g]) != R.mul(B[g], A[g]) for g in info)
    pa, pb = vals(coeffs(A, R), pts, R), vals(coeffs(B, R), pts, R)
    clean = {g: R.mul(pa[g], pb[g]) for g in pts}
    assert moments({g: R.integral(sign(g), x) for g, x in clean.items()},
                   mom, R) == {Q: R.zero for Q in mom}
    raw = {g: clean[g] for g in pts if g not in erased}
    patterns = [()]
    if exhaustive:
        patterns.extend((g,) for g in raw)
    else:
        allg = list(raw)
        patterns.extend(tuple(rng.sample(allg, f)) for _ in range(4))
        patterns.append(tuple(allg[-f:]))
    for changed in patterns:
        bad = raw.copy()
        for j, g in enumerate(changed):
            E = ((1, 0, 0, -1), (-1, 0, 0, 1), (0, 1, 0, 0))[j % 3]
            bad[g] = R.add(bad[g], R.reduce(E))
        fixed = decode(bad, pts, mom, erased, f, R)
        assert fixed == clean
        assert R.total(fixed[g] for g in info) == expected
    return (len(info), len(raw), len(patterns))


def rank(rows):
    echelon = {}
    for x in rows:
        while x:
            p = x.bit_length() - 1
            if p not in echelon:
                echelon[p] = x
                break
            x ^= echelon[p]
    return len(echelon)


def lower_check(A, B, n, x, K):
    N = len(A)
    row0 = [int(i == j) ^ ((B[i] & A[j]).bit_count() % 2)
            for i in range(N) for j in range(N)]
    def combine(z):
        target = 0
        for i in range(N):
            if (z >> i) & 1:
                for p in range(n):
                    if (A[i] >> p) & 1:
                        target ^= B[i] << (n*p)
        return target
    assert all(combine(k) == 0 for k in K)
    assert combine(x) == sum(1 << (i*(n+1)) for i in range(n))
    all_matrices = {}
    F = {}
    group = {}
    for i in range(N):
        col = tuple((k >> i) & 1 for k in K)
        assert any(col)
        group.setdefault(col, []).append((x >> i) & 1)
    assert all(len(set(group[col])) == 1 for col in group)
    s = N - 2*n
    for k in K:
        z = x ^ k
        M = sum(1 << (i*N+j) for i in range(N) if z >> i & 1
                for j in range(N) if z >> j & 1 and row0[i*N+j])
        all_matrices[k] = M
        mask = (1 << N) - 1
        assert rank([(M >> (i*N)) & mask for i in range(N)]) == z.bit_count()-n
        F[k] = N - 2*z.bit_count()
        assert -6*s <= F[k] <= s
    assert sum(F.values()) == 0
    var = sum(x*x for x in F.values())
    assert var == len(K)*sum(len(c)**2 for c in group.values())
    assert len(K)*N <= var <= len(K)*6*s*s
    assert ((1 << N)-1) not in K    # The balanced argument cannot be used.
    checks = 0
    for k, a, b, c in product(K, repeat=4):
        cube = 0
        for shifts in product((0, 1), repeat=3):
            u = k ^ (a if shifts[0] else 0) ^ (b if shifts[1] else 0) ^ (c if shifts[2] else 0)
            cube ^= all_matrices[u]
        assert cube == 0
        checks += 1
    return checks


def lower_examples():
    total = 0
    for n in (1, 2):
        A = [1 << i for i in range(n) for _ in range(3)]
        mix = [0, 3, 2] if n == 2 else [0, 1]
        A = [mix[v] for v in A]
        B = A.copy() if n == 1 else [1, 1, 1, 3, 3, 3]
        # Oblique left/right bases with dot target equal to the identity.
        K = [sum(v << (3*i) for i, v in enumerate(pattern))
             for pattern in product((0, 3, 5, 6), repeat=n)]
        total += lower_check(A, B, n, sum(1 << (3*i) for i in range(n)), K)
    # Punctured 4-cube at a non-systematic point. Here the remaining
    # measurements are not copies of a basis and the parity is not balanced.
    pts, info, mom, erased = setup(4, 1)
    live = [g for g in pts if g not in erased]
    d = 1
    A = [sum((enc_coeff(g, s, d) % 2) << j for j, s in enumerate(info))
         for g in live]
    B = A.copy()
    K = [sum((((g & coeff).bit_count() ^ (erased[0] & coeff).bit_count()) & 1) << j
             for j, g in enumerate(live)) for coeff in pts]
    total += lower_check(A, B, len(info), sum(1 << live.index(g) for g in info), K)
    return total


if __name__ == '__main__':
    coefficient_checks = tensor_check(6, 1) + tensor_check(8, 1) + tensor_check(7, 2)
    print(f'{coefficient_checks} exact signed moment coefficient equations')
    for args in ((6, 1, 0, True), (6, 1, 6, True), (6, 1, 2, True),
                 (5, 2, 6, False), (7, 2, 2, False), (7, 2, 6, False)):
        print(f'{args}: {physical(*args)} (dot length, product count, replay count)')
    print(f'{lower_examples()} affine cube rank-identity replays on unbalanced lists')
