"""Read-only local audit. Run with Python 3 and NumPy, without -O."""

import os

if not __debug__:
    raise RuntimeError("Enable Python assertions")
from pathlib import Path

os.chdir(Path(__file__).resolve().parents[2] / "astra-research" / "branches")
import math, json, hashlib, itertools as it, gzip

PINS = {
    "astra-D/verify-D1069-DPS48-independent-vertex-integral-laurent.json": "312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7",
    "astra-D/verify-D1041-DPS48-all-ring-rank336.json": "cc080bcd0cf61be9b7501c0a78fd3799750678373cd397e2260476341f6982b2",
    "astra-D/verify-D1046-DPS48-all-ring-336-Eisenstein.json": "e85df0e417a0a336495cbed277a322e6a419d45372414232e82a5be5b22d75de",
    "astra-D/verify-D1047-DPS48-all-ring-rank336-small-inner-gauges.json": "9d885e9297938ebd085839a833f78a6b38bd0c1ec0976edb9d8e0a213ce6be70",
    "astra-D/verify-D1070-DPS48-all-ring-8x8x12-rank528.json": "b797853ed559a87b00489dcb3e03ccc2019f18575a985e6337217e8b5431bfed",
    "astra-D/verify-D1071-DPS48-all-ring-8x12x12-rank720.json": "43cc600e36ef305dfede5d8daa7f83b1210f3ef8663d180ced8039da79afd7eb",
    "astra-E/integral336-ternary/8x8x8-r336-ZT-local-polish.json.gz": "f96f09834184e9c965c7a62d7eb4d04c014e00090bfe07aa440c3e75e99ae28c",
    "astra-E/integral336-ternary/8x8x8-r336-ZT-rebased.json.gz": "d4c84e378be91941b439c4a2f03fb1c2e396326188dd8b309da57afb268c9e1a",
}


def read(p):
    b = p.read_bytes()
    assert hashlib.sha256(b).hexdigest() == PINS[str(p)]
    print(p, hashlib.sha256(b).hexdigest())
    return json.loads(gzip.decompress(b) if p.suffix == ".gz" else b)


P = Path(next(k for k in PINS if "verify-D1069-" in k))
data = read(P)
assert (
    hashlib.sha256(
        next(Path("astra-D").glob("scout-D1065-*.json")).read_bytes()
    ).hexdigest()
    == data["source_sha"]
)
X = data["slot_factors"]
assert (
    hashlib.sha256(P.read_bytes()).hexdigest()
    == "312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7"
)
assert len(X) == 48 and all(len(s) == 3 for s in X)
for s in X:
    for a, L in enumerate(s):
        assert len(L) == 16 and any(c for e, c in L)
        for e, c in L:
            assert len(e) == 6 and all(
                type(v) == int and v >= 0 and (v == 0 or i // 2 == a)
                for i, v in enumerate(e)
            )
            assert e[3] == 0
            for k, v in c:
                assert (
                    len(k) == 3
                    and type(v) == int
                    and v != 0
                    and all(type(i) == int and i >= 0 for i in k)
                    and k[(a + 2) % 3] == 0
                )
D = [max(e[j] for s in X for L in s for e, c in L) for j in range(6)]
print("common denominator", D)


def powers(d):
    return tuple(d[i] + d[i + 1] for i in (0, 2, 4))


def deg(L):
    return tuple(max(k[j] - powers(e)[j] for e, c in L for k, v in c) for j in range(3))


bound = [
    powers(D)[j] + max([0] + [sum(deg(L)[j] for L in s) for s in X]) for j in range(3)
]
print("degree bounds", bound)
# Exact evaluation at a full Cartesian grid via rational denominator clearing per factor
coords = list(it.product(range(16), repeat=3))
targets = {
    (4 * i + j, 4 * j + k, 4 * k + i) for i, j, k in it.product(range(4), repeat=3)
}


def test(t, mutate=False):
    z = [v for x in t for v in (x, x - 1)]
    den = math.prod(x**d for x, d in zip(z, D))
    A = [0] * 4096
    for h, s in enumerate(X):
        Ls = []
        for a, L in enumerate(s):
            W = []
            for idx, (e, c) in enumerate(L):
                n = sum(v * math.prod(x**p for x, p in zip(t, k)) for k, v in c)
                if n:
                    g = math.prod(z[i] ** (D[i] - e[i]) for i in (2 * a, 2 * a + 1))
                    W.append((idx, n * g))
            Ls.append(W)
        for (i, u), (j, v), (k, w) in it.product(*Ls):
            A[256 * i + 16 * j + k] += u * v * w * (-1 if mutate and h == 0 else 1)
    return sum(a != (den if c in targets else 0) for c, a in zip(coords, A))


grid = list(it.product(*(range(2, d + 3) for d in bound)))
for t in grid:
    assert not test(t), t
assert test((2, 3, 5), True) > 0
print(
    "PASS",
    len(grid),
    "points,",
    4096 * len(grid),
    "integer checks; sign mutant mismatches",
    test((2, 3, 5), True),
)
# Exhaustive linear-map check independent of packing and original verifier via arbitrary precision matrix multiplication.
import numpy as np


def check(p, shape, r):
    x = read(p)
    a, b, c = shape
    arr = x["term_factors"]
    if len(arr) == 3:
        arr = list(zip(*arr, strict=True))
    assert len(arr) == r
    for t in arr:
        assert (
            len(t) == 3
            and [len(y) for y in t] == [a * b, b * c, a * c]
            and all(any(y) and all(type(i) == int for i in y) for y in t)
        )
    U, V, W = [np.array(Y, dtype=object) for Y in zip(*arr)]
    if "ZT-" in p.name:
        assert set(U.flat) | set(V.flat) | set(W.flat) == {-1, 0, 1}
    for u in range(a * b):
        i, j = divmod(u, b)
        active = np.flatnonzero(U[:, u])
        actual = V[active].T @ (U[active, u, None] * W[active])
        want = np.zeros((b * c, a * c), dtype=object)
        want[j * c : (j + 1) * c, i * c : (i + 1) * c] = np.eye(c, dtype=object)
        assert np.array_equal(actual, want), u
    print(
        "PASS",
        shape,
        r,
        (a * b * c) ** 2,
        "max",
        max(abs(v) for Y in (U, V, W) for v in Y.flat),
    )
    return U, V, W


for sid in (1041, 1046, 1047, 1070, 1071):
    (p,) = [Path(k) for k in PINS if f"verify-D{sid}-" in k]
    a, b, c, r = {1070: (8, 8, 12, 528), 1071: (8, 12, 12, 720)}.get(
        sid, (8, 8, 8, 336)
    )
    Z = check(p, (a, b, c), r)
    if sid == 1047:
        ref = Z
for p in (Path(k) for k in PINS if "336-ZT-" in k):
    Z = check(p, (8, 8, 8), 336)
    if "rebased" in p.name:
        x = json.loads(gzip.decompress(p.read_bytes()))
        G, H = (np.array(x[k], dtype=object) for k in ("matrices", "inverses"))
        for j in range(3):
            assert np.array_equal(G[j] @ H[j], np.eye(8, dtype=object))

            def resh(m):
                m = m.reshape(336, 8, 8)
                return m.transpose(0, 2, 1) if j == 2 else m

            assert np.array_equal(G[j] @ resh(ref[j]) @ H[(j + 1) % 3], resh(Z[j]))
        print("All basis changes proved")


# Apply the maps directly to noncommuting blocks without using compiled schemes.
def block_test(dimensions):
    def companion(n):
        if n == 1:
            return np.array([[1]], dtype=object)
        if n == 2:
            return np.array([[0, 1], [1, 1]], dtype=object)
        if n == 3:
            return np.array([[0, 0, 1], [1, 0, 1], [0, 1, 0]], dtype=object)
        z = np.zeros((n, n), dtype=object)
        z[:2, :2] = companion(2)
        z[2:, 2:] = companion(n - 2)
        return z

    from functools import lru_cache
    from fractions import Fraction
    import random

    def inverse(A):
        n = len(A)
        rows = [
            [Fraction(x) for x in r] for r in np.hstack((A, np.eye(n, dtype=object)))
        ]
        for j in range(n):
            h = next(h for h in range(j, n) if rows[h][j])
            rows[j], rows[h] = rows[h], rows[j]
            d = rows[j][j]
            rows[j] = [x / d for x in rows[j]]
            for i in range(n):
                if i != j:
                    rows[i] = [x - rows[i][j] * y for x, y in zip(rows[i], rows[j])]
        assert all(v.denominator == 1 for r in rows for v in r)
        inv = np.array([[int(v) for v in r[n:]] for r in rows], dtype=object)
        assert np.array_equal(A @ inv, np.eye(n, dtype=object))
        return inv

    T = [companion(n) for n in dimensions]

    @lru_cache(None)
    def action(i, k, p, q):
        z = np.linalg.matrix_power(T[i], k)
        if p:
            z = z @ np.linalg.matrix_power(inverse(T[i]), p)
        if q:
            z = z @ np.linalg.matrix_power(
                inverse(T[i] - np.eye(len(T[i]), dtype=object)), q
            )
        return np.kron(z, np.eye(2, dtype=object))

    def apply(block, coeff, left, right):
        e, poly = coeff
        result = np.zeros_like(block)
        for k, v in poly:

            def at(i):
                return action(i, k[i], *e[2 * i : 2 * i + 2])

            result += v * (at(left) @ block @ at(right))
        return result

    rng = random.Random(222026)
    a, b, c = [n * 2 for n in dimensions]

    def dense(m, n):
        return np.array(
            [[rng.randrange(-5, 6) for _ in range(4 * n)] for _ in range(4 * m)],
            dtype=object,
        )

    A, B = dense(a, b), dense(b, c)
    assert np.any(A[:2, :2] @ B[:2, :2] != B[:2, :2] @ A[:2, :2])

    def encode(M, L, u, v):
        m, n = [2 * dimensions[j] for j in (u, v)]
        R = np.zeros((m, n), dtype=object)
        for h, entry in enumerate(L):
            i, j = divmod(h, 4)
            R += apply(M[m * i : m * (i + 1), n * j : n * (j + 1)], entry, u, v)
        return R

    out = np.zeros((4 * a, 4 * c), dtype=object)
    for left, right, output in X:
        prod = encode(A, left, 0, 1) @ encode(B, right, 1, 2)
        for h, entry in enumerate(output):
            j, i = divmod(h, 4)
            out[i * a : (i + 1) * a, j * c : (j + 1) * c] += apply(prod, entry, 0, 2)
    assert np.array_equal(A @ B, out)
    print("PASS direct M2(Z) block evaluation", dimensions)


for dims in [(2, 2, 2), (2, 3, 3), (5, 4, 3), (2, 1, 3)]:
    block_test(dims)
