"""Exact finite checks for the rank and repair arguments in ERASURE.md."""

from itertools import product
from math import prod

import numpy as np

from erasure import N, R, orientations, reduce_equations


def determinants(batch):
    """Integer Bareiss on full-rank Gram prefixes, or minors with row pivoting."""
    a = batch.copy()
    m = a.shape[1]
    assert a.shape[2] == m <= 6 and a.dtype == np.int64
    assert np.abs(a).max(initial=0) <= 7
    # Conservative Hadamard bound for any order <=6 minor of these arrays:
    # (7 sqrt(6))^6. Two products in each numerator fit signed int64.
    assert 2 * (7**2 * 6)**6 < 2**63
    signs = np.ones(len(a), dtype=np.int64)
    divisor = np.ones(len(a), dtype=np.int64)
    for j in range(m - 1):
        for k in range(j + 1, m):
            mask = (a[:, j, j] == 0) & (a[:, k, j] != 0)
            if mask.any():
                a[mask, j], a[mask, k] = a[mask, k], a[mask, j]
                signs[mask] *= -1
        pivot = a[:, j, j].copy()
        singular = pivot == 0
        signs[singular] = 0
        pivot[singular] = 1
        a[singular] = 0
        sub = a[:, j + 1 :, j + 1 :]
        numerator = (
            sub * pivot[:, None, None]
            - a[:, j + 1 :, j, None] * a[:, None, j, j + 1 :]
        )
        assert not (numerator % divisor[:, None, None]).any()
        sub[:] = numerator // divisor[:, None, None]
        divisor = pivot
    return signs * a[:, -1, -1]


def large_gram_cases():
    """Enumerate the only row support profiles that could exceed the bound."""
    profiles = [
        [(i,) for i in range(6)],
        [()] + [(i,) for i in range(5)],
        *[[()] + [(i,) for i in range(4)] + [pair] for pair in ((0, 1), (0, 4), (4, 5))],
    ]
    survivors = []
    for holes in profiles:
        first = [int(j not in holes[0]) for j in range(7)]
        batch = np.array([[first]], dtype=np.int64)
        for index in range(1, 6):
            cols = [j for j in range(7) if j not in holes[index]]
            rows = np.zeros((2 ** (len(cols) - 1), 7), dtype=np.int64)
            rows[:, cols] = [(1,) + s for s in product((-1, 1), repeat=len(cols) - 1)]
            tail = prod(7 - len(line) for line in holes[index + 1 :])
            keep = []
            for candidate in rows:
                extra = np.broadcast_to(candidate, (len(batch), 1, 7))
                trial = np.concatenate((batch, extra), axis=1)
                det = determinants(trial @ trial.transpose(0, 2, 1))
                assert (det >= 0).all()
                keep.append(trial[7 * tail * det > 512**2])
            batch = np.concatenate(keep)
        survivors.append(len(batch))
        if not len(batch):
            continue
        minors = np.stack([
            (-1)**j * determinants(np.delete(batch, j, axis=2)) for j in range(7)
        ], axis=1)
        assert not (batch @ minors[:, :, None]).any()
        assert np.array_equal(
            (minors * minors).sum(1), determinants(batch @ batch.transpose(0, 2, 1))
        )
        primitive = minors // np.gcd.reduce(np.abs(minors), axis=1)[:, None]
        assert np.abs(primitive).sum(1).max() == 90
    assert survivors == [0, 492, 0, 0, 24]
    print("large Gram survivors:", survivors, "largest primitive l1 there: 90")


def hide_odd_mixed(a, x, rng):
    """Find an odd mask for all mixed terms containing x, for every tree order."""
    forms = a[(a[:, x] != 0) & (np.abs(a).sum(1) > 1)]
    for _ in range(100):
        z = 2 * rng.integers(0, 6, size=(N * N, 128)) - 5
        z[x] = 0
        nonzero = (forms @ z != 0).all(0)
        if nonzero.any():
            mask = z[:, nonzero.argmax()]
            assert np.count_nonzero(mask % 2) == 48 and mask[x] == 0
            assert np.abs(mask).max() <= 5 and (forms @ mask != 0).all()
            return mask
    raise AssertionError(("no mask", x))


def singleton_rank(a, b, rng):
    flat = a.reshape(R, -1)
    single = np.abs(flat).sum(1) == 1
    assert single.sum() <= 29 and (flat != 0).sum(0).max() <= 51
    rank = 0
    for x in range(N * N):
        hide_odd_mixed(flat, x, rng)
        local = b[single & (flat[:, x] != 0), x % N, :]
        rank += len(reduce_equations(local))
    assert rank == single.sum()
    return rank


def check_repairs():
    rng = np.random.default_rng(315)
    needed = []
    for role, (u, v) in enumerate(orientations()):
        left = singleton_rank(u, v, rng)
        right = singleton_rank(v.transpose(0, 2, 1), u.transpose(0, 2, 1), rng)
        needed.append(N**3 - min(left, right))
        print(f"role {role}: singleton ranks {left}, {right}; append at least {needed[-1]}")
    assert needed == [316, 316, 315, 315, 316, 316]
    flat_alphabet = list(range(1, 257)) + list(range(258, 385, 2))
    assert len(flat_alphabet) * 2 == 640
    assert all(x <= 256 or x % 2 == 0 for x in flat_alphabet)
    assert 2 * 48 * max(flat_alphabet) + 1 < 65504
    assert 5 * 48 <= 256
    print("odd masks checked:", 6 * 2 * N * N)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    large_gram_cases()
    check_repairs()
