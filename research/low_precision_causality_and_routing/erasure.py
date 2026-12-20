"""Certificates of whole-row erasure in the archived rank-248 formula."""

from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

import numpy as np

from prefix_witness import N, R, read_scheme


def determinant(matrix):
    """Bareiss elimination over Python integers."""
    x = matrix.tolist()
    sign = old = 1
    for j in range(len(x) - 1):
        pivot = next((i for i in range(j, len(x)) if x[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            x[pivot], x[j] = x[j], x[pivot]
            sign *= -1
        for i in range(j + 1, len(x)):
            for h in range(j + 1, len(x)):
                num = x[j][j] * x[i][h] - x[i][j] * x[j][h]
                assert num % old == 0
                x[i][h] = num // old
        old = x[j][j]
    return sign * x[-1][-1]


def reduce_equations(matrix):
    """Return a homogeneous system with solved pivot columns."""
    rows = [list(map(Fraction, line)) for line in matrix.tolist()]
    pivots = []
    for j in range(matrix.shape[1]):
        h = len(pivots)
        pivot = next((i for i in range(h, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[h], rows[pivot] = rows[pivot], rows[h]
        rows[h] = [x / rows[h][j] for x in rows[h]]
        for i in range(len(rows)):
            if i != h and rows[i][j]:
                rows[i] = [x - rows[i][j] * y for x, y in zip(rows[i], rows[h])]
        pivots.append(j)
    return [
        (j, [(k, -x) for k, x in enumerate(row) if k != j and x])
        for j, row in zip(pivots, rows)
    ]


def right_matrix(v, rng, rank):
    """Prefer signed permutations. Otherwise adjust pivot entries exactly."""
    signs = np.array([(1,) + s for s in product((1, -1), repeat=N - 1)])
    for perm in permutations(range(N)):
        restricted = v[:, np.arange(N), perm]
        if (restricted.sum(1) % 2).any():
            continue
        valid = signs[((restricted @ signs.T) == 0).all(0)]
        if len(valid):
            result = np.zeros((N, N), dtype=np.int64)
            result[np.arange(N), perm] = valid[0]
            return result
    equations = reduce_equations(v.reshape(len(v), -1))
    for attempt in range(20000):
        entries = [0] * (N * N)
        for i, j in enumerate(rng.sample(range(N), N)):
            entries[i * N + j] = rng.choice((-1, 1))
        for index in rng.sample(range(N * N), attempt % 10):
            entries[index] = rng.choice((-1, 1))
        for j, linear in equations:
            entries[j] = sum(entries[k] * y for k, y in linear)
        if any(abs(x) > 1 or x.denominator != 1 for x in entries):
            continue
        result = np.array(entries, dtype=np.int64).reshape(N, N)
        if rank == N and abs(determinant(result)) == 1:
            return result
        if rank < N and determinant(result) == 0 and independent_rows(result, rank):
            return result
    raise AssertionError("no witness with the requested minor found")


def independent_rows(b, rank):
    for rows in combinations(range(N), rank):
        for cols in combinations(range(N), rank):
            if abs(determinant(b[np.ix_(rows, cols)])) == 1:
                return rows
    return ()


def suffix(u, first, mixed, rng):
    """Avoid zero mixed integer sums while keeping every partial sum in range."""
    generator = np.random.default_rng(rng.randrange(1 << 32))
    forms = u.reshape(R, -1)
    for _ in range(200):
        z = generator.integers(1, 5, size=(N * N, 256))
        z *= 2 * generator.integers(2, size=z.shape) - 1
        z[first * N : first * N + N] = 0
        ok = (forms[mixed] @ z != 0).all(0)
        safe = np.abs(forms) @ np.abs(z[:, ok])
        choices = z[:, ok][:, (safe <= 127).all(0)]
        if choices.shape[1]:
            return choices[:, 0].reshape(N, N)
    raise AssertionError("no mixed-channel mask found")


def orientations():
    u, v, w = read_scheme()
    for _ in range(3):
        yield u, v
        yield v.transpose(0, 2, 1), u.transpose(0, 2, 1)
        u, v, w = v, w, u


def sign_pattern(forms):
    # Entries of magnitude two designate a high binade group.
    for alphabet in ((1, -1), (1, -1, 2, -2)):
        for values in product(alphabet, repeat=N):
            row = np.array(values)
            x = forms * row
            if (x.max(1) != -x.min(1)).all():
                return row
    raise AssertionError("no two-group sign code")


def certificate(role, first, u, v):
    rng = Random(24800 + 7 * role + first)
    rows = (u != 0).any(2)
    local = rows[:, first] & (rows.sum(1) == 1)
    mixed = rows[:, first] & ~local
    rank = 6 if role in (4, 5) and first == 3 else N
    b = right_matrix(v[local], rng, rank)
    z = suffix(u, first, mixed, rng)
    code = sign_pattern(u[local, first])
    assert abs(b).max() == 1
    active = independent_rows(b, rank)
    assert len(active) == rank
    assert not (v[local] * b).sum((1, 2)).any()
    assert not z[first].any() and ((u[mixed] * z).sum((1, 2)) != 0).all()
    assert np.abs(u * z).sum((1, 2)).max() <= 127
    assert np.abs(v * b).sum((1, 2)).max() <= 37
    signs = u[local, first] * code
    for line in signs:
        top = line[np.abs(line) == np.abs(line).max()]
        assert top.min() == top.max() != 0
    return z, b, code, active, int(local.sum()), int(mixed.sum())


def intervals(p, code, permutation):
    if permutation and (abs(code) == 1).all():
        return np.full(N, -70 if p == 8 else -14), 64 if p == 8 else 8
    if p == 8:
        return np.where(abs(code) == 1, -17, -10), 4
    return np.where(abs(code) == 1, -14, -8), 2


def check_bounds():
    for p in (8, 11):
        u = Fraction(1, 1 << p)
        # Largest possible small subtree, even with six rounded joins.
        assert 7 * Fraction(1, 64) * (1 + u) ** 6 < 512 * u / 2
        assert (1 - u) ** 6 > Fraction(6, 8) * (1 + u) ** 6
    assert 127 * 512 < 65504
    assert 7 * (1 << (11 + 7)) < 1 << 24
    assert 7 * (1 << (8 + 10)) < 1 << 24


def main():
    check_bounds()
    total = permutations_found = long_codes = 0
    for role, (u, v) in enumerate(orientations()):
        bits = []
        for first in range(N):
            z, b, code, active, local, mixed = certificate(role, first, u, v)
            signed_perm = abs(b).sum() == N
            widths = []
            for p in (8, 11):
                starts, length = intervals(p, code, signed_perm)
                assert length.bit_count() == 1
                assert (starts + length <= -6).all()
                if (abs(code) == 2).any():
                    assert starts.max() - starts.min() - length >= 3
                widths.append(len(active) * (p - 1 + length.bit_length() - 1))
            assert widths[0] >= 54 and widths[1] >= 66
            total += 1
            permutations_found += signed_perm
            long_codes += widths == [91, 91]
            bits.append(tuple(widths))
            if role == first == 0:
                assert widths == [91, 91]
                print("natural: local, mixed", local, mixed)
                print("Z =", z.tolist(), "\nB =", b.tolist(), "\ncode =", code.tolist())
        print("role", role, "BF16/FP16 payloads", bits)
    print("certificates", total, "signed permutations", permutations_found, "91-bit cases", long_codes)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    main()
