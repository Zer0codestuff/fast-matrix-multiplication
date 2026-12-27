"""Exact collision certificates for TR-05. Usage: python3 -B verify.py [--bound 512]."""

import argparse
import sys
from itertools import product
from math import prod
from random import Random

if sys.flags.optimize != 0:
    raise SystemExit("Verification requires assertions. Remove -O or -OO.")

P = 127
BITS = 32


def tangent(point):
    """Chart of product of (1,x) and its coordinate derivatives, last index fastest."""
    value = [1]
    deriv = []
    for factor in point:
        deriv = [[x * y % P for x in col for y in factor] for col in deriv]
        for j in range(1, len(factor)):
            col = [0] * (len(value) * len(factor))
            col[j::len(factor)] = value
            deriv.append(col)
        value = [x * y % P for x in value for y in factor]
    return [value] + deriv


def jets(ns):
    """F(0), DF(0), D^2F(0)[v,-], and [t^3] F(tv), with every v_i=e_1."""
    n = prod(ns)
    strides = [prod(ns[j + 1:]) for j in range(len(ns))]
    indices = [(j, k * step) for j, step in enumerate(strides) for k in range(1, ns[j])]
    first = []
    for offset in [0] + [i for _, i in indices]:
        col = [0] * n
        col[offset] = 1
        first.append(col)
    second = []
    for mode, i in indices:
        col = [0] * n
        for other, step in enumerate(strides):
            if other != mode:
                col[i + step] = 1
        second.append(col)
    cubic = [int(sum(index) == 3 and max(index) == 1) for index in product(*(range(k) for k in ns))]
    return first, second, cubic


def pack(col):
    return int.from_bytes(b"".join(x.to_bytes(4, "little") for x in col), "little")


def ranks(columns, stops):
    """Column elimination over F_127 with independent 32-bit lanes.

    Store each pivot column from its pivot onward. During the reduction of one
    column add at most N multiples of size at most 126, then reduce all lanes
    using 2^7 = 1 mod 127. The encoding of zero may be either 0 or 127.
    """
    n = len(columns[0])
    bound = P + n * (P - 1) * P
    assert bound < 1 << BITS
    mask = ((1 << (BITS * n)) - 1) // ((1 << BITS) - 1) * P
    rounds = 0
    while bound > P:
        # max of floor(x/128) + x%128 over [0,bound]
        bound = max((bound >> 7) + (bound & P), (bound >> 7) - 1 + P)
        rounds += 1
    basis = {}
    report = []
    for number, col in enumerate(columns, 1):
        assert len(col) == n and min(col) >= 0 and max(col) <= P
        value = pack(col)
        for i in range(n):
            digit = (value & 0xffffffff) % P
            if digit:
                if i not in basis:
                    for _ in range(rounds):
                        value = (value & mask) + ((value & ~mask) >> 7)
                    basis[i] = (value, pow(digit, -1, P))
                    break
                pivot, inv = basis[i]
                value += (-digit * inv % P) * pivot
            value >>= BITS
        if number in stops:
            report.append(len(basis))
    return tuple(report)


def certificate(ns, r, seed, cross_check=False):
    rng = Random(seed)
    first, second, cubic = jets(ns)
    extras = []
    for _ in range(r - 2):
        point = [[1] + [rng.randrange(P) for _ in range(k - 1)] for k in ns]
        extras.extend(tangent(point))
    m = len(first) - 1
    D = r * (m + 1)
    cols = first + extras + second + [cubic]
    stops = (D - m - 1, D - 1, D)
    result = ranks(cols, stops)
    if cross_check:
        assert result == tuple(direct_rank(cols[:i]) for i in stops)
    return result


def formats(bound, prefix=()):
    if len(prefix) >= 3:
        yield prefix
    for k in range(prefix[-1] if prefix else 2, bound + 1):
        yield from formats(bound // k, prefix + (k,))


def check(ns, r):
    m = sum(k - 1 for k in ns)
    D = r * (m + 1)
    for seed in range(10):
        got = certificate(ns, r, seed)
        if got == (D - m - 1, D - 1, D):
            return seed
    raise AssertionError((ns, r, D, got))


def scan(bound):
    count = total = 0
    for ns in formats(bound):
        r = prod(ns) // (1 + sum(k - 1 for k in ns))
        if excluded(ns, r):
            r -= 1
        if r > ns[-1]:
            check(ns, r)
            count += 1
            total += r - ns[-1]
    print(f"N <= {bound}: {count} maximal witnesses covering {total} pairs with r > max(n_j)")


def excluded(ns, r):
    # Known defective families. No exclusion on grounds of failed computation.
    return ((ns == (3, 4, 4) and r == 5) or
            (len(ns) == 4 and ns[:2] == (2, 2) and ns[2] == ns[3] and r == 2 * ns[2] - 1))


def frontier(r, prefix=()):
    if len(prefix) >= 3 and prod(prefix) >= r * (1 + sum(i - 1 for i in prefix)):
        if not excluded(prefix, r):
            yield prefix
            return
    for i in range(prefix[-1] if prefix else 2, r):
        yield from frontier(r, prefix + (i,))


def contains(ns, small):
    # Pad the smaller format on the left with singleton modes.
    return len(small) <= len(ns) and all(x >= y for x, y in zip(reversed(ns), reversed(small)))


def scan_ranks(limit):
    count = 0
    for r in range(2, limit + 1):
        bases = []
        for ns in sorted(frontier(r), key=prod):
            if not any(contains(ns, b) for b in bases):
                check(ns, r)
                bases.append(ns)
        count += len(bases)
        print(f"r={r}: {len(bases)} minimal witnesses, largest N={max(map(prod, bases), default=0)}", flush=True)
    print(f"r <= {limit}: {count} minimal witnesses")


def direct_rank(cols):
    # Independent scalar elimination for the named examples.
    basis = {}
    for col in cols:
        col = col.copy()
        for i in range(len(col)):
            if not col[i]:
                continue
            if i not in basis:
                a = pow(col[i], -1, P)
                basis[i] = [x * a % P for x in col]
                break
            col = [(x - col[i] * y) % P for x, y in zip(col, basis[i])]
    return len(basis)


def scaling(ns, r):
    # For F(+-tv) and each chart partial, form exact polynomial coefficients
    # row by row. Compare divided differences at t=0 to the certified columns.
    first, second, cubic = jets(ns)
    modes = [(j, k) for j, n in enumerate(ns) for k in range(1, n)]
    m = len(modes)
    for row, index in enumerate(product(*(range(k) for k in ns))):
        degree = sum(k != 0 for k in index)
        f = int(max(index) <= 1)
        assert first[0][row] == f * int(degree == 0)
        along = 0
        for i, (j, k) in enumerate(modes):
            d = int(index[j] == k and all(a <= 1 for l, a in enumerate(index) if l != j))
            assert first[i + 1][row] == d * int(degree == 1)
            assert second[i][row] == d * int(degree == 2)
            along += d * int(k == 1)
        assert along == degree * f
        odd_residual = (f - along) * (degree % 2)
        assert degree >= 3 or odd_residual == 0
        assert odd_residual * int(degree == 3) == -2 * cubic[row]
    D = r * (m + 1)
    orders = [0] * (D - m - 1) + [1] * m + [3]
    assert len(orders) == D
    weight = sum(orders[:-1]) - 2 * m + m - 2
    assert weight == -2
    # Integrate t^-2 on [2^-k,1] and independently sum the dyadic shells.
    for k in (1, 2, 8, 32, 128):
        assert (1 << k) - 1 == sum(1 << j for j in range(k))
    assert weight + orders[-1] == 1


def examples():
    good = [((2, 2, 2), 2), ((2, 3, 3), 3), ((2, 7, 7), 7), ((3, 3, 6), 4),
            ((3, 4, 5), 5), ((3, 4, 5), 6), ((4, 4, 4), 5), ((2, 2, 2, 3), 4),
            ((2, 2, 2, 2, 2, 2), 9), ((3, 3, 3, 3), 9)]
    # Nonuniqueness can coexist with full differential rank.
    nonunique = [((4, 4, 4), 6), ((3, 6, 6), 8), ((2, 2, 2, 2, 2), 5)]
    # These are sample ranks only. The dimension arguments are in the proof.
    controls = {((3, 3, 3), 4): (21, 26, 26), ((3, 4, 4), 5): (36, 44, 44),
                ((2, 2, 2, 2), 3): (10, 14, 14), ((2, 2, 2, 2), 4): (14, 16, 16)}
    for ns, r in good + nonunique + list(controls):
        control = (ns, r) in controls
        seed = 0 if control else check(ns, r)
        ranks3 = certificate(ns, r, seed, cross_check=True)
        if control:
            assert ranks3 == controls[ns, r]
        else:
            scaling(ns, r)
        kind = 'control' if control else ('nonunique' if (ns, r) in nonunique else 'witness')
        print(f"{kind}: {ns} r={r} seed={seed} ranks={ranks3}")
    print("Exact collision coefficients, singular orders and shell integrals passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=512)
    parser.add_argument("--rank-limit", type=int, default=25)
    args = parser.parse_args()
    examples()
    scan(args.bound)
    scan_ranks(args.rank_limit)
