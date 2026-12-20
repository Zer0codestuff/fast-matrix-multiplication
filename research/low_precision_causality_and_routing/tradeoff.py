"""Finite checks for TRADEOFF.md, using integer products and an exact small cover solver."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import ceil, e, exp, log, log2
from random import Random

from routing import check_minima, margins, rn, witness


def ceildiv(x, y):
    return (x + y - 1) // y


def bands(n, r, rng):
    g = n // (2 * r)
    b = n // g
    width = ceildiv(2 * n - 1, g)
    h = ceil(b**0.5)
    blocks = ceildiv(n, h)
    assert 2 * r <= b <= 4 * r and width <= 8 * r
    assert b / h**2 * (1 - 1 / h**2) ** (b - 1) >= 1 / (4 * e)
    rows = [[rng.randrange(h) for _ in range(blocks)] for _ in range(g * b)]
    cols = [[rng.randrange(h) for _ in range(blocks)] for _ in range(g * b)]
    centers = [(2 * (l // b) + 1) * width - 1 for l in range(g * b)]
    # Multiply the affine scores and penalties by n, adding l as the tie breaker.
    left = [
        n * (c * c - 4 * c * i + (rows[l][i // h] != i % h)) + l
        for i in range(n) for l, c in enumerate(centers)
    ]
    right = [
        n * (-4 * c * j + (cols[l][j // h] != j % h))
        for l, c in enumerate(centers) for j in range(n)
    ]
    word = []
    influence = Counter()
    for i, j in product(range(n), repeat=2):
        band = (i + j) // width
        possible = range(band * b, (band + 1) * b)
        assert possible.stop <= g * b
        penalties = {}
        for l in possible:
            x, y = rows[l][i // h] == i % h, cols[l][j // h] == j % h
            penalties[l] = (2 - x - y, l)
            influence["row", l, i] += y
            influence["col", l, j] += x
        word.append(min(possible, key=penalties.get))
    assert max(influence.values()) <= ceildiv(width, h) + 1
    check_minima(word, left, right, n, g * b, n)


def small_covers():
    # 2x2 output, three labels, two allowed per cell. Test actual cover
    # numbers, without treating the fractional LP relaxation as exact.
    words = list(product(range(3), repeat=4))
    mult = Counter(margins(w, 2, 2) for w in words)
    full = [w for w in words if mult[margins(w, 2, 2)] == 1]
    for w in full:
        witness(w, 2, 3, 2)
    best = [1]
    branches = 0
    for t in range(1, 5):
        best.append(best[-1])
        for cells in combinations(range(4), t):
            cases = sorted({tuple(w[x] for x in cells) for w in full})
            universe = (1 << len(cases)) - 1
            classes = [
                [sum(1 << i for i, w in enumerate(cases) if w[x] == l) for l in range(3)]
                for x in range(t)
            ]
            boxes = []
            for omissions in product(*classes):
                covered = universe
                for mask in omissions:
                    covered &= ~mask
                boxes.append(covered)

            @cache
            def possible(family, budget):
                if not family:
                    return True
                if not budget or family.bit_count() > budget * (1 << t):
                    return False
                pivot = family & -family
                options = {family & ~box for box in boxes if pivot & box}
                return any(possible(rest, budget - 1) for rest in sorted(options, key=int.bit_count))

            def cost(family):
                return next(c for c in range(1 + family.bit_count()) if possible(family, c))

            families = {universe}
            for line in classes:
                families.update(f & mask for f in list(families) for mask in line)
            for family in families:
                k = cost(family)
                if k > 2 * best[t // 2]:
                    rich = sum(
                        all(2 * t * 3 * cost(family & mask) >= k for mask in line)
                        for line in classes
                    )
                    assert 2 * rich > t
                    branches += 1
            best[t] = max(best[t], cost(universe))
    assert branches > 0
    print("box covers for 0..4 cells:", best, "branching cases:", branches)


def nearest(x, p):
    base = x << (p - 1)
    return rn(base - rn(base - x, p), p)


def greater(x, y, p):
    base = y << p
    return nearest(rn(rn(x + base, p) - base, p), p)


def compare(x, y, p):
    # Multiply both operands by two to keep x/2 integral at the second gate.
    left = greater(2 * x, 2 * y, p) // 2
    right = greater(2 * y, x, p) // 2
    return (x - left) + (y - right), left + right


def order_statistic(values, j, p):
    work = list(values)
    for end in range(len(work) - 1, 0, -1):
        for i in range(end):
            work[i], work[i + 1] = compare(work[i], work[i + 1], p)
    assert work == sorted(values)
    return work[j - 1]


def arithmetic():
    for p in range(4, 21):
        u = 1 << (p - 1)
        for x in range(u, 2 * u):
            assert nearest(x, p) == (2 * u if 2 * x >= 3 * u else u)
    pairs = 0
    for p in range(4, 54):
        for gap in range(4 * p + 20):
            for x, y in ((1, 1 << gap), (1 << gap, 1)):
                assert compare(x, y, p) == (min(x, y), max(x, y))
                pairs += 1
    print(f"power extraction p=4..20; {pairs} comparator pairs")


def weighted_lists(rng):
    # Integer-valued significands times a common denominator. The list
    # includes the exact winner but can omit the rounded winner.
    trials = 31
    rank = ceil(trials / e)
    checked = 0
    denominator = 1 << 96
    for p, n in product((8, 11, 24), (3, 8, 16)):
        for _ in range(70):
            terms = [
                (rng.randrange(1, 1 << p) * rng.randrange(1, 1 << p)) << rng.randrange(16)
                for _ in range(n)
            ]
            scores, outputs = [], []
            for _ in range(trials):
                z = [int(denominator / -log(1 - rng.random())) for _ in range(n)]
                assert min(z) > 0
                scores.append(max(x * y for x, y in zip(terms, z)))
                winner = max(range(n), key=lambda l: terms[l] * z[l])
                labels = [winner] + rng.sample([l for l in range(n) if l != winner], n // 2 - 1)
                powers = [
                    nearest(rn(rn(terms[l], p) * rn(z[l], 8), p), p) for l in labels
                ]
                largest = powers[0]
                for x in powers[1:]:
                    largest = compare(largest, x, p)[1]
                assert 3 * largest * 256**3 >= 2 * scores[-1] * 255**3
                assert 3 * largest * 256**3 <= 4 * scores[-1] * 257**3
                outputs.append(largest)
            s = sum(terms) * denominator
            answer = order_statistic(outputs, rank, p)
            if 92 * s <= 100 * sorted(scores)[rank - 1] <= 108 * s:
                assert 60 * s < 100 * answer < 146 * s
                checked += 1
    assert checked
    print(f"weighted lists: {checked} in-range statistics out of 630 draws")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    random = Random(555)
    shapes = 0
    for size in range(2, 33):
        for budget in range(1, size // 2 + 1):
            bands(size, budget, random)
            shapes += 1
    print("band constructions:", shapes)
    small_covers()
    arithmetic()
    weighted_lists(random)
    gap = min(1 / e - exp(-1 / 0.92), exp(-1 / 1.08) - 1 / e)
    count = ceil(log(16 * 512**2) / (2 * gap**2))
    print("N=512 sufficient trials:", count, "exponent cutoff:", ceil(log2(16 * 512 * count)))
