"""Integer checks for ROUTING.md. No third-party dependencies."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, exp, floor, log, log2
from random import Random


def margins(word, m, n):
    rows = [word[i * n : (i + 1) * n] for i in range(m)]
    cols = [word[j::n] for j in range(n)]
    return tuple(tuple(sorted(line)) for line in rows + cols)


def witness(word, m, k, n):
    """Integer perceptron search. Failure to find a witness is never a negative certificate."""
    a = [0] * (m * k)
    b = [0] * (k * n)
    for _ in range(100):
        changed = False
        for cell, w in enumerate(word):
            i, j = divmod(cell, n)
            for l in range(k):
                if l == w or a[i * k + l] + b[l * n + j] > a[i * k + w] + b[w * n + j]:
                    continue
                a[i * k + l] += 1
                b[l * n + j] += 1
                a[i * k + w] -= 1
                b[w * n + j] -= 1
                changed = True
        if not changed:
            return a, b
    raise AssertionError(("unresolved table", word))


def check_minima(word, a, b, m, k, n):
    for i, j in product(range(m), range(n)):
        scores = [a[i * k + l] + b[l * n + j] for l in range(k)]
        best = scores[word[i * n + j]]
        assert best == min(scores) and scores.count(best) == 1


def separate(a, b, m, k, n, height):
    step = 2 * height + 2
    radix = 2 * m * k * k * n
    q = 2 * radix * (2 * height + step * (m * k + k * n) + 1)
    left = [
        q + radix * (x + height + step * h) + 2 * h * k * n
        for h, x in enumerate(a)
    ]
    right = [
        q + radix * (b[l * n + j] + height + step * (m * k + j * k + k - 1 - l))
        + 2 * (l * n + j) + 1
        for l, j in product(range(k), range(n))
    ]
    ordered = left + [right[l * n + j] for j in range(n) for l in reversed(range(k))]
    assert q <= min(ordered) and 2 * max(ordered) < 3 * q
    assert all(x < y for x, y in zip(ordered, ordered[1:]))
    assert all(x % 2 == 0 for x in left) and all(x % 2 == 1 for x in right)
    assert [(x + y) % radix for x in left for y in right] == list(range(1, radix, 2))
    return left, right


def count_patterns(m, k, n, expected):
    words = list(product(range(k), repeat=m * n))
    counts = Counter(margins(word, m, n) for word in words)
    # A duplicate margin is an explicit certificate of impossibility, even
    # if the other table with these margins is itself impossible.
    cases = {w: witness(w, m, k, n) for w in words if counts[margins(w, m, n)] == 1}
    height = max(abs(x) for a, b in cases.values() for x in a + b)
    for word, (a, b) in cases.items():
        check_minima(word, a, b, m, k, n)
        x, y = separate(a, b, m, k, n, height)
        check_minima(word, x, y, m, k, n)
    assert len(cases) == expected
    assert comb(m + k - 1, m) ** n <= len(cases) <= (
        comb(m + k - 1, m) ** n * comb(n + k - 1, n) ** m
    )
    print(f"{m}x{k}x{n}: {len(cases)} strict tables, {len(words) - len(cases)} excluded")


def rank_one_tests():
    def separable(tags, cols):
        for h, x in enumerate(tags):
            assert x + tags[0] == tags[(h // cols) * cols] + tags[h % cols]

    total = 0
    for m, k, n in product(range(1, 7), repeat=3):
        for h in range(k):
            b = [int(l != h) for l in range(k) for _ in range(n)]
            left, right = separate([0] * (m * k), b, m, k, n, 1)
            separable(left, k)
            separable(right, n)
            check_minima([h] * (m * n), left, right, m, k, n)
            total += m * n
    print(f"rank-one demands: {total}")


def monotone_tests():
    total = 0
    for m, k, n in ((2, 2, 2), (2, 3, 3), (3, 3, 3), (3, 4, 2), (4, 3, 2)):
        a = [2 * i * (k - 1 - l) for i in range(m) for l in range(k)]
        cols = list(combinations_with_replacement(range(k), m))
        for choices in product(cols, repeat=n):
            word = tuple(choices[j][i] for i in range(m) for j in range(n))
            b = [0] * (k * n)
            for j, col in enumerate(choices):
                for l in range(k - 1):
                    b[(l + 1) * n + j] = b[l * n + j] + 2 * sum(x <= l for x in col) - 1
            check_minima(word, a, b, m, k, n)
            total += 1
    print(f"independent monotone columns: {total}")


def rn(x, p):
    """Nearest even on signed integers with an unbounded exponent."""
    shift = max(0, x.bit_length() - p)
    unit = 1 << shift
    base, rest = divmod(x, unit)
    return (base + (2 * rest > unit or (2 * rest == unit and base % 2))) * unit


def extract(x, p):
    assert rn(x, p) == x and x > 0
    base = x << (p - 1)
    unit = rn(rn(base + x, p) - base, p)
    assert unit.bit_count() == 1 and x <= 2 * unit <= 4 * x
    return unit


def midpoint_tests():
    checks = 0
    for p in range(3, 54):
        for h in range(p + 4, p + 64):
            ulp = 1 << (h - p + 1)
            z = (1 << h) + ulp
            center = 3 * (1 << h) // 2 + ulp
            assert rn(z, p) == z
            for sign in (-1, 1):
                fused = rn(3 * z // 2 + sign, p)
                split = rn(rn(3 * z // 2, p) + sign, p)
                assert (fused - center) << (p - 1) == (1 << h if sign > 0 else 0)
                assert split == center + ulp
                checks += 1
    print(f"FMA midpoint probes: {checks}")


def selector_tests():
    for p in range(2, 18):
        for x in range(1 << (p - 1), 1 << p):
            extract(x, p)
    rng = Random(555)
    cells = 0
    for p, (m, k, n) in product((2, 3, 8, 11, 24, 53), ((1, 32, 1), (8, 8, 8), (5, 13, 7))):
        for spread in (0, 4, 512):
            for _ in range(20):
                def value():
                    return rng.randrange(1 << (p - 1), 1 << p) << rng.randint(0, spread)

                a = [[value() for _ in range(k)] for _ in range(m)]
                b = [[value() for _ in range(n)] for _ in range(k)]
                # The random sample finds an index only. All checks on
                # the selected program and the target use exact integers.
                for _ in range(100):
                    q = [floor(-log2(-log(1 - rng.random()))) for _ in range(k)]
                    offset = max(0, -min(q))
                    mass = sum(map(abs, q))
                    for i, j in product(range(m), range(n)):
                        terms = [a[i][l] * b[l][j] for l in range(k)]
                        s = sum(terms)
                        target = 1 << (((4 * s) // 3).bit_length() - 1)
                        w = max(range(k), key=lambda l: terms[l] << (q[l] + offset))
                        unit = extract(rn(terms[w], p), p)
                        h = target.bit_length() - unit.bit_length() - q[w]
                        mass += abs(h)
                        shift = q[w] + h
                        assert unit << max(0, shift) == target << max(0, -shift)
                        assert 3 * abs(s - target) <= s
                    if mass <= 4 * k + 7 * m * n:
                        break
                else:
                    raise AssertionError("no short selection found")
                cells += m * n
    print(f"selector outputs: {cells}; power extraction: all mantissas at p=2..17")


def check_group_bound():
    # Exhaust all row/column choices on 2x2 groups with two labels.
    # Each list permits only label zero. The second group size tests padding.
    for n in (2, 3):
        s, g = 2, (n + 1) // 2
        values = {}
        for state in product(range(s), repeat=2 * n * g):
            counts = Counter()
            for l in range(n):
                for r, c in product(range(g), repeat=2):
                    i = r * s + state[2 * g * l + r]
                    j = c * s + state[2 * g * l + g + c]
                    if i < n and j < n:
                        counts[i, j] += 1
            misses = sum(x == 1 for x in counts.values())
            for r, c in product(range(g), repeat=2):
                i, j = r * s + state[r], c * s + state[g + c]
                misses -= counts[i, j] == 1
            values[state] = misses
        mean = n * n * (n - 1) / (s * s) * (1 - 1 / (s * s)) ** (n - 1)
        assert sum(values.values()) == mean * len(values)
        for state, x in values.items():
            for t, bit in enumerate(state):
                other = state[:t] + (1 - bit,) + state[t + 1 :]
                assert abs(x - values[other]) <= 2 * g
        assert sum(x == 0 for x in values.values()) / len(values) <= exp(-mean**2 / (4 * n * g**3))
    print("bounded differences: all binary groups for N=2,3")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for shape in ((2, 2, 2, 14), (2, 3, 2, 75), (2, 3, 3, 573), (3, 2, 3, 230), (3, 3, 3, 9951)):
        count_patterns(*shape)
    monotone_tests()
    rank_one_tests()
    midpoint_tests()
    selector_tests()
    check_group_bound()
