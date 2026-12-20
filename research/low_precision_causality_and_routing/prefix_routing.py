"""Exact integer replay for the comparator and row-local selection in PREFIX-ROUTING.md."""

from itertools import product
from random import Random

from routing import rn
from tradeoff import compare, nearest


def exchange(x, y, p):
    """Keep a common integer scale so even the smallest step is integral."""
    unit = compare(nearest(x, p), nearest(y, p), p)[1]
    assert unit % (1 << p) == 0
    odd = ((1 << (p - 1)) + 1) * 2 * unit
    even = odd + 2 * unit

    def test(a, t):
        assert rn(t, p) == t and 3 * unit <= 4 * t <= 6 * unit
        shifted = rn(a + rn(unit - t, p), p)
        flag = rn(rn(odd + shifted, p) - odd, p)
        assert flag == (2 * unit if a >= t else 0)
        return flag

    def logic(a, b, base):
        return rn(rn(base + rn(a + b, p) // 2, p) - base, p)

    def both_inputs(t):
        return logic(test(x, t), test(y, t), odd)

    f = both_inputs(unit)
    z = rn(3 * unit // 4 + f // 8, p)
    step = rn(unit + f // 2, p) >> p
    for v in range(p - 3, -1, -1):
        g = both_inputs(z + (step << v))
        increment = rn(g + logic(f, g, even), p) >> (p + 1 - v)
        z = rn(z + increment, p)
    d = rn(z - x, p)
    q = rn(z - d, p)
    small = rn(rn(x - q, p) + rn(y - d, p), p)
    assert (small, z) == (min(x, y), max(x, y))
    return small, z


def boundaries(rng):
    count = 0
    for p in range(4, 7):
        significands = range(1 << (p - 1), 1 << p)
        for x, y, shift in product(significands, significands, range(-2 * p - 2, 2 * p + 3)):
            exchange(x << (p + max(0, shift)), y << (p + max(0, -shift)), p)
            count += 1
    for p in (7, 8, 11, 24, 53):
        low = 1 << (p - 1)
        for _ in range(1500):
            x, y = rng.randrange(low, 2 * low), rng.randrange(low, 2 * low)
            gap = rng.choice([0, 1, p - 1, p, p + 1, rng.randrange(500)])
            pair = [x << p, y << (p + gap)]
            rng.shuffle(pair)
            exchange(*pair, p)
            count += 1
    return count


def prefix_trials(rng):
    rows, k, cols, trials = 4, 7, 3, 5
    checked = 0
    for p in (8, 11, 24):
        def value():
            return rng.randrange(1 << (p - 1), 1 << p) << rng.randrange(p, p + 8)

        seeds = [[[value() for _ in range(k)] for _ in range(trials)] for _ in range(5)]
        for _ in range(20):
            left = [[value() for _ in range(k)] for _ in range(rows)]
            right = [[value() for _ in range(cols)] for _ in range(k)]
            cut = rng.randrange(1, rows)
            # A deterministic row-local rule suffices to check independence
            # of boxes. This is not a test of the probabilistic seed bound.
            for version in range(2):
                outputs = []
                for i in range(rows):
                    if version and i >= cut:
                        left[i] = [value() for _ in range(k)]
                    seed = seeds[sum(x >> p for x in left[i]) % len(seeds)]
                    for j in range(cols):
                        sample = []
                        for weights in seed:
                            scores = [
                                rn(left[i][l] * weights[l], p) * right[l][j] for l in range(k)
                            ]
                            w = max(range(k), key=scores.__getitem__)
                            box = [w] + rng.sample([l for l in range(k) if l != w], 1 + version)
                            best = rn(scores[w], p)
                            for l in box[1:]:
                                best = exchange(best, rn(scores[l], p), p)[1]
                            assert best == max(rn(a, p) for a in scores)
                            sample.append(best)
                        for end in range(trials - 1, 0, -1):
                            for t in range(end):
                                sample[t], sample[t + 1] = exchange(sample[t], sample[t + 1], p)
                        outputs.append(sample[1])
                if not version:
                    before = outputs[: cut * cols]
                else:
                    assert before == outputs[: cut * cols]
                    checked += len(before)
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    random = Random(502)
    print("exact comparator pairs:", boundaries(random))
    print("unchanged prefix outputs:", prefix_trials(random))
