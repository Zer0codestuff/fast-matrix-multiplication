"""Exact finite tests for three classes of letters and the two growth arguments."""

import json
import sys
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod

if sys.flags.optimize or not __debug__:
    raise RuntimeError("Run with assertions enabled")
if sys.version_info < (3, 10):
    raise RuntimeError("Python 3.10+ required")

counts = Counter()


def sign(word):
    return (-1) ** sum(a > b for i, a in enumerate(word) for b in word[i+1:])


def permute(word, bank, perm):
    letters = [word[i][bank] for i in perm]
    order = [i for i in perm if word[i][bank] < 2]
    moved = tuple(t[:bank] + (x,) + t[bank+1:] for t, x in zip(word, letters))
    return moved, sign(order)


def odd_labels(word):
    return tuple(2*b+x for slot in word for b, x in enumerate(slot) if x < 2)


def crossing(word):
    return sign(tuple((b, i) for i, t in enumerate(word) for b, x in enumerate(t) if x < 2))


def edges(even_count):
    # An upper triangular entry is a list of independent slot variables.
    result = {}
    for t in product(range(2+even_count), repeat=3):
        odds = odd_labels((t,))
        if len(odds) == 2 and 0 in t:
            result.setdefault(odds, []).append(t)
    return result


def compare_pfaffians(size, evens):
    """Compare every coefficient of a projected power via independent bank averages."""
    edge = edges(evens)
    slots = sorted(t for choices in edge.values() for t in choices)
    assert len(slots) == 9*evens
    lookup = set(slots)

    @cache
    def pf(indices):
        if not indices:
            return Counter({(): 1})
        poly = Counter()
        for j in range(1, len(indices)):
            others = indices[1:j]+indices[j+1:]
            for slot in edge.get((indices[0], indices[j]), ()):
                for monomial, value in pf(others).items():
                    poly[tuple(sorted((slot,)+monomial))] += (-1)**(j-1)*value
        return poly

    actions = tuple(permutations(range(size)))
    for word in product(slots, repeat=size):
        row = Counter()
        for triple in product(actions, repeat=3):
            new, scale = word, crossing(word)
            for bank, perm in enumerate(triple):
                new, sg = permute(new, bank, perm)
                scale *= sg
            if all(slot in lookup for slot in new):
                row[tuple(sorted(new))] += scale*crossing(new)
        row = {m: v for m, v in row.items() if v}
        labels = odd_labels(word)
        expected = {}
        if len(labels) == len(set(labels)):
            even = lambda w: Counter((b, x) for t in w for b, x in enumerate(t) if x >= 2)
            target = even(word)
            factor = sign(labels)*factorial(size)*prod(factorial(k) for k in target.values())
            expected = {m: factor*v for m, v in pf(tuple(sorted(labels))).items()
                        if even(m) == target and v}
        assert row == expected
        counts["bank_action_triples"] += len(actions)**3
        counts["polynomial_rows"] += 1
        counts["cancelled_rows"] += not row
        counts["nonzero_coefficients"] += len(row)


def regions():
    # Index X, Y, Z by lengths. Enumerate multisets in each region.
    from itertools import combinations_with_replacement
    kinds = ((2, 0), (1, 1), (1, 0), (0, 2), (0, 1), (0, 0))
    def profile(part):
        return sum(a for a, _ in part), sum(b for _, b in part)
    for n in range(1, 10):
        for part in combinations_with_replacement(kinds, n):
            a = profile(part)[0]-n
            if a >= 0 and profile(part)[1] == n-a and part.count((2, 0)) <= a:
                assert part.count((2, 0)) == a and part.count((1, 1)) == n-a
                counts["tight_X"] += 1
            if (2, 0) not in part and profile(part) == (n, 0):
                assert set(part) == {(1, 0)}
                counts["tight_Y"] += 1
            if profile(part)[0] == 0:
                assert all(x[0] == 0 for x in part)
                counts["tight_Z"] += 1
            counts["region_multisets"] += 1


def average(vec, bank, positions):
    out = Counter()
    n = len(next(iter(vec)))
    for dest in permutations(positions):
        perm = list(range(n))
        for i, j in zip(positions, dest):
            perm[i] = j
        for word, coeff in vec.items():
            term, s = permute(word, bank, perm)
            out[term] += s*coeff
    return Counter({m: v for m, v in out.items() if v})


def growth():
    # Build invariant inputs by signed diagonal orbit sums. Include repeated
    # odd labels with distinct even partners to force vanishing extensions.
    slots = [(2,)*b+(v,)+(2,)*(2-b) for b in range(3) for v in range(2)]
    slots.extend([(0, 3, 2), (2, 0, 3), (3, 2, 0)])
    for n in range(2, 5):
        for chosen in combinations(slots, n):
            vec = Counter({word: crossing(word)*sign(word) for word in permutations(chosen)})
            for b in range(1, min(n, 3)):
                head = tuple(range(b))
                proj = vec
                for a in range(3):
                    proj = average(proj, a, head)
                if not proj:
                    counts["zero_heads"] += 1
                    continue
                ext = tuple(range(b+1))
                full = vec
                for a in range(3):
                    full = average(full, a, ext)
                    if not full:
                        break
                for omitted in range(3):
                    pair = proj
                    for a in range(3):
                        if a != omitted:
                            pair = average(pair, a, ext)
                            if not pair:
                                break
                    # Unnormalized averages on both sides.
                    assert {w: c*factorial(b+1) for w, c in pair.items()} == {
                        w: c*factorial(b)**3 for w, c in full.items()}
                    counts["omitted_bank_identities"] += 1
                    counts["failed_extensions"] += not full
                    for word in proj:
                        for j in range(b, n):
                            if word[j][omitted] < 2:
                                continue
                            for a in range(3):
                                if a == omitted:
                                    continue
                                for i in head:
                                    if (word[i][a] < 2) == (word[j][a] < 2):
                                        continue
                                    perm = list(range(n))
                                    perm[i], perm[j] = perm[j], perm[i]
                                    new, _ = permute(word, a, perm)
                                    assert new not in proj
                                    counts["cross_swaps"] += 1


def strips():
    def diagrams(n, top):
        if n == 0:
            yield ()
        for v in range(1, min(n, top)+1):
            for rest in diagrams(n-v, v):
                yield (v,)+rest

    for n in range(1, 14):
        for cols in diagrams(n, n):
            for b in range(len(cols)+1):
                for selected in combinations(range(len(cols)), b):
                    tail = tuple(x-(i in selected) for i, x in enumerate(cols))
                    if sorted(tail, reverse=True) != list(tail):
                        continue
                    j = sum(i+1-cols[i] for i in selected)-comb(b, 2)
                    missed = sum(x for i, x in enumerate(cols) if i not in selected)
                    assert sum(tail)+j >= missed
                    if tail[0] == cols[0]:
                        assert missed >= cols[0]
                    counts["horizontal_strips"] += 1
    assert 2688+64+4+21+3048 <= 6000
    assert 21**3 >= 16**3*2
    assert 9**2 < 4**2*4*2
    for q in range(1, 41):
        for u in range(q, 101):
            w = q*q+2*q*u
            assert (3*q-1)*(3*w*w+1) <= 84*q**3*u**2
            counts["variable_bounds"] += 1


if __name__ == "__main__":
    for size, evens in ((1, 2), (2, 2), (3, 1)):
        compare_pfaffians(size, evens)
    regions()
    growth()
    strips()
    assert counts["failed_extensions"] and counts["cancelled_rows"] and counts["cross_swaps"]
    print(json.dumps(counts, indent=2, sort_keys=True))

