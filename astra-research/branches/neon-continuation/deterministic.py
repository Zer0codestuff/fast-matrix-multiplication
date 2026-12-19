"""Construct signed Strassen blocks by exact trace comparisons. See DETERMINISTIC.md."""
import argparse
from collections import defaultdict
from functools import cache
from itertools import product
from math import prod

from signing import BASE, BITS, Q, ROOT, SCALE, child, edges, json, rule, tables

SIGNS = list(product((1, -1), repeat=3))
ROWS = {(s, code): rule(s, vec) for s in BITS for code, vec in enumerate(SIGNS)}


def power_cover(x, step):
    """Smallest 2**(step*b) >= x, represented by b."""
    assert x > 0
    b = (x.numerator.bit_length()-x.denominator.bit_length())//step
    while Q(2)**(step*b) < x:
        b += 1
    return b


def paths(word):
    active = {(): (0, (), ())}
    for digit in word:
        active = {p+(r,): (child(s, r), left+(tuple(u),), right+(tuple(v),))
                  for p, (s, left, right) in active.items()
                  for r, (_, u, v, w) in enumerate(ROWS[s, 0]) if digit in w}
    return {p: (u, v) for p, (_, u, v) in active.items()}


def weights(word, active, transitions):
    """Prepare dyadic weights and diagonal square roots for all cuts of one word."""
    n = len(word)
    reduced = tuple(min(x, x ^ 3) for x in word)
    diagonals = [defaultdict(Q), defaultdict(Q)]
    grid = {p: {} for p in active}
    active_prefix = {(p[:t], side): pair[side][:t] for p, pair in active.items()
                     for side in BITS for t in range(n+1)}
    prefixes = defaultdict(set)
    for (p, side), supports in active_prefix.items():
        prefixes[len(p), side].update(product(*supports))

    @cache
    def shape(side, a, i):
        # The first a letters use the Path, Path distribution. Extras are uniform.
        letters = tuple(x ^ (g ^ h) for x, g, h in zip(i, word, reduced))
        value = Q(1, 3**(len(i)-max(0, a-1)))
        for t in range(1, a):
            h = reduced[t+1] if t+1 < a else 0
            key = reduced[t-1], reduced[t], h, letters[t-1]
            value *= Q(transitions[side][key][letters[t]], SCALE)
        return value

    @cache
    def response(side, a, supports):
        return sum(1/shape(side, a, i) for i in product(*supports))

    for j, k in product(range(n+1), repeat=2):
        a, b = sorted((j, k))
        for p, (u, v) in active.items():
            ratio = response(1, a, v[:a])/response(0, a, u[:a])
            if j != k:
                size = prod(map(len, (v if j < k else u)[a:b]))
                mixed = Q(size**2*3**(b-a), 2*8**(b-a))
                ratio *= mixed if j < k else 1/mixed
            ratio *= Q(prod(map(len, v[b:])), prod(map(len, u[b:])))
            grid[p][j, k] = power_cover(ratio, 2)

        for side, cut in enumerate((j, k)):
            # Use the least suffix multiplier for the chosen prefix shape.
            mass = defaultdict(Q)
            for p, pair in active.items():
                w = Q(2)**((1-2*side)*grid[p][j, k])
                for z in product(*pair[side][cut:]):
                    mass[p[:cut], z] += w
            peak = defaultdict(Q)
            for (p, z), w in mass.items():
                peak[z] = max(peak[z], w*response(side, a, active_prefix[p, side]))
            for i in prefixes[cut, side]:
                d = shape(side, a, i)
                for z, c in peak.items():
                    diagonals[side][i+z] += d*c

    exponents = {p: min(max(row[j, k] for k in range(n+1)) for j in range(n+1))
                 for p, row in grid.items()}
    for side in BITS:
        roots = {i: power_cover(d, 2) for i, d in diagonals[side].items()}
        assert sum(Q(4)**b for b in roots.values()) <= 8*96*(n+1)**2*BASE**n
        weights2 = {p: (1-2*side)*x for p, x in exponents.items()}
        for cut in range(n+1):
            combined = defaultdict(Q)
            for p, pair in active.items():
                for z in product(*pair[side][cut:]):
                    combined[p[:cut], z] += Q(2)**weights2[p]
            for (p, z), w in combined.items():
                assert w*sum(Q(4)**(-roots[i+z])
                             for i in product(*active_prefix[p, side])) <= 1
        yield weights2, roots


def trace_power(matrix, k):
    """For symmetric integer matrices the last squaring needs only the trace."""
    if k == 1:
        return sum(row[i] for i, row in enumerate(matrix))
    while k > 2:
        matrix = [[sum(a*b for a, b in zip(x, y)) for y in matrix] for x in matrix]
        k //= 2
    return sum(a*a for row in matrix for a in row)


def assign_block(n):
    E = edges()
    data = json.loads((ROOT / "signing.json").read_text())
    transitions = [tables(E, side, row)[0] for side, row in enumerate(data)]
    k = 1 << (n-1).bit_length()
    # The matrix at a vertex is a sum of signed outer products with
    # suffix coordinates pinned. Factor out a common power of two.
    tests = []
    for word in product(range(4), repeat=n):
        active = paths(word)
        for side, (w, roots) in enumerate(weights(word, active, transitions)):
            indices = {i: j for j, i in enumerate(sorted(roots))}
            shift = max(0, 2*max(roots.values())-min(w.values()))
            rows = {p: [(i, indices[i]) for i in product(*pair[side])]
                    for p, pair in active.items()}
            tests.append((side, w, roots, shift, rows))
    chosen = {}
    bound = 2*16**n*(1+Q(1, 2*k))**k
    for level in range(n):
        partial = []
        updates = defaultdict(list)
        for test, (side, w, roots, shift, rows) in enumerate(tests):
            den = (1 << shift)*2*k*(level+1)*(level+2)
            matrix = [[den*int(a == b) for b in range(len(roots))] for a in range(len(roots))]
            changes = defaultdict(list)
            for path, coords in rows.items():
                p = path[:level]
                r = path[level]
                state = 0
                factors = []
                for t, term in enumerate(p):
                    factors.append(ROWS[state, chosen[p[:t]]][term][1+side])
                    state = child(state, term)
                digits = [ROWS[state, code][r][1+side] for code in range(8)]
                signs = [prod(f[x] for f, x in zip(factors, i)) for i, _ in coords]
                for (i, a), s in zip(coords, signs):
                    for (l, b), t in zip(coords, signs):
                        if i[level+1:] != l[level+1:]:
                            continue
                        x = (s*t) << (shift+w[path]-roots[i]-roots[l])
                        if i[level] == l[level]:
                            matrix[a][b] += x*(level+2)
                            values = [-x]*8
                        else:
                            values = [x*(level+1)*f[i[level]]*f[l[level]] for f in digits]
                        changes[p].append((a, b, values))
            partial.append((matrix, den**k))
            for p, delta in changes.items():
                updates[p].append((test, delta))
        score = sum(Q(trace_power(m, k), d) for m, d in partial)
        assert score <= bound
        for p, update in sorted(updates.items()):
            costs = [Q(0)]*8
            for test, delta in update:
                m, d = partial[test]
                before = trace_power(m, k)
                for code in range(8):
                    for a, b, v in delta:
                        m[a][b] += v[code]
                    costs[code] += Q(trace_power(m, k)-before, d)
                    for a, b, v in delta:
                        m[a][b] -= v[code]
            assert sum(costs) <= 0
            best = min(range(8), key=costs.__getitem__)
            chosen[p] = best
            for test, delta in update:
                m, _ = partial[test]
                for a, b, v in delta:
                    m[a][b] += v[best]
            score += costs[best]
        assert score == sum(Q(trace_power(m, k), d) for m, d in partial)
        assert score <= bound
    assert len(chosen) == (7**n-1)//6
    return chosen


def replay(n, choices):
    from verify_execution_exact import matmul_ref, mul_block_fsm, rand_mat
    orients, trans = {}, {}
    for p, code in choices.items():
        state = 0
        for r in p:
            state = child(state, r)
        orients[p] = ROWS[state, code]
        trans[p] = [p+(r,) for r in range(7)]
    a, b = rand_mat(2**n, 123), rand_mat(2**n, 456)
    count = {"mults": 0, "adds": 0}
    assert mul_block_fsm(a, b, (), 2, orients, trans, count) == matmul_ref(a, b)
    assert count == {"mults": 7**n, "adds": 6*(7**n-4**n)}
    print("Signed block replay:", 2**n, count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=3)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    if args.depth < 1:
        parser.error("depth must be positive")
    schedule = assign_block(args.depth)
    print("Breadth-first sign codes:", "".join(str(code) for code in schedule.values()))
    if args.replay:
        replay(args.depth, schedule)
