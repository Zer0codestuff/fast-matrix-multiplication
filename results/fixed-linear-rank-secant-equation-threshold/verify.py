"""Finite exact regressions for the fixed-ratio proof. Python 3.10+."""

import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod

if sys.flags.optimize or not __debug__:
    raise RuntimeError("Run with assertions enabled")


@cache
def parts(n, bound=None):
    if not n:
        return ((),)
    top = min(n, bound if bound is not None else n)
    return tuple((a,) + r for a in range(top, 0, -1) for r in parts(n - a, a))


def cells(shape):
    return [j - i for i, size in enumerate(shape) for j in range(size)]


def centralizer(mu):
    return prod(k**b * factorial(b) for k, b in Counter(mu).items())


@cache
def dimension(shape):
    if not shape:
        return 1
    return sum(dimension(tuple(x for x in shape[:i] + (a - 1,) + shape[i+1:] if x))
               for i, a in enumerate(shape) if i + 1 == len(shape) or a > shape[i+1])


@cache
def character(shape, mu):
    if not mu or mu[0] == 1:
        return dimension(shape)
    h = len(shape)
    beads = tuple(x + h - i - 1 for i, x in enumerate(shape))
    value = 0
    for i, x in enumerate(beads):
        y = x - mu[0]
        if y < 0 or y in beads:
            continue
        moved = sorted(beads[:i] + (y,) + beads[i+1:], reverse=True)
        nu = tuple(b + j + 1 - h for j, b in enumerate(moved) if b + j + 1 > h)
        value += (-1)**sum(y < b < x for b in beads) * character(nu, mu[1:])
    return value


@cache
def charrow(shape):
    return tuple(character(shape, m) for m in parts(sum(shape)))


@cache
def sizes(n):
    return tuple(factorial(n) // centralizer(m) for m in parts(n))


def kron(a, b, c):
    n = sum(a)
    k = sum(w * i * j * l for w, i, j, l in zip(sizes(n), charrow(a), charrow(b), charrow(c)))
    assert k >= 0 and k % factorial(n) == 0
    return k // factorial(n)


def cycle_type(perm, lengths=None):
    unused = set(range(len(perm)))
    cycles = []
    while unused:
        i = min(unused)
        z = 0
        while i in unused:
            unused.remove(i)
            z += 1 if lengths is None else lengths[i]
            i = perm[i]
        cycles.append(z)
    return tuple(sorted(cycles, reverse=True))


def trace_data(n, b):
    # Cut cycles of an arbitrary permutation immediately before each of
    # the b marked letters. Rewiring the chunks is uniform in S_b.
    out = []
    for covered in range(b, n + 1):
        for lengths in parts(covered):
            if len(lengths) != b:
                continue
            multiplicity = factorial(b) // prod(factorial(k) for k in Counter(lengths).values())
            ct = Counter(cycle_type(t, lengths) for t in permutations(range(b)))
            for rest in parts(n - covered):
                weights = [(tuple(sorted(key + rest, reverse=True)), v) for key, v in ct.items()]
                avg = {a: sum(u * character(a, typ) for typ, u in weights) for a in parts(n)}
                out.append((multiplicity * (factorial(n - b) // centralizer(rest)), avg))
    assert sum(w for w, _ in out) * factorial(b) == factorial(n)
    return out


def raw_trace(a, b, c, data):
    return sum(w * row[a] * row[b] * row[c] for w, row in data)


def direct_traces():
    count = 0
    for n in range(2, 7):
        for b in range(2, min(n, 5) + 1):
            # Independent literal average of the diagonal permutation
            # followed by three separately uniform block permutations.
            classes = Counter()
            for sigma in permutations(range(n)):
                types = Counter(cycle_type(tuple(sigma[j] for j in pi) + sigma[b:])
                                for pi in permutations(range(b)))
                classes[tuple(sorted(types.items()))] += 1
            literal = [(w, {a: sum(v * character(a, typ) for typ, v in data)
                            for a in parts(n)}) for data, w in classes.items()]
            chunks = trace_data(n, b)
            for x in combinations_with_replacement(parts(n), 3):
                assert raw_trace(*x, literal) == factorial(b) * raw_trace(*x, chunks)
                count += 1
    return count


def kronecker_checks():
    rows = Counter()
    for n in range(2, 11):
        assert sum(dimension(a)**2 for a in parts(n)) == factorial(n)
        tables = {b: trace_data(n, b) for b in range(2, min(n, 5) + 1)}
        for a, b, c in combinations_with_replacement(parts(n), 3):
            g = kron(a, b, c)
            rows['triples'] += 1
            if g:
                rows['positive'] += 1
            last = Fraction(g)
            for block, data in tables.items():
                t = Fraction(raw_trace(a, b, c, data), factorial(n) * factorial(block)**2)
                assert 0 <= t <= last
                if block == 2:
                    assert t == Fraction(g, 4) * (
                        1 + Fraction(sum(sum(cells(l)) for l in (a, b, c)), comb(n, 2)))
                if block > min(a[0], b[0], c[0]):
                    assert t == 0
                if g and not t:
                    rows[f'J{block}_full_kernel_triples'] += 1
                if g and not t and block <= min(a[0], b[0], c[0]):
                    rows[f'J{block}_full_kernel_despite_width'] += 1
                last = t
                rows['traces'] += 1
    return dict(rows)


def jacobian(d, points):
    for pt in points:
        for i, j in product(range(3), range(d)):
            u, v, w = [row if bank != i else [int(k == j) for k in range(d)]
                       for bank, row in enumerate(pt)]
            yield [x * y * z for x in u for y in v for z in w]


def filling_check(d):
    r = 5 if d == 3 else (d**3 + 3*d - 3) // (3*d - 2)
    prime = 1009
    assert all(prime % k for k in range(2, 32))
    state = 41
    def vec():
        nonlocal state
        row = []
        for _ in range(d):
            state = (1664525 * state + 1013904223) % 2**32
            row.append(state % prime)
        return row
    points = [[vec() for _ in range(3)] for _ in range(r)]
    basis = {}
    for row in jacobian(d, points):
        row = [x % prime for x in row]
        for j in range(len(row)):
            x = row[j]
            if x == 0:
                continue
            if j not in basis:
                scale = pow(x, -1, prime)
                basis[j] = [v * scale % prime for v in row[j:]]
                break
            row[j:] = [(a - x*b) % prime for a, b in zip(row[j:], basis[j])]
    assert len(basis) == d**3
    return r


def strassen(d):
    eye = [[int(i == j) for j in range(d)] for i in range(d)]
    mats = [eye, [[i*x for x in row] for i, row in enumerate(eye)], eye[1:] + eye[:1]]
    value = rank([[0 if u == v else (1 if (u+1) % 3 == v else -1)*mats[3-u-v][i][j]
                   for v in range(3) for j in range(d)] for u in range(3) for i in range(d)])
    assert value == 3*d
    if d == 3:
        pts = [[v]*3 for v in eye + [[1, 1, 1]]]
        assert rank(jacobian(3, pts)) == 26
        assert kron((1,)*3, (1,)*3, (1,)*3) == 0
    return value


def artinian():
    output = {}
    for d in range(3, 9):
        zeros = {}
        for n in range(2, 3 * d - 1):
            bycontent = defaultdict(list)
            pool = [l for l in parts(n) if len(l) <= d]
            content = {l: sum(cells(l)) for l in pool}
            for l in pool:
                bycontent[content[l]].append(l)
            for a, b in combinations_with_replacement(pool, 2):
                for c in bycontent[-comb(n, 2) - content[a] - content[b]]:
                    if c > b:
                        continue
                    g = kron(a, b, c)
                    if g:
                        zeros.setdefault(n, []).append((a, b, c, g))
        top = max(zeros)
        assert top == (3 * d - 1) // 2 and set(zeros) == set(range(2, top + 1))
        output[d] = {'J2_exact_top': top, 'top_types': zeros[top], 'last_checked': 3*d - 2,
                     'higher_power_bounds': {}}
        order = strassen(d)
        filling = filling_check(d)
        output[d].update({'filling_rank_upper': filling, 'Strassen_matrix_rank': order})
        for a in range(2, 5):
            # Products use direction-degree budgets 2 and 1. In dimension
            # three the multiplicity proof in the text gives the exact top.
            lower = order * (a//2) + top * (a % 2)
            upper = (9*a)//2 if d == 3 else filling * a
            assert lower <= upper
            output[d]['higher_power_bounds'][f'J{a+1}'] = [lower, upper]
            assert kron((1,)*d, (1,)*d, (d,)) == 1
    return output


def clean(v):
    return {k: a for k, a in v.items() if a}


def norm(v):
    return sum(x*x for x in v.values())


def reorder(word, perm, odd):
    # New positions read old indices in order perm.
    seq = [i for i in perm if word[i] in odd]
    return tuple(word[i] for i in perm), (-1)**sum(i > j for i, j in combinations(seq, 2))


def signed_chain(shape, cols, rows):
    # Residual shapes in this literal test are a single row or column.
    chain = []
    odd = set()
    ref = []
    lam = shape
    for sign in [-1] * cols + [1] * rows:
        chain.append((len(ref), lam))
        if sign == -1:
            length = len(lam)
            lam = tuple(a-1 for a in lam if a > 1)
            odd.add(len(chain)-1)
        else:
            length = lam[0]
            lam = lam[1:]
        ref += [len(chain)-1] * length
    assert len(lam) <= 1 or lam[0] == 1
    if len(lam) > 1:
        odd.add(len(chain))
    ref += [len(chain)] * sum(lam)
    p = sum(shape)
    vec = {tuple(ref): 1}
    for offset, tail in reversed(chain):
        nxt = Counter()
        for perm in permutations(range(p - offset)):
            scale = character(tail, cycle_type(perm))
            if not scale:
                continue
            r = tuple(range(offset)) + tuple(offset+i for i in perm)
            for w, a in vec.items():
                y, sign = reorder(w, r, odd)
                nxt[y] += a * sign * scale
        vec = clean(nxt)
        assert vec
    sizes_by_class = Counter(ref)
    trans = {}
    for i, j in combinations(range(p), 2):
        r = list(range(p))
        r[i], r[j] = r[j], r[i]
        trans[i, j] = r

    def star(i, letter=None):
        out = Counter()
        for w, coeff in vec.items():
            if letter is not None and w[i] != letter:
                continue
            for j in range(p):
                if i == j or (letter is not None and w[j] == letter):
                    continue
                y, sign = reorder(w, trans[min(i, j), max(i, j)], odd)
                out[y] += sign * coeff
        return clean(out)

    cross = Counter()
    for a, b in combinations(sorted(sizes_by_class), 2):
        out = Counter()
        for w, coeff in vec.items():
            for (i, j), r in trans.items():
                if {w[i], w[j]} == {a, b}:
                    y, sign = reorder(w, r, odd)
                    out[y] += sign * coeff
        eigen = (1 if a in odd else -1) * sizes_by_class[b]
        assert clean(out) == {w: eigen * coeff for w, coeff in vec.items()}
        cross[a] += eigen
        cross[b] += eigen
    for a, size in sizes_by_class.items():
        sign = -1 if a in odd else 1
        assert sum(norm(star(i, a)) for i in range(p)) == norm(vec) * (
            size * (p - size) + sign * (size - 1) * cross[a])
    assert sum(norm(star(i)) for i in range(p)) == norm(vec) * (
        3 * sum(c*c for c in cells(shape)) - comb(p, 2))
    return len(vec)


def chains():
    count = Counter()
    for n in range(2, 8):
        for shape in parts(n):
            for h in (1, 2):
                if shape[0] < h:
                    continue
                rest = tuple(a - h for a in shape if a > h)
                for r in (0, 1, 2):
                    if len(rest) < r:
                        continue
                    tail = rest[r:]
                    if len(tail) > 1 and tail[0] != 1:
                        continue
                    count['words'] += signed_chain(shape, h, r)
                    count['chains'] += 1
    return dict(count)


def residual_geometry():
    result = Counter()
    for groups in ((0,), (0, 0), (0, 1, 2), (0, 0, 1, 2), (0, 0, 1, 1, 2)):
        n = len(groups)
        banks = [tuple(i for i, g in enumerate(groups) if g != bank) for bank in range(3)]
        sites = [(bank, i) for bank in range(3) for i in banks[bank]]
        preserved = 0
        total = 0
        for perm in product(*(permutations(idx) for idx in banks)):
            # For each output residual coordinate identify its input.
            src = {(b, i): (b, j) for b in range(3) for i, j in zip(banks[b], perm[b])}
            split = [i for i in range(n) if len({src[b, i][1] for b in range(3)
                                                 if b != groups[i]}) == 2]
            total += 1
            if not split:
                preserved += 1
            else:
                t = split[0]
                u, v = [b for b in range(3) if b != groups[t]]
                a = src[u, t][1]
                b = src[v, t][1]
                assert a != b
                # Add three outside replicas to the coordinates.
                j, k, r = n, n + 1, n + 2
                allsites = sites + [(h, s) for h in range(3) for s in (j, k, r)]
                inv = {y: x for x, y in src.items()}

                def pair_swap(x, l, m, g):
                    bank, pos = x
                    if bank == g or pos not in (l, m):
                        return x
                    return bank, l + m - pos

                def conjugate(x):
                    y = inv.get(x, x)
                    y = pair_swap(pair_swap(y, t, k, groups[t]), t, j, groups[t])
                    return src.get(y, y)

                def replica(x):
                    return pair_swap(x, a, r, groups[a])

                for x in allsites:
                    h, pos = x
                    target = r if h == u else b
                    cyc = {target: k, k: j, j: target}
                    expected = (h, cyc.get(pos, pos)) if h in (u, v) else x
                    assert replica(conjugate(replica(x))) == expected
                result['split_two_stage_conjugations'] += 1
            if groups == (0, 1, 2):
                # Each of three concrete Y symbols gets N copies alternating
                # jointly on the pairs (i,i), i=0,...,N-1. The outside
                # coordinates determine the missing pair at every head site.
                for size in range(2, 9):
                    agree = sum(all(values[i] == values[s] for (_, i), (_, s) in src.items())
                                for values in product(range(size), repeat=3))
                    overlap = Fraction(agree, size**3)
                    assert overlap == 1 if not split else overlap <= Fraction(1, size)
                    result['paired_overlap_samples'] += 1
        assert preserved == prod(factorial(groups.count(i)) for i in range(3))
        assert total == prod(factorial(len(t)) for t in banks)
        result['whole_pair_permutations'] += preserved
    return dict(result)


def parity(seq):
    return (-1)**sum(a > b for a, b in combinations(seq, 2))


def signed_head_checks():
    # A word is a list of slots with one string per bank. Odd strings
    # start with H. Residual coordinates are ordinary D strings here.
    X = (('H0', 'H1', 'E2'), ('H2', 'E1', 'H3'), ('E0', 'H4', 'H5'))
    Y = (('H6', 'D1', 'D2'), ('D0', 'H7', 'D3'), ('D4', 'D5', 'H8'))
    counter = Counter()

    def sign_change(w):
        return parity([(a, i) for i, slot in enumerate(w)
                       for a, x in enumerate(slot) if x.startswith('H')])

    def coefficient(w):
        return parity([x for row in w for x in row if x.startswith('H')])

    for word in (X, Y, X + Y, X[:2] + Y[:2], X[:1] + Y, Y + X[1:]):
        p = len(word)
        for perm in permutations(range(p)):
            new = tuple(word[i] for i in perm)
            odd_slots = [i for i in perm if sum(x.startswith('H') for x in word[i]) % 2]
            slot_sign = parity(odd_slots)
            bank_sign = prod(parity([i for i in perm if word[i][a].startswith('H')])
                             for a in range(3))
            assert sign_change(word) * bank_sign * sign_change(new) == slot_sign
            assert coefficient(new) * slot_sign == coefficient(word)
            counter['diagonal_reorderings'] += 1
        for a in range(3):
            col = [t[a] for t in word]
            for perm in permutations(range(p)):
                new = tuple(tuple(col[perm[i]] if j == a else word[i][j]
                                  for j in range(3)) for i in range(p))
                sign = parity([i for i in perm if col[i].startswith('H')])
                assert (sign_change(new) * coefficient(new) * sign
                        == sign_change(word) * coefficient(word))
                counter['bank_reorderings'] += 1
    return dict(counter)


def rank(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in basis:
                basis[i] = v
                break
            u = basis[i]
            v = [u[i]*x - v[i]*y for x, y in zip(v, u)]
    return len(basis)


def skew_checks():
    counts = Counter()
    for seed in range(96):
        # Three banks of two coordinates each, three possible singles.
        n = 9
        pairs = tuple(combinations(range(3), 2))
        edge = defaultdict(dict)
        matrices = []
        state = seed + 1
        for layer in range(9):
            matrix = [[0]*n for _ in range(n)]
            if layer < 6:
                a, b = pairs[layer % 3]
                support = product((2*a, 2*a + 1), (2*b, 2*b + 1))
            else:
                a = layer - 6
                support = product((2*a, 2*a + 1), (layer,))
            for i, j in support:
                state = (1103515245 * state + 12345) % (2**31)
                x = (state >> 15) % 5 - 2
                if (state >> 9) % 5 < seed % 4:
                    x = 0
                if x:
                    matrix[i][j] = x
                    matrix[j][i] = -x
                    edge[i, j][layer] = x
            matrices.append(matrix)
        gram = [[sum(sum(x*y for x, y in zip(s[i], s[j])) for s in matrices)
                 for j in range(n)] for i in range(n)]
        m = max(sum(map(abs, row)) for row in gram)
        weights = [((seed+13)*(i+1)**2 + (seed ^ i)) % 13 + 1 if i < 6 else 0
                   for i in range(n)]

        @cache
        def pf(t):
            if not t:
                return {(): 1}
            out = Counter()
            for j in range(1, len(t)):
                for label, coeff in edge[t[0], t[j]].items():
                    for mon, x in pf(t[1:j]+t[j+1:]).items():
                        out[tuple(sorted(mon+(label,)))] += (-1)**(j-1) * coeff * x
            return clean(out)

        possible = [set(t) for r in range(0, n+1, 2)
                    for t in combinations(range(n), r) if pf(t)]
        # Evaluate at two specializations and compare literal row ranks
        # with all principal Pfaffian supports at that specialization.
        for point in (list(range(1, 10)), [(-2)**i for i in range(n)]):
            actual = [t for t in possible if sum(x * prod(point[a] for a in mon)
                      for mon, x in pf(tuple(sorted(t))).items())]
            pencil = [[sum(point[a]*matrices[a][i][j] for a in range(n)) for j in range(n)]
                      for i in range(n)]
            order = sorted(range(n), key=lambda i: -weights[i])
            prefix = set()
            greedy = set()
            for i in order:
                prefix.add(i)
                r = rank(pencil[j] for j in prefix)
                if r > len(greedy):
                    greedy.add(i)
                assert r == max(len(prefix & t) for t in actual)
                counts['specialized_ranks'] += 1
            assert greedy in actual
        prefix = set()
        greedy = set()
        for i in sorted(range(n), key=lambda j: -weights[j]):
            prefix.add(i)
            r = max(len(prefix & t) for t in possible)
            if r > len(greedy):
                greedy.add(i)
            assert sum(gram[j][j] for j in prefix) <= 2*m*r
            counts['prefix_inequalities'] += 1
        assert greedy in possible
        assert sum(weights[i]*gram[i][i] for i in range(n)) <= 2*m*sum(weights[i] for i in greedy)
        for mon in pf(tuple(sorted(greedy))):
            assert [i for i in mon if i >= 6] == sorted(i for i in greedy if i >= 6)
        counts['weighted_supports'] += 1
        pf.cache_clear()
    return dict(counts)


def koszul_checks():
    out = {}
    for a in range(1, 4):
        n = 2*a + 1
        idx = list(product(combinations(range(n), a), combinations(range(n), a+1)))
        # Compute the commutator on bidegree (a,a+1), one vector at a time.
        def step(u, v, adj):
            if adj:
                u, v = v, u
            for i in set(v) - set(u):
                one = tuple(sorted(u + (i,)))
                two = tuple(x for x in v if x != i)
                sgn = (-1)**(one.index(i)+v.index(i))
                yield ((two, one) if adj else (one, two)), sgn
        for t in idx:
            res = Counter()
            for adj in (False, True):
                for mid, c in step(*t, adj):
                    for z, b in step(*mid, not adj):
                        res[z] += (-1 if adj else 1) * c * b
            assert clean(res) == {t: 1}
        out[n] = len(idx)
    return out


def valuation_checks():
    count = 0
    for n in range(2, 7):
        perms = list(permutations(range(n)))
        for v in combinations_with_replacement(range(5), n):
            value = max(sum(max(v[i], v[j]) for i, j in enumerate(t)) for t in perms)
            assert value == sum(max(x, y) for x, y in zip(v, v[::-1]))
            assert value == sum(min(n, 2*sum(x >= a for x in v)) for a in range(1, 5))
            count += 1
    for d, b in product(range(3, 9), range(1, 9)):
        assert d * max(b, 0) + d * max(0, b) == 2*d*b > d*b
    return {'pivot_lists': count, 'strict_crossed_examples': 48}


if __name__ == '__main__':
    data = {f.__name__: f() for f in (chains, signed_head_checks, residual_geometry, skew_checks,
                                     koszul_checks, valuation_checks, direct_traces, kronecker_checks, artinian)}
    print(json.dumps(data, sort_keys=True, indent=2))
