"""Exact finite checks for the endpoint and fixed directional budgets. Python 3.10+.

The character, chain, permutation, differential and Pfaffian routines are
adapted from the fixed-ratio verifier at 94b5b798f. This copy is standalone.
"""

import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod, gcd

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
            assert sum(gram[j][j] for j in prefix) <= m*max(0, 2*r - 1)
            if r >= 3:
                assert sum(gram[j][j] for j in prefix) <= m*(2*r - 2)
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



def graph_pencils():
    """All independent-edge pencils on three banks with two coordinates each."""
    counts = Counter()
    histogram = Counter()
    edges = [(i, j) for i, j in combinations(range(6), 2) if i//2 != j//2]
    allmask = 63
    for code in range(1 << len(edges)):
        nbr = [0]*6
        for bit, (i, j) in enumerate(edges):
            if (code >> bit) & 1:
                nbr[i] |= 1 << j
                nbr[j] |= 1 << i
        # Possible principal Pfaffian supports are exactly the subsets
        # with a perfect matching, since every edge is an independent variable.
        possible = [0]
        unions = [0]*64
        pf = [False]*64
        pf[0] = True
        for mask in range(1, 64):
            i = (mask & -mask).bit_length() - 1
            rest = mask ^ (1 << i)
            unions[mask] = nbr[i] | unions[rest]
            hits = rest & nbr[i]
            while hits:
                a = hits & -hits
                if pf[rest ^ a]:
                    pf[mask] = True
                    possible.append(mask)
                    break
                hits ^= a
        basis_size = max(m.bit_count() for m in possible)
        bases = [m for m in possible if m.bit_count() == basis_size]
        assert all(any(m & base == m for base in bases) for m in possible)
        # Match rows to a separate copy of the coordinates. Check minimum
        # cover size independently by trying all row-side subsets.
        chosen = [-1]*6

        def augment(i, seen):
            for j in range(6):
                if (nbr[i] >> j) & 1 and j not in seen:
                    seen.add(j)
                    if chosen[j] < 0 or augment(chosen[j], seen):
                        chosen[j] = i
                        return True
            return False

        match = sum(augment(i, set()) for i in range(6))
        assert match == min(6 - m.bit_count() + unions[m].bit_count() for m in range(64))
        assert match <= max(0, 2*basis_size-1)
        # A half unit of squared weight for every directed match gives
        # a skew tuple with row Gram <= I and trace equal to the cover.
        degrees = [0]*6
        for j, i in enumerate(chosen):
            if i >= 0:
                degrees[i] += 1
                degrees[j] += 1
        assert max(degrees) <= 2 and sum(degrees) == 2*match
        keep = sum(1 << i for i in range(6) if degrees[i])
        assert keep.bit_count() <= 2*match
        assert min(keep.bit_count()-m.bit_count() + (unions[m] & keep).bit_count()
                   for m in range(64) if m & keep == m) == match
        # The independent-set extension and all-prefix inequalities check
        # rank for every order without enumerating all permutations.
        for mask in range(1, 64):
            r = max((mask & m).bit_count() for m in bases)
            assert r == max((mask & m).bit_count() for m in possible)
            mass = sum(degrees[i] for i in range(6) if mask >> i & 1)
            assert mass <= 2*max(0, 2*r - 1)
            if r >= 3:
                assert mass <= 2*(2*r-2)
            if mass > 2*(mask.bit_count()-1):
                k = mask.bit_count()
                assert k <= 2*r-1
                assert r*(2*basis_size-1) >= k*basis_size
                counts['heavy_prefixes'] += 1
            counts['prefixes'] += 1
        if basis_size >= 3:
            assert match <= 2*basis_size-2
        histogram[f'{basis_size}/{match}'] += 1
        counts['graphs'] += 1
    assert histogram['2/3'] > 0 and histogram['4/6'] > 0
    return dict(counts, ordinary_and_compression=dict(histogram))


def simplex(values, p, sigma):
    # Return the optimizer and the value for the smoothed height.
    w = [Fraction(0)]*len(values)
    order = sorted(range(len(values)), key=lambda j: -values[j])
    s = 0
    for k, i in enumerate(order, 1):
        s += values[i]
        t = (s - sigma*p)/k
        if k == len(order) or values[order[k]] <= t:
            break
    for i, v in enumerate(values):
        w[i] = max(Fraction(0), (v-t)/(sigma*p))
    assert sum(w) == 1
    return w, sum(x*y for x, y in zip(values, w)) + sigma*p*(1-sum(x*x for x in w))/2


def rank_blocks():
    # Normal forms with a fixed maximum-rank element [I,0;0,0].
    # The first family is the 3 by 3 alternating space in row echelon
    # coordinates. The second has the compression line D = span(e1).
    def alt(x, y, z):
        return [[x, 0, y], [0, x, z], [-z, y, 0]]
    def compressed(x, y, z):
        return [[x, y, z], [0, x+z, 0], [0, y, 0]]
    def mul(A, B):
        return [[sum(x*y for x, y in zip(row, col)) for col in zip(*B)] for row in A]
    def zero(A):
        return all(not any(row) for row in A)
    counts = Counter()
    for family in (alt, compressed):
        matrices = [family(*t) for t in product(range(-2, 3), repeat=3)]
        assert rank(row for A in matrices for row in A) <= 3
        assert family(1, 0, 0) == [[1, 0, 0], [0, 1, 0], [0, 0, 0]]
        for A in matrices:
            P = [s[:2] for s in A[:2]]
            Q = [s[2:] for s in A[:2]]
            R = [s[:2] for s in A[2:]]
            assert rank(A) <= 2 and zero(mul(R,Q)) and zero(mul(mul(R,P),Q))
            if family is compressed:
                assert zero([[row[i] for i in (0, 2)] for row in A[1:]])
            counts['rank_two_schur_checks'] += 1
        for A in matrices:
            for B in matrices[::11]:
                P = [[A[i][0], A[i][1], 0, 0] for i in (0, 1)]
                P += [[0, 0, B[i][0], B[i][1]] for i in (0, 1)]
                Q = [[A[0][2], 0], [A[1][2], 0], [0, B[0][2]], [0, B[1][2]]]
                R = [A[2][:2]+[0, 0], [0, 0]+B[2][:2]]
                assert zero(mul(R,Q)) and zero(mul(mul(R,P),Q))
                assert rank([p+q for p, q in zip(P, Q)] + [r+[0, 0] for r in R]) <= 4
                counts['rank_four_schur_checks'] += 1
    # Check the induction for all ordinary block rank pairs in range.
    def cap(r):
        return 0 if not r else 2*r - (1 if r < 3 else 2)
    for r in range(1, 101):
        for i in range(r+1):
            for j in range(r+1-i):
                if (r,i,j) == (4,2,2):
                    continue
                assert r+min(cap(i),cap(j)) <= cap(r)
                counts['rank_induction_cases'] += 1
    return dict(counts)


def potential_checks():
    count = Counter()
    for B in (2, 3, 5, 11):
        sigma = Fraction(1, 101*B**2)
        assert Fraction(1, 2*B)-sigma > Fraction(1, 4*B)
        assert 12*B*sigma < Fraction(1, 2*B)
        p = 101*B**2*12
        for v in combinations_with_replacement((0, 2, 5, 8, 14), 4):
            n = [p//B-i for i in v]
            w, x = simplex(n, p, sigma)
            assert n[0] <= x <= n[0]+sigma*p/2
            for drops in product((0, 1), repeat=4):
                b = max(1, sum(drops))
                if b >= B:
                    continue
                new = [a-c for a, c in zip(n, drops)]
                z, y = simplex(new, p-b, sigma)
                assert x-y >= sum(a*c for a, c in zip(z, drops))+sigma*b*(1-sum(a*a for a in z))/2
                assert x-y <= sum(a*c for a, c in zip(w, drops))+sigma*b*(1-sum(a*a for a in w))/2
                count['optimizer_drops'] += 1
    def cost(b, price):
        return Fraction(2*b, 4*b-1)+price*b
    for b in range(1, 101):
        price = Fraction(2, (4*b-1)*(4*b+3))
        c = cost(b, price)
        assert c == cost(b+1, price) == min(cost(j, price) for j in range(1, 201))
        for j in (b, b+1):
            K = Fraction(4*j-1, 2)
            assert (1+price*K)/c == 2-Fraction(1, 2*j)
        for r in range(1, 2*b+1):
            assert Fraction(r, 2*r-1) >= Fraction(2*b, 4*b-1)
            count['integer_rank_costs'] += 1
        count['chords'] += 1
    def strong(b, price):
        return (Fraction(2, 3) if b == 1 else Fraction(b, 2*b-1))+price*b
    price = Fraction(1, 30)
    assert min(strong(j, price) for j in range(1, 201)) == strong(1, price)
    assert strong(1, price) == strong(3, price) == Fraction(7, 10)
    for b in range(3, 101):
        price = Fraction(1, (2*b-1)*(2*b+1))
        c = strong(b, price)
        assert c == strong(b+1, price) == min(strong(j, price) for j in range(1, 201))
        for i in range(21):
            K = 2*b-1+Fraction(i, 10)
            assert (1+price*K)/c <= 2*K/(K+1)
            if i in (0, 20):
                assert (1+price*K)/c == 2*K/(K+1)
            count['stronger_envelope_checks'] += 1
        for r in range(1, 2*b+1):
            bound = 2*r-1 if r <= 2 else 2*r-2
            assert Fraction(r, bound) >= Fraction(b, 2*b-1)
    for K in (Fraction(i, 8) for i in range(1, 401)):
        price = 1/(2*K*K)
        smooth = (1+1/(2*K))**2/2
        assert (1+price*K)/smooth == 4*K/(2*K+1) < 2
        for b in range(1, 51):
            assert cost(b, price)-smooth == (4*b-1-2*K)**2/(8*K*K*(4*b-1))
            count['rational_price_checks'] += 1
    return dict(count)


def transfer_checks():
    counts = Counter()
    # Check the two regimes in the rank-price lower bound rationally.
    for i in range(1, 32):
        c0 = Fraction(i, 16)
        c = (c0+2)/2
        for R in range(1, 32):
            price = (2-c0)/(c0*R)
            K = (c-c0)*R/(2-c0)
            assert K == Fraction(R, 2) and (1+price*K)*c0 == c
            for r in range(1, 33):
                lower = (1/c0 if r < R else Fraction(1, 2)) + price*((r+1)//2)
                assert lower >= 1/c0
                counts['price_cases'] += 1
    # Derivative of (1/2) times the squared Frobenius norm along
    # g(u) = I-uH, checked for non-diagonal block generators H.
    def transpose(a):
        return list(zip(*a))
    def mul(a,b):
        return [[sum(x*y for x,y in zip(row,col)) for col in transpose(b)] for row in a]
    def dot(a,b):
        return sum(x*y for row,col in zip(a,b) for x,y in zip(row,col))
    for num in range(1, 33):
        mats = []
        for a,b in combinations(range(3), 2):
            s = [[0]*6 for _ in range(6)]
            for i,j in product(range(2*a,2*a+2),range(2*b,2*b+2)):
                s[i][j] = ((num+i)*(num+3*j)+a) % 9 - 4
                s[j][i] = -s[i][j]
            mats.append(s)
        gram = [[sum(sum(x*y for x,y in zip(s[i],s[j])) for s in mats)
                 for j in range(6)] for i in range(6)]
        assert all(not gram[i][j] for i,j in product(range(6),repeat=2) if i//2 != j//2)
        for bank in range(3):
            for k in (-2,-1,0,1,2):
                v = [0]*6
                v[2*bank:2*bank+2] = [1,k]
                h = [[x*y for x in v] for y in v]
                change = -sum(dot(s,mul(h,s))+dot(s,mul(s,h)) for s in mats)
                assert change == -2*dot(gram,h)
                counts['congruence_derivatives'] += 1
    return dict(counts)


def wedge_pencils():
    out = {}
    for a in range(1, 6):
        dim = 2*a+1
        rows = list(combinations(range(dim), a+1))
        cols = list(combinations(range(dim), a))
        deg_in = Counter()
        deg_out = Counter()
        slices = Counter()
        for I in cols:
            for j in set(range(dim))-set(I):
                J = tuple(sorted(I+(j,)))
                deg_in[I] += 1
                deg_out[J] += 1
                slices[j] += 1
        assert set(deg_in.values()) == set(deg_out.values()) == {a+1}
        assert len(deg_in) == len(deg_out) == len(rows) == len(cols)
        assert set(slices.values()) == {comb(2*a, a)}
        assert Fraction(len(cols), slices[0]) == 2-Fraction(1, a+1)
        out[dim] = [slices[0], len(cols)]
    return out


def signed_products():
    # Literal projections on small input powers in bank coordinates.
    # A single triangle and the 3 by 3 alternating slice space on two banks.
    counts = Counter()
    tri = [(('E0', 'H1', 'H2'), 1), (('H0', 'E1', 'H2'), 1), (('H0', 'H1', 'E2'), 1)]
    alt = [(('H'+str(i), 'H'+str(j), 'E'+str(k)), parity((i,j,k)))
           for i, j, k in permutations(range(3))]
    for letters, a in ((tri, 1), (alt, 2)):
        for p in (a, a+1, a+2):
            v = {}
            for symbols in product(letters, repeat=p):
                slots, coeffs = zip(*symbols)
                order = [(j, i) for i, s in enumerate(slots)
                         for j, item in enumerate(s) if item.startswith('H')]
                v[tuple(zip(*slots))] = parity(order)*prod(coeffs)
            assert norm(v) == len(letters)**p
            for b in range(1, min(p, a+1)+1):
                z = v
                for bank in range(3):
                    nxt = Counter()
                    for word, c in z.items():
                        w = word[bank]
                        odd = {x for x in w if x.startswith('H')}
                        for perm in permutations(range(b)):
                            u, sign = reorder(w, perm+tuple(range(b,p)), odd)
                            nxt[word[:bank]+(u,)+word[bank+1:]] += c*sign
                    z = clean(nxt)
                assert bool(z) == (b <= a)
                counts['head_projections'] += 1
            counts['product_words'] += len(v)
    return dict(counts)


def product_moments():
    # Compare successive-star powers in the signed product model with
    # the complete content spectra obtained by central projections.
    checks = Counter()
    for even, odd in [((1,), (2,)), ((1, 1, 1), ()), ((), (1, 1, 1)), ((2, 1), (3, 1))]:
        total = sum(even)+sum(odd)
        def moment(s):
            return sum(x**s for x in even) + (-1)**(s-1)*sum(y**s for y in odd)
        def trace(mu):
            return prod(moment(l) for l in mu)
        for p in range(1, 10):
            mass = {}
            for shape in parts(p):
                m = sum(q*z*trace(mu) for q, z, mu in zip(charrow(shape), sizes(p), parts(p)))
                u, rem = divmod(dimension(shape)*m, factorial(p))
                assert u >= 0 and not rem
                mass[shape] = u
            assert sum(mass.values()) == total**p
            star = {tuple(range(p)): 1}
            for s in range(1, 5):
                nxt = Counter()
                for perm, coeff in star.items():
                    for i in range(p-1):
                        a = list(perm)
                        a[i], a[-1] = a[-1], a[i]
                        nxt[tuple(a)] += coeff
                star = nxt
                z = sum(coeff*trace(cycle_type(perm)) for perm, coeff in star.items())
                turning = 0
                for shape, u in mass.items():
                    for i, size in enumerate(shape):
                        if i+1 == len(shape) or size > shape[i+1]:
                            rest = tuple(x for x in shape[:i]+(size-1,)+shape[i+1:] if x)
                            turning += Fraction(u*dimension(rest)*(size-i-1)**s, dimension(shape))
                assert z == turning
                distinct = prod(max(0, p-1-i) for i in range(s))
                leading = distinct*moment(s+1)*total**(p-s-1) if distinct else 0
                assert abs(z-leading) <= ((p-1)**s-distinct)*total**p
                checks['star_trace_comparisons'] += 1
            checks['spectral_distributions'] += 1
    return dict(checks)


def sparse_rank(rows):
    basis = {}
    for row in rows:
        x = dict(row)
        while x:
            col = min(x)
            if col not in basis:
                basis[col] = x
                break
            v = basis[col]
            a, b = v[col], x[col]
            x = {k: a*x.get(k, 0)-b*v.get(k, 0) for k in x.keys() | v.keys()}
            x = clean(x)
            if x:
                h = reduce(gcd, x.values(), 0)
                if h > 1:
                    x = {k: z//h for k, z in x.items()}
    return len(basis)


def quotient_dimension(d, b, p):
    n = d**3
    ambient = comb(n+p-1, p)
    if p < b:
        return ambient
    entries = list(product(range(d), repeat=3))
    # Coefficients in the pure vector's variables give all generators.
    gens = defaultdict(dict)
    for m in combinations_with_replacement(range(n), b):
        margins = tuple(tuple(sorted(entries[i][j] for i in m)) for j in range(3))
        gens[margins][m] = factorial(b)//prod(factorial(s) for s in Counter(m).values())
    assert len(gens) == comb(d+b-1, b)**3
    def rows():
        for tail in combinations_with_replacement(range(n), p-b):
            for gen in gens.values():
                yield {tuple(sorted(m+tail)): v for m, v in gen.items()}
    return ambient - sparse_rank(rows())


def pair_dimension(d, p):
    if p < 2:
        return (d**3)**p
    def schur(l):
        x = Fraction(dimension(l)*prod(d+c for c in cells(l)), factorial(p))
        assert x.denominator == 1
        return int(x)
    shapes = [l for l in parts(p) if len(l) <= d]
    answer = 0
    for triple in product(shapes, repeat=3):
        value = comb(p, 2)+sum(sum(cells(l)) for l in triple)
        mult = kron(*triple)
        assert not mult or value >= 0
        if not value:
            answer += mult*prod(schur(l) for l in triple)
    return answer


def ideal_checks():
    values = {}
    for d, a, end in ((2, 1, 3), (2, 2, 5), (3, 1, 4)):
        dims = [quotient_dimension(d, a+1, p) for p in range(end+1)]
        if a == 1:
            assert dims == [pair_dimension(d, p) for p in range(end+1)]
        if d == 2:
            assert dims[2*a] and not dims[2*a+1]
        if d == 3:
            assert dims[-1] > 0
            assert all(pair_dimension(d, p) == 0 for p in range(5, 3*d-1))
        values[f'd{d}_J{a+1}'] = dims
    return values


def rank_mod(rows, prime):
    basis = {}
    for row in rows:
        row = [x % prime for x in row]
        for j in range(len(row)):
            x = row[j]
            if not x:
                continue
            if j not in basis:
                inverse = pow(x, -1, prime)
                basis[j] = [v*inverse % prime for v in row[j:]]
                break
            row[j:] = [(a - x*y) % prime for a, y in zip(row[j:], basis[j])]
    return len(basis)


def apolar_checks():
    # Ordinary point ideals with maximal Hilbert values. A nonzero minor
    # modulo the prime certifies the same rank for the integer lifts.
    q = 2**31 - 1
    assert all(q % k for k in range(2, 46341))
    out = {}
    for d, r in ((3, 5), (4, 7)):
        pts = [[pow(7, i*5**j, q) for j in range(3*d)] for i in range(r)]
        # Verify distinctness projectively in each factor.
        for a in range(3):
            assert len({x[a*d+1]*pow(x[a*d], -1, q) % q for x in pts}) == r
        tables = {}
        count = Counter()
        for degree in range(5):
            for u in product(range(degree+1), repeat=3):
                if sum(u) != degree:
                    continue
                groups = [combinations_with_replacement(range(k*d, (k+1)*d), u[k])
                          for k in range(3)]
                mons = [x+y+z for x, y, z in product(*groups)]
                table = {m: tuple(prod(pt[j] for j in m) % q for pt in pts) for m in mons}
                assert len(table) == prod(comb(d+h-1, h) for h in u)
                assert rank_mod(table.values(), q) == min(r, len(mons))
                tables[u] = table
                count['hilbert_values'] += 1
                for k, h in enumerate(u):
                    if h == 0:
                        continue
                    v = tuple(z-int(i == k) for i, z in enumerate(u))
                    for j in range(k*d, k*d+d):
                        for m, entries in tables[v].items():
                            dest = tuple(sorted(m+(j,)))
                            assert table[dest] == tuple(t*pt[j] % q for t, pt in zip(entries, pts))
                            count['multiplications'] += 1
        xyz = tables[1, 1, 1]
        tensor = {m: sum((i+1)*v for i, v in enumerate(vals)) % q for m, vals in xyz.items()}
        for s in product((0, 1), repeat=3):
            v = tuple(1-i for i in s)
            for tail, factors in tables[v].items():
                for m, entries in tables[s].items():
                    assert tensor[tuple(sorted(tail+m))] == sum((i+1)*f*x for i, (f, x)
                                                        in enumerate(zip(factors, entries))) % q
                    count['apolar_pairings'] += 1
        out[str(d)] = dict(count)
    assert strassen(3) == 9
    out['full_differential_ranks'] = {d: [filling_check(d), d**3] for d in range(2, 7)}
    return out


if __name__ == '__main__':
    tests = (graph_pencils, rank_blocks, potential_checks, transfer_checks, wedge_pencils, signed_products,
             product_moments, ideal_checks, apolar_checks, chains, signed_head_checks,
             residual_geometry, skew_checks, koszul_checks)
    print(json.dumps({f.__name__: f() for f in tests}, sort_keys=True, indent=2))

