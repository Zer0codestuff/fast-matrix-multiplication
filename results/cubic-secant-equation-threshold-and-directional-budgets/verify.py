#!/usr/bin/env python3
"""Exact finite checks for the cubic secant draft. No random state or packages."""

import sys

if sys.flags.optimize or not __debug__:
    raise RuntimeError("Run with assertions enabled, without -O or -OO")

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from math import comb, factorial, prod

if sys.version_info < (3, 10):
    raise RuntimeError("Python 3.10+ required")

counts = Counter()
formats = ((3,), (2, 1), (1, 1, 1))
report = {}


def sign(seq):
    return (-1) ** sum(a > b for i, a in enumerate(seq) for b in seq[i+1:])


def permute(p, q):
    """Apply q first, with permutations specified by images."""
    return tuple(p[i] for i in q)


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def cycle_type(p):
    seen = set()
    parts = []
    for i in range(len(p)):
        if i not in seen:
            k = 0
            while i not in seen:
                seen.add(i)
                k += 1
                i = p[i]
            parts.append(k)
    return tuple(sorted(parts, reverse=True))


def parts(n, cap=None):
    if not n:
        yield ()
    else:
        for i in range(min(n, cap or n), 0, -1):
            for rest in parts(n-i, i):
                yield (i,) + rest


def cells(shape):
    return {(i, j) for i, row in enumerate(shape) for j in range(row)}


@lru_cache(None)
def char(shape, cycles):
    """Murnaghan-Nakayama on literal skew diagrams."""
    if not cycles:
        return int(not shape)
    boxes = cells(shape)
    value = 0
    for inner in parts(sum(shape)-cycles[0]):
        cut = cells(inner)
        if not cut <= boxes:
            continue
        band = boxes-cut
        if any({(i+1, j), (i, j+1), (i+1, j+1)} <= band for i, j in band):
            continue
        seen = {min(band)}
        for _ in range(len(band)):
            seen |= band & {(i+a, j+b) for i, j in seen
                            for a, b in ((1, 0), (0, 1), (-1, 0), (0, -1))}
        if seen == band:
            value += (-1)**(len({i for i, _ in band})-1) * char(inner, cycles[1:])
    return value


def hook(shape, d=None):
    factors = []
    for i, j in cells(shape):
        factors.append(shape[i]-j+sum(row > j for row in shape[i+1:]))
    top = factorial(sum(shape)) if d is None else prod(d+j-i for i, j in cells(shape))
    assert top % prod(factors) == 0
    return top // prod(factors)


@lru_cache(None)
def wreath(u, p):
    local = list(permutations(range(u)))
    return tuple(tuple(u*outer[i]+inner[i][j] for i in range(p) for j in range(u))
                 for outer in permutations(range(p)) for inner in product(local, repeat=p))


def character_checks():
    for n in range(1, 10):
        shapes = list(parts(n))
        sizes = {c: factorial(n)//prod(j**k*factorial(k) for j, k in Counter(c).items())
                 for c in shapes}
        assert sum(sizes.values()) == factorial(n)
        if n <= 6:
            assert Counter(cycle_type(p) for p in permutations(range(n))) == sizes
        for a in shapes:
            assert char(a, (1,)*n) == hook(a)
            if n > 1:
                assert (comb(n, 2)*char(a, (2,) + (1,)*(n-2))
                        == hook(a)*sum(j-i for i, j in cells(a)))
            for b in shapes:
                assert sum(v*char(a, c)*char(b, c) for c, v in sizes.items()) == (
                    factorial(n) if a == b else 0)
                counts["character_orthogonality"] += 1
    table = {}
    for fmt in formats:
        for p in range(1, 4):
            group = Counter()
            local = [list(permutations(range(u))) for u in fmt]
            for outer in permutations(range(p)):
                for inner in product(*(product(lst, repeat=p) for lst in local)):
                    group[tuple(cycle_type(tuple(u*outer[i]+word[i][j]
                                                 for i in range(p) for j in range(u)))
                                for u, word in zip(fmt, inner))] += 1
            order = factorial(p)*prod(factorial(u)**p for u in fmt)
            assert sum(group.values()) == order
            dims = Counter()
            support = []
            for shapes in product(*(parts(u*p) for u in fmt)):
                numerator = sum(mult*prod(char(shape, c) for shape, c in zip(shapes, ct))
                                for ct, mult in group.items())
                assert numerator >= 0 and numerator % order == 0
                multiplicity = numerator//order
                if multiplicity:
                    support.append([shapes, multiplicity])
                for d in (1, 2, 3, 4):
                    dims[d] += multiplicity*prod(hook(shape, d) for shape in shapes)
                counts["wreath_character_averages"] += 1
            for d, v in dims.items():
                ambient = prod(comb(d+u-1, u) for u in fmt)
                assert v == comb(ambient+p-1, p)
                counts["polarization_dimension"] += 1
            if fmt == (3,):
                table[str(p)] = support
    assert {sh[0] for sh, mult in table["3"] if mult == 1} == {
        (9,), (7, 2), (6, 3), (5, 2, 2), (4, 4, 1)}
    report["cubic_waring_character_support"] = table


def move(word, p):
    """Negative letters are odd. Positions are mapped to their images."""
    new = [None]*len(word)
    for i, j in enumerate(p):
        new[j] = word[i]
    return tuple(new), sign([p[i] for i, x in enumerate(word) if x < 0])


def add(out, word, p, coeff):
    new, parity = move(word, p)
    out[new] += coeff*parity


def nz(v):
    return {i: x for i, x in v.items() if x}


def norm(v):
    return sum(x*x for x in v.values())


def swap(n, i, j):
    p = list(range(n))
    p[i], p[j] = j, i
    return tuple(p)


def signed_chains():
    """Successive central embeddings along whole-column, whole-row chains."""
    for n in (3, 4, 6):
        all_perms = {z: [(p, cycle_type(p)) for p in permutations(range(z))]
                     for z in range(n+1)}
        for shape in parts(n):
            for h in range(1, shape[0]+1):
                diagram = shape
                steps = []
                for i in range(h):
                    steps.append((diagram, -i-1, len(diagram)))
                    diagram = tuple(v-1 for v in diagram if v > 1)
                while diagram:
                    steps.append((diagram, len(steps)+1, diagram[0]))
                    diagram = diagram[1:]
                v = {(): 1}
                for parent, letter, k in reversed(steps):
                    out = Counter()
                    for tail, x in v.items():
                        w = (letter,)*k + tail
                        for perm, cyc in all_perms[len(w)]:
                            coeff = char(parent, cyc)
                            if coeff:
                                add(out, w, perm, x*coeff)
                    v = nz(out)
                    assert v
                for a, (_, left, _) in enumerate(steps):
                    for _, right, size in steps[a+1:]:
                        cross = Counter()
                        for w, x in v.items():
                            for i in range(n):
                                for j in range(i):
                                    if {w[i], w[j]} == {left, right}:
                                        add(cross, w, swap(n, i, j), x)
                        assert nz(cross) == {w: (1 if left < 0 else -1)*size*x
                                             for w, x in v.items()}
                        counts["class_interaction"] += 1
                for u in (1, 2, 3):
                    if n % u:
                        continue
                    out = Counter()
                    for w, x in v.items():
                        for perm in wreath(u, n//u):
                            add(out, w, perm, x)
                    inv = nz(out)
                    if not inv:
                        continue
                    size = norm(inv)
                    for t in range(n):
                        whole = Counter()
                        outgoing = defaultdict(Counter)
                        for w, x in inv.items():
                            for j in range(n):
                                if j == t:
                                    continue
                                perm = swap(n, t, j)
                                add(whole, w, perm, x)
                                if w[j] != w[t]:
                                    add(outgoing[w[t]], w, perm, x)
                        assert n*norm(whole) == (3*sum((j-i)**2 for i, j in cells(shape))
                                                 - comb(n, 2))*size
                        counts["star_square"] += 1
                        for a, (_, letter, k) in enumerate(steps):
                            eps = -1 if letter < 0 else 1
                            c = sum((1 if l < 0 else -1)*k for _, l, _ in steps[:a])
                            c -= eps*sum(length for _, _, length in steps[a+1:])
                            assert n*norm(outgoing[letter]) == (
                                k*(n-k)+eps*(k-1)*c)*size
                            counts["outgoing_swap"] += 1
    assert counts["outgoing_swap"] > 0


def coset_checks():
    for k in range(1, 7):
        for fmt in parts(k):
            for b in range(1, 6):
                ways = Counter({0: 1})
                for u in fmt:
                    old = ways
                    ways = Counter()
                    for j in range(u+1):
                        for h, amount in old.items():
                            ways[h+j] += amount*comb(u, j)*comb(b*u, j)
                    if u*(b+1) <= 11:
                        images = set()
                        new = tuple(range(b*u, (b+1)*u))
                        for j in range(u+1):
                            for left in combinations(range(b*u), j):
                                for right in combinations(new, j):
                                    p = tuple(range((b+1)*u))
                                    for x, y in zip(left, right):
                                        p = permute(swap(len(p), x, y), p)
                                    image = tuple(sorted(p[x] for x in new))
                                    assert image not in images
                                    images.add(image)
                        assert images == set(combinations(range((b+1)*u), u))
                        counts["literal_coset_systems"] += 1
                assert sum(ways.values()) == prod(comb((b+1)*u, u) for u in fmt)
                assert ways[0] == 1
                for j, v in ways.items():
                    assert v <= comb(k, j)*comb(k*b, j)
                    counts["coset_coefficients"] += 1
    for k in range(3, 11):
        m, s = k//2, (k+1)//2
        constant = 2*(1+(1+k)**k)
        for d in range(1, 31):
            for b in range(1, d+1):
                total = b+sum(comb(k, j)*comb(k*b, j)*d**min(j, k-j)
                              for j in range(1, k+1))
                assert 2*total <= constant*d**m*b**s
                counts["general_growth_bounds"] += 1


def color_perms(colors):
    groups = [tuple(i for i, c in enumerate(colors) if c == col)
              for col in sorted(set(colors))]
    for local in product(*(permutations(group) for group in groups)):
        p = list(range(len(colors)))
        for group, order in zip(groups, local):
            for i, j in zip(group, order):
                p[i] = j
        yield tuple(p)


def internal_checks():
    for fmt in formats:
        cols = tuple(c for c, k in enumerate(fmt) for _ in range(k))
        internal = list(color_perms(cols))
        for odd_pos in combinations(range(3), 2):
            order = {j: i+1 for i, j in enumerate(odd_pos)}
            raw = tuple(-order[i] if i in order else 1 for i in range(3))
            orbit = Counter()
            for p in internal:
                add(orbit, raw, p, 1)
            assert len(orbit) == prod(map(factorial, fmt))
            assert all(x == sign([-i for i in w if i < 0]) for w, x in orbit.items())
            for i, pos in enumerate(odd_pos):
                other = odd_pos[1-i]
                changed = Counter()
                for w, x in orbit.items():
                    changed[tuple(-3 if a == -i-1 else a for a in w)] += x
                # Move the new letter after its same-color partner in canonical order.
                new = list(raw)
                new[pos] = -3
                parity = 1
                if cols[pos] == cols[other] and pos < other:
                    new[pos], new[other] = new[other], new[pos]
                    parity = -1
                target = Counter()
                for p in internal:
                    add(target, new, p, parity)
                assert nz(changed) == nz(target)
                counts["oriented_marginal"] += 1
        for c, u in enumerate(fmt):
            raw = [100]*3
            raw[cols.index(c)] = -1
            orbit = {move(raw, p) for p in internal}
            assert len(orbit) == u and all(parity == 1 for _, parity in orbit)
            counts["single_odd_placements"] += 1
        for mask in range(64):
            word = tuple(-(i+1) if mask & (1 << i) else i+1 for i in range(6))
            color = cols*2
            idx = sorted(range(6), key=lambda i: color[i])
            change = inverse(tuple(idx))
            switch = (3, 4, 5, 0, 1, 2)
            v, s = move(word, switch)
            assert s == (-1)**(sum(i < 0 for i in word[:3])*sum(i < 0 for i in word[3:]))
            cword, s1 = move(word, change)
            switched, s2 = move(cword, permute(change, permute(switch, tuple(idx))))
            actual, s3 = move(switched, idx)
            assert actual == v and s1*s2*s3 == s
            # Every color-preserving exchange cancels the exterior sorting sign.
            for i, j in combinations(range(6), 2):
                if color[i] != color[j]:
                    continue
                new, s = move(word, swap(6, i, j))
                assert s*sign([-x for x in new if x < 0]) == 1
                counts["slot_color_sign"] += 1


def pair_checks():
    for fmt in formats:
        slot = tuple(c for c, u in enumerate(fmt) for _ in range(u))
        for ell in (1, 2, 3):
            for species in product(range(len(fmt)), repeat=ell):
                pairs = []
                for c in species:
                    word = list(slot)
                    word.remove(c)
                    pairs.append(tuple(word))
                colors = sum(pairs, ())
                intact = total = 0
                for p in color_perms(colors):
                    total += 1
                    incoming = inverse(p)
                    split = [i for i in range(ell) if incoming[2*i]//2 != incoming[2*i+1]//2]
                    # Number of free labels in the overlap of normalized diagonal pairs.
                    adj = [set() for _ in colors]
                    for i in range(ell):
                        for x, y in ((2*i, 2*i+1), (p[2*i], p[2*i+1])):
                            adj[x].add(y)
                            adj[y].add(x)
                    left = set(range(len(colors)))
                    components = 0
                    while left:
                        component = {min(left)}
                        for _ in colors:
                            component |= set().union(*(adj[s] for s in component))
                        left -= component
                        components += 1
                    assert (components == ell) == (not split)
                    if not split:
                        intact += 1
                        perm = tuple(incoming[2*i]//2 for i in range(ell))
                        assert tuple(species[j] for j in perm) == species
                        assert sign(perm)*sign(inverse(perm)) == 1
                        continue
                    t = split[0]
                    a = incoming[2*t]//2
                    h = 2*ell
                    full = colors + pairs[t]*2 + pairs[a]
                    n = len(full)
                    big = p + tuple(range(h, n))
                    def pair_swap(i, j):
                        return permute(swap(n, i, j), swap(n, i+1, j+1))
                    left_cycle = permute(pair_swap(2*t, h), pair_swap(2*t, h+2))
                    rotated = permute(inverse(big), permute(left_cycle, big))
                    conj = pair_swap(2*a, h+4)
                    after = permute(conj, permute(rotated, conj))
                    assert all(full[i] == full[after[i]] for i in range(n))
                    r = h+4+incoming[2*t] % 2
                    other = incoming[2*t+1]
                    # First cycle moves r to the second outside copy, then to the first.
                    expected = permute(permute(swap(n, h, h+2), swap(n, r, h)),
                                       permute(swap(n, h+1, h+3), swap(n, other, h+1)))
                    assert after == expected
                    counts["split_pair_conjugation"] += 1
                    if len(set(colors)) == 1:
                        counts["same_color_split"] += 1
                assert intact == prod(factorial(k) for k in Counter(species).values()) * (
                    2**sum(a == b for a, b in pairs))
                assert total == prod(factorial(k) for k in Counter(colors).values())
                counts["pair_projection_ratios"] += 1


def rank(rows, prime=1009):
    """Sparse modular elimination. Only full-rank lower certificates use reduction."""
    pivots = {}
    for row in rows:
        v = {i: x % prime for i, x in row.items() if x % prime}
        while v:
            c = min(v)
            if c not in pivots:
                inv = pow(v[c], -1, prime)
                pivots[c] = {i: x*inv % prime for i, x in v.items()}
                break
            factor = v[c]
            for i, x in pivots[c].items():
                a = (v.get(i, 0)-factor*x) % prime
                if a:
                    v[i] = a
                else:
                    v.pop(i, None)
    return len(pivots)


def pf_polynomial(axes, edges):
    """Expand a polynomial Pfaffian recursively along its first row."""
    if not axes:
        return {(): 1}
    out = Counter()
    for pos, j in enumerate(axes[1:], 1):
        choices = edges.get((axes[0], j), {})
        if not choices:
            continue
        rest = pf_polynomial(tuple(i for i in axes[1:] if i != j), edges)
        for label, x in choices.items():
            for term, y in rest.items():
                out[tuple(sorted(term+(label,)))] += (-1)**(pos+1)*x*y
    return nz(out)


def wedge_expansion(n, even, singles):
    """Independent expansion directly with exterior pairs and single factors."""
    powers = {((), ()): 1}
    answer = {}
    for k in range(n//2+1):
        for r in range(len(singles)+1):
            for chosen in combinations(range(len(singles)), r):
                v = powers
                for idx in chosen:
                    extra = Counter()
                    for (word, term), x in v.items():
                        for j, y in singles[idx].items():
                            if j not in word:
                                ext = word+(j,)
                                extra[tuple(sorted(ext)), term] += x*y*sign(ext)
                    v = nz(extra)
                for (word, term), x in v.items():
                    assert x % factorial(k) == 0
                    answer[word+tuple(n+i for i in chosen), term+tuple(len(even)+i for i in chosen)] = (
                        x//factorial(k)*(-1)**comb(r, 2))
        step = Counter()
        for (word, term), x in powers.items():
            for label, tensor in enumerate(even):
                for ij, y in tensor.items():
                    if not set(word).intersection(ij):
                        ext = word+ij
                        step[tuple(sorted(ext)), tuple(sorted(term+(label,)))] += x*y*sign(ext)
        powers = nz(step)
    return answer


def pencil_checks():
    for seed in range(1, 33):
        n = 3+seed % 4
        even = []
        for l in range(3):
            even.append(nz({(i, j): ((i+1)*(j+3)*(seed+l)+l+seed) % 5-2
                            for i, j in combinations(range(n), 2) if (i+j+l+seed)%3}))
        singles = [nz({j: ((seed+2*l)*(j+1)+l)%3-1 for j in range(n)})
                   for l in range(seed % 3)]
        edges = defaultdict(dict)
        for l, tensor in enumerate(even):
            for pair, y in tensor.items():
                edges[pair][l] = y
        for l, single in enumerate(singles):
            for i, y in single.items():
                edges[i, n+l][len(even)+l] = y
        total = n+len(singles)
        polys = {}
        for b in range(0, total+1, 2):
            for J in combinations(range(total), b):
                for monomial, value in pf_polynomial(J, edges).items():
                    polys[J, monomial] = value
                counts["symbolic_principal_pfaffians"] += 1
        assert polys == wedge_expansion(n, even, singles)
        mx = max(len(J) for J, _ in polys)
        bases = sorted({J for J, _ in polys if len(J) == mx})
        # Lexicographically first maximum basis is the greedy basis.
        greedy = bases[0]
        gram = [[0]*total for _ in range(total)]
        slices = []
        for l in range(len(even)+len(singles)):
            matrix = [[0]*total for _ in range(total)]
            for (i, j), terms in edges.items():
                matrix[i][j] = terms.get(l, 0)
                matrix[j][i] = -matrix[i][j]
            slices.append(matrix)
            for i, j in product(range(total), repeat=2):
                gram[i][j] += sum(a*b for a, b in zip(matrix[i], matrix[j]))
        bound = max(sum(map(abs, row)) for row in gram)
        attained = [0]*total
        for z in range(1, 18):
            coeff = [pow(z+3, 7**i, 1009) for i in range(len(slices))]
            rows = [{j: sum(t[i][j]*x for t, x in zip(slices, coeff))
                     for j in range(total)} for i in range(total)]
            for i in range(1, total+1):
                attained[i-1] = max(attained[i-1], rank(rows[:i]))
                counts["prefix_specializations"] += 1
        for i in range(1, total+1):
            r = max(sum(v < i for v in J) for J in bases)
            assert attained[i-1] == r == sum(v < i for v in greedy)
            assert sum(gram[j][j] for j in range(i)) <= bound*compression_bound(r)
            counts["strict_prefix_checks"] += 1
        if gram[0][0]:
            weights = list(range(n, 0, -1)) + [0]*len(singles)
            assert sum(w*gram[i][i] for i, w in enumerate(weights)) <= (
                bound*sum(weights[i] for i in greedy)/block_cost(mx//2))
            counts["weighted_rank_checks"] += 1


def transpose(entries):
    return {(j, i): v for (i, j), v in entries.items()}


def multiply(a, b):
    index = defaultdict(list)
    for (i, j), v in b.items():
        index[i].append((j, v))
    out = Counter()
    for (i, k), x in a.items():
        for j, y in index[k]:
            out[i, j] += x*y
    return nz(out)


def full_rank(entries, n):
    rows = [{} for _ in range(n)]
    for (i, j), x in entries.items():
        assert 0 <= i < n and 0 <= j < n
        rows[i][j] = x
    assert rank(rows) == n
    counts["full_rank_mod_1009"] += 1


def koszul_checks():
    dims = []
    for a in range(1, 4):
        u = 2*a+1
        low = list(combinations(range(u), a))
        high = list(combinations(range(u), a+1))
        M = comb(u, a)
        assert len(low) == len(high) == M
        creation = []
        dual = []
        for i in range(u):
            e, t = {}, {}
            for j, w in enumerate(low):
                if i not in w:
                    word = (i,)+w
                    e[high.index(tuple(sorted(word))), j] = sign(word)
                    other = tuple(k for k in range(u) if k not in word)
                    t[low.index(other), j] = sign(other+word)
            assert len(e) == comb(2*a, a)
            assert transpose(t) == {ij: ((-1)**a)*v for ij, v in t.items()}
            creation.append(e)
            dual.append(t)
            counts["wedge_transpose_sign"] += 1

        def build(ts, dim):
            out = Counter()
            for e, t in zip(creation, ts):
                for (i, j), x in e.items():
                    for (r, s), y in t.items():
                        out[i*dim+r, j*dim+s] += x*y
            return nz(out)

        contraction = list(map(transpose, creation))
        mat = build(contraction, M)
        full_rank(mat, M*M)
        full_rank(build(creation, M), M*M)
        # Compare L*L with LL* on bidegree (a,a+1), using the lower neighbor.
        prior = Counter()
        for j, (left, right) in enumerate(product(combinations(range(u), a-1),
                                                  combinations(range(u), a+2))):
            for i in set(right)-set(left):
                new = (i,)+left
                old = tuple(x for x in right if x != i)
                r = low.index(tuple(sorted(new)))*M + high.index(old)
                prior[r, j] += sign(new)*(-1)**right.index(i)
        diff = Counter(multiply(transpose(mat), mat))
        diff.subtract(multiply(prior, transpose(prior)))
        assert nz(diff) == {(i, i): 1 for i in range(M*M)}
        counts["commutator_dimensions"] += M*M
        slices = []
        for t in contraction:
            slices.append({**{(i, M+j): x for (i, j), x in t.items()},
                           **{(M+j, i): x for (i, j), x in t.items()}})
        for t in slices:
            assert t == transpose(t)
        full_rank(build(slices, 2*M), 2*M*M)
        dims.append([a, M, comb(2*a, a), 2*M*M])
        if a == 1:
            symmetric_lifts(build, slices, 2*M)
        for coeff in product((-1, 0, 1), repeat=u):
            if not any(coeff):
                continue
            rows = [Counter() for _ in low]
            for z, e in zip(coeff, creation):
                for (i, j), x in e.items():
                    rows[i][j] += z*x
            assert rank(rows) == comb(2*a, a)
            counts["pure_wedge_ranks"] += 1
    report["koszul_exterior_degree_size_pure_rank_full_order"] = dims


def symmetric_lifts(build, slices, width):
    """Fill all kept multiset entries, checking symmetry and collisions."""
    dims = []
    for m, g in ((1, 4), (2, 4), (3, 3)):
        words = [tuple(z*width+i for z, i in zip(groups, indices))
                 for groups in combinations(range(g), m)
                 for indices in product(range(width), repeat=m)]
        N = comb(g, m)*width**m
        assert N == len(words)
        lifted = []
        for t in slices:
            entries = {}
            matrix = {}
            for i, left in enumerate(words):
                for j, right in enumerate(words):
                    key = tuple(sorted(left+right))
                    matching = all(a//width == b//width for a, b in zip(left, right))
                    expected = (t.get((left[0]%width, right[0]%width), 0)
                                if matching and left[1:] == right[1:] else 0)
                    assert entries.setdefault(key, expected) == expected
                    if expected:
                        matrix[i, j] = expected
                    counts["symmetric_slice_entries"] += 1
            lifted.append(matrix)
        full_rank(build(lifted, N), 3*N)
        dims.append([2*m+1, g, width, N, 3*N])
    report["symmetric_order_groups_width_kept_rank"] = dims
    for m in range(1, 5):
        d = 4
        multisets = list(combinations(range(d+m-1), m))
        exponents = [tuple(x-j for j, x in enumerate(w)) for w in multisets]
        # Integer points on a simplex form a basis for degree m on sum x_i=m.
        points = [tuple(w.count(i) for i in range(d)) for w in exponents]
        values = [[prod(point[x] for x in w) for w in exponents] for point in points]
        matrix = {(i, j): sum(row[i]*row[j] for row in values)
                  for i, j in product(range(len(points)), repeat=2)}
        full_rank(matrix, comb(d+m-1, m))
        counts["even_catalecticants"] += 1


def fixed_budget_checks():
    # A full substitution for the triangle with three noncommuting 2 by 2 matrices.
    zs = [{(0, 0): 1, (1, 1): 1}, {(1, 1): 1}, {(0, 1): 1, (1, 0): 1}]
    edges = list(combinations(range(3), 2))
    for fmt in formats:
        cols = tuple(c for c, k in enumerate(fmt) for _ in range(k))
        for a in (1, 2, 3):
            full = {}
            doubled = {}
            pure = {}
            for block in range(a):
                for z, (i, j) in zip(zs, edges):
                    missing = 3-i-j
                    assert tuple(sorted((cols[i], cols[j], cols[missing]))) == cols
                    for row, col, s in ((i, j, 1), (j, i, -1)):
                        left = 3*block+row
                        right = 3*block+col
                        for (x, y), v in z.items():
                            full[2*left+x, 2*right+y] = s*v
                            doubled[4*left+x, 4*right+y+2] = s*v
                            doubled[4*left+y+2, 4*right+x] = s*v
                        for x, y in product(range(4), repeat=2):
                            pure[4*left+x, 4*right+y] = (
                                s*(1+missing)*(1+cols[row]+x)*(1+cols[col]+y))
            full_rank(full, 6*a)
            full_rank(doubled, 12*a)
            assert transpose(doubled) == {k: -v for k, v in doubled.items()}
            assert transpose(pure) == {k: -v for k, v in pure.items()}
            assert rank([{j: pure.get((i, j), 0) for j in range(12*a)}
                         for i in range(12*a)]) == 2*a
            counts["triangle_pure_specializations"] += 1

    # Two opposite rank-two arms with CB zero. Verify common-kernel projection.
    # B maps into span(e0, (0,x,y,z)), C has rows orthogonal to that pair.
    for x, y, z in product(range(-3, 4), repeat=3):
        if x == y == z == 0:
            continue
        b = {(0, 0): 1, (1, 1): x, (2, 1): y, (3, 1): z}
        c = {(0, 2): -z, (0, 3): y, (1, 1): z, (1, 3): -x,
             (2, 1): -y, (2, 2): x}
        assert not multiply(c, b)
        rows = [{j: b.get((i, j), 0) for j in range(2)} for i in range(4)]
        assert rank(rows) == 2 and rank(rows[1:]) == 1
        assert rank([{j: c.get((i, j), 0) for j in range(4)} for i in range(3)]) == 2
        counts["common_kernel_projections"] += 1


def block_cost(b):
    from fractions import Fraction
    return Fraction(2, 3) if b == 1 else Fraction(b, 2*b-1)


def compression_bound(r):
    return [0, 1, 3][r] if r < 3 else 2*r-2


def block_cost_checks():
    from fractions import Fraction as F
    for b in range(1, 151):
        for r in range(2*b+1):
            assert block_cost(b)*compression_bound(r) <= r
            counts["prefix_cost_constants"] += 1
        assert block_cost(b) >= F(21-b, 30)
        if b >= 3:
            assert block_cost(b+1)-block_cost(b) == -F(1, (2*b-1)*(2*b+1))
    for r in range(1, 301):
        if r == 4:
            continue  # This is the exceptional linear-algebra argument.
        u_min = min(compression_bound(r//2), r)
        assert r+u_min <= compression_bound(r)
        counts["compression_induction"] += 1
    for j in range(3, 91):
        slope = block_cost(j+1)-block_cost(j)
        for k in range(1, 101):
            assert block_cost(k) >= block_cost(j)+(k-j)*slope
            counts["convex_cost_supports"] += 1
        for t in range(11):
            x = j+F(t, 10)
            assert block_cost(j)+(x-j)*slope >= x/(2*x-1)
            counts["polygonal_curve"] += 1
    for i in range(1, 2001):
        K = F(i, 10)
        if K <= F(3, 2):
            z = K
        elif K <= 5:
            z = (K+30)/21
            assert K == 21*z-30 and 1 <= K/z <= 3
        else:
            z = 2*K/(K+1)
            assert K == z/(2-z) and K/z > 3
        assert 0 < z < 2 and z <= K
        counts["strict_endpoint"] += 1


def main():
    character_checks()
    signed_chains()
    internal_checks()
    pair_checks()
    coset_checks()
    pencil_checks()
    fixed_budget_checks()
    koszul_checks()
    block_cost_checks()
    report["counts"] = dict(counts)
    report["scope"] = "Exact finite regressions only. No verification of limiting arguments."
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
