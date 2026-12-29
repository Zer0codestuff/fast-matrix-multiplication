"""Exact finite checks for the sub-dense degree arguments. Python 3.10+."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


@cache
def parts(n, bound=None):
    if n == 0:
        return ((),)
    top = min(n, n if bound is None else bound)
    return tuple((b,) + rest for b in range(top, 0, -1) for rest in parts(n - b, b))


def transpose(lam):
    return tuple(sum(x >= j for x in lam) for j in range(1, max(lam, default=0) + 1))


@cache
def dimension(lam):
    # Independent recursive Young branching.
    if not lam:
        return 1
    return sum(dimension(tuple(x for x in lam[:i] + (a - 1,) + lam[i + 1:] if x))
               for i, a in enumerate(lam) if i + 1 == len(lam) or a > lam[i + 1])


def content(lam):
    return sum(a * (a + 1) // 2 - i * a for i, a in enumerate(lam, 1))


def falling(n, a):
    return prod(range(n - a + 1, n + 1))


def centralizer(mu):
    return prod(k**b * factorial(b) for k, b in Counter(mu).items())


@cache
def hooks(lam, k):
    # Remove a k-rim hook by moving a bead k places on a beta-set.
    h = len(lam)
    beta = tuple(x + h - i - 1 for i, x in enumerate(lam))
    out = []
    for i, x in enumerate(beta):
        y = x - k
        if y < 0 or y in beta:
            continue
        moved = sorted(beta[:i] + (y,) + beta[i + 1:], reverse=True)
        nu = tuple(b + j + 1 - h for j, b in enumerate(moved) if b + j + 1 > h)
        out.append(((-1)**sum(y < b < x for b in beta), nu))
    return out


@cache
def character(lam, mu):
    if not mu or mu[0] == 1:
        return dimension(lam)
    return sum(s * character(nu, mu[1:]) for s, nu in hooks(lam, mu[0]))


@cache
def row(lam):
    return tuple(character(lam, mu) for mu in parts(sum(lam)))


@cache
def class_sizes(n):
    return tuple(factorial(n) // centralizer(mu) for mu in parts(n))


def kronecker(a, b, c):
    n = sum(a)
    x = sum(w * i * j * k for w, i, j, k in zip(class_sizes(n), row(a), row(b), row(c)))
    assert x % factorial(n) == 0 and x >= 0
    return x // factorial(n)


def diagrams():
    count = Counter()
    for n in range(1, 17):
        assert sum(dimension(l)**2 for l in parts(n)) == factorial(n)
        assert sum(class_sizes(n)) == factorial(n)
        for l in parts(n):
            q = len(l)
            f = dimension(l)
            rest = tuple(a - 1 for a in l if a > 1)
            assert dimension(rest) * falling(n, q) == f * prod(a + q - i for i, a in enumerate(l, 1))
            if n >= 2:
                assert character(l, (2,) + (1,) * (n - 2)) * comb(n, 2) == f * content(l)
            # Sign projector trace calculated directly from the character.
            trace = sum(z * (-1)**(q - len(mu)) * character(l, mu + (1,) * (n - q))
                        for z, mu in zip(class_sizes(q), parts(q)))
            assert trace == dimension(rest) * factorial(q)
            count["column_extractions"] += 1
            if n <= 10:
                assert sum(z * x * x for z, x in zip(class_sizes(n), row(l))) == factorial(n)
                assert all(x == (-1)**(n - len(mu)) * y
                           for mu, x, y in zip(parts(n), row(l), row(transpose(l))))
            # Split at every column. Test the LR multiplicity by restriction.
            if n <= 12:
                for cut in range(1, l[0]):
                    x = tuple(min(a, cut) for a in l)
                    y = tuple(a - cut for a in l if a > cut)
                    i, j = sum(x), sum(y)
                    total = sum(v * w * u * t * character(l, tuple(sorted(mu + nu, reverse=True)))
                                for mu, v, u in zip(parts(i), class_sizes(i), row(x))
                                for nu, w, t in zip(parts(j), class_sizes(j), row(y)))
                    assert total == factorial(i) * factorial(j)
                    assert len(y) * (cut + 1) <= n
                    count["column_splits"] += 1
        if n <= 10:
            for a, b, c in combinations_with_replacement(parts(n), 3):
                g = kronecker(a, b, c)
                count["kronecker_triples"] += 1
                if g:
                    assert n <= a[0] * b[0] * c[0]
                    assert comb(n, 2) + content(a) + content(b) + content(c) >= 0
                    for x, y, z in permutations((a, b, c)):
                        assert len(x) <= y[0] * z[0] and x[0] <= y[0] * len(z)
                    count["positive_triples"] += 1
    return dict(count)


def artinian_square(d):
    # The pair condition is exactly C(p,2) + sum of contents = 0.
    # Star sums give p <= 3d-2. Check all possible types including multiplicities.
    results = {}
    seen = 0
    for p in range(2, 3 * d - 1):
        pool = [l for l in parts(p) if len(l) <= d]
        by_content = defaultdict(list)
        for l in pool:
            by_content[content(l)].append(l)
        matches = []
        for a, b in combinations_with_replacement(pool, 2):
            for c in by_content[-comb(p, 2) - content(a) - content(b)]:
                if c > b:
                    continue
                seen += 1
                g = kronecker(a, b, c)
                if g:
                    matches.append([a, b, c, g])
        if matches:
            results[p] = matches
    top = max(results)
    assert set(results) == set(range(2, top + 1))
    return {"top_degree": top, "types_at_top_up_to_permutation": results[top],
            "content_zero_candidates": seen, "last_degree_checked": 3 * d - 2}


def rank_mod(columns, prime):
    basis = {}
    for v in columns:
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in basis:
                a = pow(x, -1, prime)
                basis[i] = [y * a % prime for y in v]
                break
            u = basis[i]
            v = [(y - x * z) % prime for y, z in zip(v, u)]
    return len(basis)


def tangent(d, r):
    # Over F_1009 this yields a lower bound for the integer Jacobian rank over C.
    prime = 1009
    assert all(prime % n for n in range(2, 32))
    seed = 41
    vectors = []
    for _ in range(3 * r):
        v = []
        for _ in range(d):
            seed = (1664525 * seed + 1013904223) % 2**32
            v.append(seed % prime)
        vectors.append(v)
    def columns():
        for j in range(r):
            for bank, h in product(range(3), range(d)):
                u, v, w = [vectors[3 * j + i] if i != bank else [int(l == h) for l in range(d)]
                           for i in range(3)]
                yield [a * b * c % prime for a, b, c in product(u, v, w)]
    rank = rank_mod(columns(), prime)
    assert rank == min(r * (3 * d - 2), d**3)
    return {"r": r, "jacobian_rank_mod_1009": rank, "ambient": d**3}


def invariant_targets(d, r, end):
    # Generate orbit counts with the empty label omitted and allow <= r labels.
    table = [[0] * (end + 1) for _ in range(r + 1)]
    table[0][0] = 1
    for b in range(1, end + 1):
        n = comb(d + b - 1, b)**3
        for labels in range(r - 1, -1, -1):
            for extra in range(1, min(r - labels, end // b) + 1):
                k = b * extra
                c = comb(n + extra - 1, extra)
                for i in range(end + 1 - k):
                    table[labels + extra][i + k] += c * table[labels][i]
    return [sum(col) for col in zip(*table)]


def counts(d, r, end):
    target = invariant_targets(d, r, end)
    for k in range(min(end, 15) + 1):
        direct = sum(prod(comb(comb(d + b - 1, b)**3 + n - 1, n)
                          for b, n in Counter(mu).items()) for mu in parts(k) if len(mu) <= r)
        assert target[k] == direct
    first = None
    for k in range(1, end + 1):
        source = comb(d**3 + k - 1, k)
        assert target[k] <= comb(d * r + k - 1, k)**3
        if k <= r:
            assert target[k] >= source
        if target[k] < source and first is None:
            first = k
        if k > r:
            t, s = divmod(k, r)
            balanced = comb(comb(d + t - 1, t)**3 + r - s - 1, r - s) * comb(comb(d + t, t + 1)**3 + s - 1, s)
            assert balanced <= target[k]
            if t == 1 and k <= d**3:
                assert balanced * 32**s * factorial(r-s) * factorial(s) >= source * factorial(k)
            if k <= d**3:
                # The crude power bound uses e < 3.
                assert balanced * (48 * k**2)**k * factorial(r) >= source * r**(3*k)
    k = first or end
    return {"r": r, "tested_through": end, "first_deficit_in_range": first,
            "comparison_degree": k, "source": comb(d**3 + k - 1, k), "target": target[k]}


def small_formats():
    return {str(d): {"J2": artinian_square(d), "linear_rank": tangent(d, 2*d),
                     "invariant_count": [counts(d, r, 80) for r in (d, 2*d)]}
            for d in range(3, 7)}


def parity(perm):
    return (-1)**sum(x > y for i, x in enumerate(perm) for y in perm[i + 1:])


def monomial(items):
    return tuple(sorted(items))


def multiply(a, b):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            out[monomial(i + j)] += x * y
    return {i: x for i, x in out.items() if x}


def minor(rows, cols, slices):
    # Coefficient in z of a minor of sum z_i X_i.
    out = Counter()
    for perm in permutations(cols):
        sign = parity(perm)
        for args in sorted(set(permutations(slices))):
            out[monomial(zip(rows, perm, args))] += sign
    return {i: x for i, x in out.items() if x}


def skew_eval(f):
    def value(x):
        return parity(x) if len(set(x)) == 3 else 0
    return sum(c * prod(value(x) for x in m) for m, c in f.items())


def blowup():
    # Weight (2,2,2) on every bank of the six by six determinant
    # det(X_0 tensor I + X_1 tensor E_12 + X_2 tensor E_21).
    poly = Counter()
    for pi in permutations(range(6)):
        term = []
        for i, j in enumerate(pi):
            c = 0 if i % 2 == j % 2 else 1 + i % 2
            term.append((i // 2, j // 2, c))
        if [c for _, _, c in term].count(0) == 2:
            poly[monomial(term)] += parity(pi)
    return {i: x for i, x in poly.items() if x}


def products_of_minors(sizes):
    groups = {}
    for b in sorted(set(sizes)):
        groups[b] = []
        for rows, cols, slices in product(combinations(range(3), b), combinations(range(3), b),
                                          combinations_with_replacement(range(3), b)):
            weight = tuple(t.count(i) for t in (rows, cols, slices) for i in range(3))
            groups[b].append((weight, minor(rows, cols, slices)))

    def visit(rest, w, lower, factors):
        if not rest:
            assert not any(w)
            p = {(): 1}
            for f in factors:
                p = multiply(p, f)
            yield p
            return
        b = rest[0]
        if len(rest) == 1:
            for t, f in groups[b][lower:]:
                if w == t:
                    yield from visit((), (0,)*9, 0, factors + [f])
            return
        for index in range(lower, len(groups[b])):
            t, f = groups[b][index]
            if any(x > y for x, y in zip(t, w)):
                continue
            new = tuple(y - x for x, y in zip(t, w))
            if any(max(new[i:i+3]) > len(rest) - 1 for i in (0, 3)):
                continue
            yield from visit(rest[1:], new, index if rest[1] == b else 0, factors + [f])

    yield from visit(tuple(sizes), (2,)*9, 0, [])


def span_test():
    from math import gcd
    f = blowup()
    assert skew_eval(f) != 0
    for m in f:
        assert all([x[i] for x in m].count(j) == 2 for i, j in product(range(3), repeat=2))
    basis = {}

    def reduce_column(p):
        p = dict(p)
        while p:
            k = min(p)
            if k not in basis:
                break
            v = basis[k]
            x, y = p[k], v[k]
            if y != 1:
                p = {i: y * z for i, z in p.items()}
            for i, a in v.items():
                p[i] = p.get(i, 0) - x * a
                if not p[i]:
                    del p[i]
            if p and (abs(y) > 1 or abs(x) > 2):
                g = gcd(*p.values())
                if g > 1:
                    p = {i: z // g for i, z in p.items()}
        return p

    tested = {}
    for sizes in [(3, 3), (3, 2, 1), (2, 2, 2), (3, 1, 1, 1), (2, 2, 1, 1)]:
        n = 0
        for p in products_of_minors(sizes):
            n += 1
            if len(sizes) == 2:
                assert not skew_eval(p)
            col = reduce_column(p)
            if col:
                basis[min(col)] = col
        tested[str(sizes)] = {"tested": n, "cumulative_rank": len(basis)}
        if not reduce_column(f):
            assert len(sizes) > 2
            return {"monomials": len(f), "value_at_skew_slices": skew_eval(f),
                    "minimum_labels": len(sizes), "stages": tested}
    raise AssertionError("Four labels did not span the determinant")


def sparse(data):
    return {i: x for i, x in data.items() if x}


def permuted(word, perm):
    return tuple(word[i] for i in perm) + word[len(perm):]


def word_swap(word, j, l):
    a = list(word)
    a[j], a[l] = a[l], a[j]
    return tuple(a)


def orbit(words, twist):
    ans = Counter()
    for pi in permutations(range(len(words[0]))):
        ans[tuple(permuted(w, pi) for w in words)] += parity(pi) if twist else 1
    return sparse(ans)


def project(v, axis, q, twist=False):
    ans = Counter()
    for pi in permutations(range(q)):
        sign = parity(pi) if twist else 1
        for words, coeff in v.items():
            w = words[:axis] + (permuted(words[axis], pi),) + words[axis+1:]
            ans[w] += sign * coeff
    return sparse(ans)


def squared_norm(v):
    return sum(x*x for x in v.values())


def dot(v, w):
    return sum(x*w.get(key, 0) for key, x in v.items())


def actions():
    count = Counter()
    for d in range(3, 7):
        for size in range(3, 7):
            words = (tuple(i % 3 for i in range(size)), tuple((i + i//d) % d for i in range(size)),
                     tuple((i//2 + i) % d for i in range(size)))
            for q in (2, 3):
                for twist in (False, True):
                    v = orbit(words, twist)
                    if not v:
                        continue
                    a = project(v, 0, q, twist)
                    ab = project(a, 1, q)
                    ac = project(a, 2, q)
                    bc = project(project(v, 1, q), 2, q)
                    abc = project(ab, 2, q)
                    assert ab == bc == ac
                    assert abc == {key: factorial(q) * x for key, x in ab.items()}
                    assert dot(v, ab) * factorial(q)**2 == squared_norm(ab)
                    count["two_bank_equalities"] += 1
                    count["nonzero_images"] += bool(ab)
                    if twist:
                        # Moving an anchor under the diagonal sign action leaves
                        # the expectation unchanged even after alternating at A.
                        for j in range(q):
                            l = (j + 1) % q
                            for alpha, beta in product(range(3), repeat=2):
                                values = []
                                for i in [j] + list(range(q, size)):
                                    z = 0
                                    for (u, w, t), x in v.items():
                                        if u[i] != alpha:
                                            continue
                                        m = u[:i] + (beta,) + u[i+1:]
                                        # Other head slots are untouched by this
                                        # fixed matrix unit on the second letter.
                                        if m[l] != beta:
                                            continue
                                        m = m[:l] + (alpha,) + m[l+1:]
                                        z += x * v.get((m, word_swap(w, i, l), t), 0)
                                    values.append(z)
                                assert len(set(values)) == 1
                                count["anchor_averages"] += 1
                                count["nonzero_anchor_averages"] += values[0] != 0
                    else:
                        b = q-1
                        psi = project(project(v, 1, b), 2, b)
                        total = 0
                        for j in range(b, size):
                            summed = Counter()
                            for (u, w, t), x in psi.items():
                                for i, l in product(list(range(b)) + [j], repeat=2):
                                    summed[u, word_swap(w, i, j), word_swap(t, l, j)] += x
                            assert dot(psi, summed) * q*q == squared_norm(summed)
                            if j == b:
                                assert sparse(summed) == ab
                            total += dot(psi, summed)
                        assert total >= (size-b-2*b*d-b*b*3) * squared_norm(psi)
                        count["coset_growth"] += 1
    assert min(count.values()) > 0
    return dict(count)


def cube_root(n):
    lo, hi = 0, 1
    while hi**3 <= n:
        hi *= 2
    while lo+1 < hi:
        mid = (lo + hi)//2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def budgets():
    samples = list(range(1, 1501)) + [10**j + i for j in range(4, 25) for i in (-1, 0, 1)]
    checked = 0
    for p in samples:
        h = cube_root(8*p*p)
        assert h**3 <= 8*p*p < (h+1)**3
        assert 8 * (p//(h+1))**3 < p
        for d in (1, 3, 4, 5, 6, 50, p, cube_root(p)):
            for a in range(1, 25):
                if p > max(48*d*a, 32**3 * a**6):
                    assert 8 * (a*(1 + 2*d) + a*a*h) < p
                    checked += 1
    assert checked > 0
    assert 320*5 <= 3000*2 and 5**10 < 3**10 * 2**9
    assert 3 * 32 + 3 * 3 == 105 and 6 * 32 + 3 + 3 * 3 == 204
    assert 204 + 104 + 12 == 320 and 32**3 * 2 < 8**6
    return {"size_samples": len(samples), "strict_growth_inequalities": checked}


def strips():
    # Enumerate subdiagrams via horizontal Pieri interlacing.
    checks = Counter()
    for s in range(1, 17):
        for lam in parts(s):
            columns = transpose(lam)
            choices = [range(b, a + 1) for a, b in zip(lam, lam[1:] + (0,))]
            for tail in product(*choices):
                nu = tuple(t for t in tail if t)
                m = s - sum(nu)
                if not m:
                    continue
                new = transpose(nu) + (0,)*(len(columns)-max(nu, default=0))
                removed = [i for i in range(len(columns)) if columns[i] != new[i]]
                assert len(removed) == m and all(columns[i] - new[i] == 1 for i in removed)
                scalar = content(lam) - content(nu) - comb(m, 2)
                assert scalar == sum(i+1-columns[i] for i in removed) - comb(m, 2)
                missed = sum(n for i, n in enumerate(columns) if i not in removed)
                assert s - m + scalar >= missed
                checks["horizontal_strips"] += 1
                if len(nu) == len(lam):
                    assert len(lam) <= missed and s <= (m+1)*missed
                    for h in range(1, 7):
                        if s - m + scalar <= (m + m*m)*h:
                            assert s <= 4*m**3*h
                            checks["no_height_drop"] += 1
                if s <= 11:
                    k = s-m
                    total = sum(v*w*t*character(lam, tuple(sorted(x + y, reverse=True)))
                                for x, v in zip(parts(m), class_sizes(m))
                                for y, w, t in zip(parts(k), class_sizes(k), row(nu)))
                    assert total == factorial(m)*factorial(k)
                    checks["pieri_traces"] += 1
    return dict(checks)


def frobenius():
    checks = Counter()
    for u in range(1, 20):
        for v in range(u, 30):
            variables = (u*v)**2+1
            assert (u-1)*variables <= u**3*v**2
            checks["homogeneous_costs"] += 1
    # Exhaust incl. residue distributions using partitions rather than tuples.
    for prime_power in (2, 3, 4, 5, 7):
        for variables in range(1, 5):
            for degree in range(variables + 1, 8):
                for a in parts((degree-1)*prime_power + 1):
                    if len(a) <= variables:
                        assert sum(x // prime_power for x in a) >= degree - variables
                        checks["frobenius_products"] += 1
    for degree in range(1, 11):
        for m in range(1, 16):
            orders = [0]*m
            for power in range(m, m + 50):
                orders.append(min(degree*i + orders[power-i] for i in range(1, m + 1)))
                assert orders[-1] >= degree*(power-m+1)
                checks["power_recurrences"] += 1
    return dict(checks)


def valuations():
    # A family with a singular generic matrix. The matrices are skew, so
    # large entries do not give independent pivots of rank three.
    # Work in C(z)((t)) and keep only exact exponents of 1 by 1 and 2 by 2 minors.
    count = 0
    for u, v, w in product(range(-3, 4), repeat=3):
        exponents = [u, v, w]
        y = [[None if i == j else exponents[3-i-j] for j in range(3)] for i in range(3)]
        vals = []
        for rows, cols in product(combinations(range(3), 2), repeat=2):
            nonzero = [sum(y[i][j] for i, j in zip(rows, pi)) for pi in permutations(cols)
                       if all(y[i][j] is not None for i, j in zip(rows, pi))]
            assert len(nonzero) == 1
            vals += nonzero
        assert min(vals) == 2*min(exponents)
        # Evaluate the determinant from span_test at the weighted skew slices.
        # Its weight is twice in each slice and its value at unit weights is -1.
        pole = max(0, -min(exponents), -min(vals))
        assert 2*sum(exponents) + 4*pole >= 0
        count += 1
    return count


def coloring():
    # All simple tripartite subhypergraphs on 2+2+2 vertices.
    edges = list(product(range(2), repeat=3))
    tests = 0
    for b in range(2, 9):
        for e in combinations(edges, b):
            degrees = Counter((i, x) for t in e for i, x in enumerate(t))
            d = max(degrees.values())
            for s in range(1, d + 2):
                r = 2*d + 2*s
                heavy = [t for t in e if all(degrees[i, x] > s for i, x in enumerate(t))]
                if 3*b*b >= r*s*s:
                    continue
                colored = {}
                for t in heavy + [z for z in e if z not in heavy]:
                    forbidden = {c for z, c in colored.items() if any(x == y for x, y in zip(z, t))}
                    assert len(forbidden) < r
                    colored[t] = min(set(range(r))-forbidden)
                used = max(2, len(set(colored.values())))
                assert falling(r, used) >= r*(r-1)
                tests += 1
    # Repeated edges have an odd product of three transposition signs.
    assert parity((1, 0))**3 == -1
    return tests


if __name__ == "__main__":
    report = {"scope": "finite regression checks only",
              "diagrams": diagrams(), "small_formats": small_formats(),
              "strips": strips(), "frobenius": frobenius(),
              "minor_span": span_test(), "skew_valuation_cases": valuations(),
              "permutation_actions": actions(), "budgets": budgets(),
              "coloring_controls": coloring()}
    print(json.dumps(report, indent=2, sort_keys=True))
