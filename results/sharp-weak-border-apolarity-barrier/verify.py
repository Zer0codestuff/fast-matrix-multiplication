"""Deterministic exact regression checks for the weak border apolarity barrier."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb, gcd, isqrt, prod


if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def primitive(row):
    row = {k: v for k, v in row.items() if v}
    if row:
        g = gcd(*row.values())
        if row[min(row)] < 0:
            g = -g
        if g != 1:
            row = {k: v // g for k, v in row.items()}
    return row


class Span:
    """Sparse primitive integer elimination, giving the rank over Q."""

    def __init__(self, rows=()):
        self.basis = {}
        for v in rows:
            self.add(v)

    def add(self, v):
        row = primitive(v)
        while row:
            key = min(row)
            other = self.basis.get(key)
            if other is None:
                self.basis[key] = row
                return True
            a, b = row[key], other[key]
            if b != 1:
                row = {k: b * x for k, x in row.items()}
            for k, x in other.items():
                row[k] = row.get(k, 0) - a * x
            row = primitive(row)
        return False

    def __len__(self):
        return len(self.basis)

    def extend(self, target, candidates):
        assert len(self) <= target
        for key in candidates:
            if len(self) == target:
                break
            self.add({key: 1})
        assert len(self) == target


@lru_cache(None)
def triples(m):
    return tuple((i, j, m - i - j) for i in range(m + 1) for j in range(m - i + 1))


def monomials(u, sizes):
    return product(*(combinations_with_replacement(range(n), j) for n, j in zip(sizes, u)))


def diagonal(u, a, top):
    # Coefficient extraction after identifying the three affine variable groups.
    rows = defaultdict(dict)
    for key in monomials(u, (a, a, a)):
        alpha = tuple(sorted(x for part in key for x in part if x))
        if len(alpha) <= top:
            rows[alpha][key] = 1
    return rows.values()


def contract(v, group, index):
    # Basis dual to ordinary monomials, hence contraction has coefficient one.
    result = {}
    for key, x in v.items():
        labels = list(key[group])
        if index in labels:
            labels.remove(index)
            new = key[:group] + (tuple(labels),) + key[group + 1:]
            result[new] = x
    return result


def sub(u, g):
    return tuple(x - (i == g) for i, x in enumerate(u))


def lovitz(d):
    p = (d - 1) // 2
    assert 2 * p + 1 == d
    T = {}
    for i, j, k in product(range(d), repeat=3):
        value = (i + 1) ** (j + k) if k <= p else (
            j * (i + 1) ** (j - 1 + k - p - 1) if j else 0
        )
        if value:
            T[((i,), (j,), (k,))] = value
    return T


def finite_ideal():
    d, a, b, r = 19, 4, 7, 35
    T = lovitz(d)
    E = {}
    mixed = {}
    for u in triples(2):
        pure = 2 in u
        width = b if pure else a
        S = Span({key: 1} for key in monomials(u, (width,) * 3))
        if not pure:
            g = u.index(0)
            rows = [contract(T, g, i) for i in range(d)]
            assert len(Span(rows)) == d
            for v in rows:
                S.add(v)
            mixed[str(u)] = len(S)
        S.extend(r, monomials(u, (d,) * 3))
        E[u] = S
    for u in triples(3):
        S = Span(diagonal(u, a, 4))
        assert len(S) == 20
        if u == (1, 1, 1):
            assert S.add(T)
        width = b if 3 in u else a
        S.extend(r, monomials(u, (width,) * 3))
        E[u] = S
    for m in range(4, 7):
        for u in triples(m):
            E[u] = Span(diagonal(u, a, 4))
            assert len(E[u]) == r
    count = 0
    for u, S in E.items():
        if sum(u) == 2:
            continue
        for g in range(3):
            if not u[g]:
                continue
            target = E[sub(u, g)]
            for row in S.basis.values():
                for index in {i for key in row for i in key[g]}:
                    assert not target.add(contract(row, g, index))
                    count += 1
    assert not E[(1, 1, 1)].add(T)
    quartic = {}
    for u in triples(4):
        # Enumerate all quartic monomials for which no decomposition
        # into two quadratic monomials avoids the reserved spaces.
        safe = 0
        for key in monomials(u, (d,) * 3):
            parts = [(g, i) for g, k in enumerate(key) for i in k]

            def reserved(i, j):
                x, y = parts[i], parts[j]
                return max(x[1], y[1]) < (b if x[0] == y[0] else a)

            if ((reserved(0, 1) or reserved(2, 3)) and
                    (reserved(0, 2) or reserved(1, 3)) and
                    (reserved(0, 3) or reserved(1, 2))):
                safe += 1
        needed = (sum(x > 0 for x in u) * (d - 1) + 1) * r
        assert safe >= needed
        quartic[str(u)] = [safe, needed]
    return {"d": d, "r": r, "nonzeros": len(T), "mixed_before_padding": mixed,
            "graded_spaces_checked": len(E), "nonzero_contractions_checked": count,
            "square_monomial_lower_bound_and_fat_point_target": quartic}


def hermite():
    # Verify the structured certificate for d=19, without a dense determinant.
    d, p = 19, 9
    powers = [[i**k for k in range(p + 1)] for i in range(d + 1)]
    count = 0
    for J in combinations(range(1, d + 1), p + 1):
        # Signed cofactors of the rectangular Vandermonde, up to common sign.
        vand = prod(v - u for u, v in combinations(J, 2))
        deriv = [prod(i - j for j in J if j != i) for i in J]
        weights = [vand // x for x in deriv]
        assert vand > 0 and all(x * w == vand for x, w in zip(deriv, weights))
        for k in range(p + 1):
            moment = sum(w * powers[i][k] for i, w in zip(J, weights))
            assert moment == (vand if k == p else 0)
        count += 1
    # Inclusion inverse on p-subsets, checked by intersection size.
    for t in range(p + 1):
        assert sum((-1)**i * comb(t, i) for i in range(t + 1)) == int(t == 0)
    rank = d * comb(d, p)
    cost = comb(d - 1, p)
    lower = (rank + cost - 1) // cost
    assert lower == 37 and count == comb(d, p + 1)
    actual = {}
    for n in (3, 5, 7):
        h = (n - 1) // 2
        T = lovitz(n)
        span = Span()
        for I in combinations(range(n), h):
            for j in range(n):
                col = {}
                for i in range(n):
                    if i in I:
                        continue
                    dest = tuple(sorted(I + (i,)))
                    sign = (-1)**dest.index(i)
                    for k in range(n):
                        value = T.get(((i,), (j,), (k,)), 0)
                        if value:
                            col[(dest, k)] = sign * value
                assert span.add(col)
        assert len(span) == n * comb(n, h)
        actual[str(n)] = len(span)
    return {"subsets": count, "Vandermonde_moments": count * (p + 1),
            "Koszul_rank_by_certificate": rank, "pure_cost": cost,
            "border_rank_lower_bound": lower, "direct_integer_Koszul_ranks": actual}


def smoothability():
    # The affine lattice falling factorials give a triangular evaluation matrix.
    counts = []
    for p, r in ((2, 12), (3, 35), (4, 53), (5, 110)):
        D = [v for k in range(5) for v in product(range(k + 1), repeat=p) if sum(v) == k][:r]
        assert len(D) == r
        boundary = {alpha[:i] + (alpha[i] + 1,) + alpha[i+1:]
                    for alpha in D for i in range(p)} - set(D)
        for t in (-3, 1, 2):
            def evaluate(alpha, beta):
                return prod(t * (b - j) for a, b in zip(alpha, beta) for j in range(a))
            for i, alpha in enumerate(D):
                assert evaluate(alpha, alpha) != 0
                assert all(evaluate(alpha, beta) == 0 for beta in D[:i])
            for alpha in boundary:
                assert all(evaluate(alpha, beta) == 0 for beta in D)
            # At zero the deformed generators reduce to monomials.
        counts.append([p, r, len(boundary)])
    return counts


def block_test():
    # One three-dimensional binary square block, plus one isolated point.
    # Evaluate in a basis (z,x,y,w), with w the isolated coordinate.
    pts = [(1, i, j, 0) for i, j in product(range(2), repeat=2)] + [(0, 0, 0, 1)]
    quadrics = []
    for u in triples(2):
        leaders = {}
        for m in monomials(u, (4,) * 3):
            key = tuple(prod(pt[i] for part in m for i in part) for pt in pts)
            if not any(key):
                quadrics.append((u, {m: 1}))
            elif key in leaders:
                quadrics.append((u, {m: 1, leaders[key]: -1}))
            else:
                leaders[key] = m
        assert len(leaders) == len(pts) and len(Span(
            {i: x for i, x in enumerate(row) if x} for row in leaders)) == len(pts)

    def multiply(left, right):
        z = defaultdict(int)
        for x, c in left.items():
            for y, e in right.items():
                z[tuple(tuple(sorted(s + t)) for s, t in zip(x, y))] += c * e
        return {key: v for key, v in z.items() if v}

    def in_grade(u, k):
        ideal = Span()
        def visit(remaining, power, start, row):
            if power == 0:
                for m in monomials(remaining, (4,) * 3):
                    ideal.add(multiply(row, {m: 1}))
                return
            for i in range(start, len(quadrics)):
                deg, element = quadrics[i]
                rest = tuple(a-b for a, b in zip(remaining, deg))
                if min(rest) >= 0:
                    visit(rest, power - 1, i, multiply(row, element))
        visit(u, k, 0, {((), (), ()): 1})
        return prod(comb(n + 3, 3) for n in u) - len(ideal)

    rows = {}
    for u in ((4, 0, 0), (3, 1, 0), (2, 2, 0), (2, 1, 1), (3, 2, 0),
              (6, 0, 0), (4, 2, 0), (3, 3, 0)):
        values = [in_grade(u, k) for k in range(1, sum(u)//2 + 1)]
        assert values[0] == 5
        for k, h in enumerate(values, 1):
            # Dominant-block bound, using the elementary monic quotient bound.
            bound = 0
            for width, npts in ((1, 1), (3, 4)):
                for t in range(k):
                    for counts in triples(t):
                        v = tuple(i-j for i, j in zip(u, counts))
                        if min(v) < 0:
                            continue
                        outside = prod(comb(4-width+n-1, n) for n in counts)
                        inside = npts if k-t == 1 else prod(
                            sum(sum(a) <= cap for a in product(range(2*(k-t)), repeat=width-1))
                            for cap in v)
                        bound += outside * inside
            assert h <= bound
        rows[str(u)] = values
    return rows



def cap_transfers():
    moved, last, gaps = 0, 0, 0
    p = 13

    @lru_cache(None)
    def weight(x):
        return comb(p + x - 1, x)

    for j in (100, 101, 107, 129, 178, 251):
        for U in range((2*j+2)//3, 2*j+1):
            for w in range(1, j):
                D = min(U, 4*w + 3)
                b = min(9*U//10, w)
                assert D-b >= 4 and 10*(D-b) >= D
                assert comb(p+D, D) * D**4 >= comb(p+b, b) * comb(D-b, 4) * p**4
                gaps += 1
        for U in sorted({(2*j+2)//3, (3*j+3)//4, j-2, j, j+21, 2*j}):
            for R, S in {(U, U), (min(U, 2*j-U), max(0, 2*j-2*U)),
                         (j - U//2, j - U//2)}:
                assert U >= max(R, S) and U+R+S >= 2*j
                fibers = Counter()
                for x in range(9*U//10+1, min(U+1, j)):
                    for y in range(min(R+1, j-x)):
                        for z in range(min(S+1, j-x-y)):
                            amount = U//5
                            vals = [x, y, z]
                            idx = 1 if R-y >= S-z else 2
                            vals[0] -= amount
                            vals[idx] += amount
                            assert vals[0] <= 9*U//10 and vals[1] <= R and vals[2] <= S
                            assert prod(map(weight, vals)) >= weight(x)*weight(y)*weight(z)
                            fibers[tuple(vals)] += 1
                            moved += 1
                assert max(fibers.values(), default=0) <= 2
                fibers.clear()
                for y in range(min(R+1, j)):
                    z = j-1-y
                    if z > S:
                        continue
                    target = (1, y-1, z) if y else (1, 0, z-1)
                    assert prod(map(weight, target)) >= weight(y)*weight(z)
                    fibers[target] += 1
                    last += 1
                assert max(fibers.values(), default=0) <= 2
    return {"high_degree_moves": moved, "last_degree_moves": last, "gaps": gaps}


def graphs():
    checks = Counter()
    # Enumerate every graph on three parts of size two. Use only squared
    # comparisons for the square roots in the local triangle bound.
    pairs = ((0, 1), (0, 2), (1, 2))
    for codes in product(range(16), repeat=3):
        degrees = [[0, 0] for _ in range(6)]
        edges = set()
        for h, ((i, j), code) in enumerate(zip(pairs, codes)):
            for u, v in product(range(2), repeat=2):
                if code >> (2*u + v) & 1:
                    edges.add((i, u, j, v))
                    degrees[2*h][u] += 1
                    degrees[2*h+1][v] += 1
        tri = 0
        for xyz in product(range(2), repeat=3):
            tri += all((i, xyz[i], j, xyz[j]) in edges for i, j in pairs)
        E = [c.bit_count() for c in codes]
        assert tri**2 <= prod(E)
        assert 27*tri**2 <= sum(E)**3
        for h, (i, j) in enumerate(pairs):
            others = sum(E)-E[h]
            assert 4*tri**2 <= E[h]*others**2
            for src, dst, ds in ((i, j, degrees[2*h]), (j, i, degrees[2*h+1])):
                count = 0
                for a, b in combinations_with_replacement(range(2), 2):
                    for z in range(2):
                        def edge(t):
                            if src < dst:
                                return (src, z, dst, t)
                            return (dst, t, src, z)
                        count += edge(a) in edges and edge(b) in edges
                assert count == sum(comb(n+1, 2) for n in ds)
                checks["directed_shadow_counts"] += 1
        checks["all_2x2x2_graphs"] += 1
    for Q in range(1, 32):
        for x in range(0, 7*Q):
            for y in range(0, 7*Q):
                twice_Q_defect = (x+y)*Q - 2*min(x*y, Q**2)
                assert twice_Q_defect >= 0
                assert 2*Q*x*(x-Q)**2 <= 98*Q**2*twice_Q_defect
                checks["vertex_defects"] += 1
    return dict(checks)


def kernel_checks():
    # Exhaustive 2 by 2 matrix pairs over F_3. Include pencils whose
    # generic rank is 1 and whose maximal image varies with the parameter.
    matrices = list(product(range(3), repeat=4))
    det = lambda m: (m[0]*m[3]-m[1]*m[2]) % 3
    count = 0
    varying = 0
    for X in matrices:
        if det(X) or not any(X):
            continue
        for Y in matrices:
            if det(Y) or det(tuple(a+b for a,b in zip(X,Y))):
                continue
            def act(M, v):
                return tuple((M[i]*v[0]+M[i+1]*v[1]) % 3 for i in (0, 2))
            vec = list(product(range(3), repeat=2))
            image = {act(X, v) for v in vec}
            assert all(act(Y, v) in image for v in vec if act(X, v) == (0, 0))
            count += 1
            varying += any(act(Y, v) not in image for v in vec)
    assert varying
    return {"singular_pencils": count, "moving_image": varying}


def growth():
    count = 0
    for t in (10, 15, 20, 33, 100, 1000, 9973):
        d = t**6
        s0 = 2*t**4
        assert (d-3*s0-6)**2 > d-1
        assert 4*(d-s0)*d > 2*s0*d + 2*d*d + 4*d
        assert 4*(d-s0-4)*d > s0*d + d*d + 4*d
        for r in (d+t**4+2*t**3+50*t*t, 2*d, 3*d, 7*d):
            lo, hi = 0, r
            while hi-lo > 1:
                mid = (lo+hi)//2
                if mid**3 < r:
                    lo = mid
                else:
                    hi = mid
            a, b = hi+2, isqrt(r-1)+4
            assert 1 < a < b < d
            assert a*a+2*(b-a)+70 <= r-d
            assert comb(b+1, 2) < r
            assert comb(a+2, 3) < r-1 and comb(a+3, 4) > r
            assert min(a**3, (a-1)*comb(a+1, 2)+comb(b+1, 2), comb(b+2, 3)) >= r+hi**2
            assert (d-b)*(r+lo**2) > d*r
            count += 1
    return count


def rectangular():
    # The two kinds of tangent blocks for three slices.
    diag, cross = Span(), Span()
    for i in range(3):
        vec = (1, i)
        for j in range(3):
            diag.add({(j,h,k): x*y for h,x in enumerate(vec) for k,y in enumerate(vec)})
        for j in range(2):
            diag.add({(i,h,j): x for h,x in enumerate(vec)})
            diag.add({(i,j,h): x for h,x in enumerate(vec)})
            cross.add({(i,h,j): x for h,x in enumerate(vec)})
            cross.add({(g,j,h): x for g in (i, (i+1)%3) for h,x in enumerate(vec)})
    assert len(diag) == len(cross) == 12
    count = 0
    for scale in (10**7, 10**8, 10**10):
        d = 3*scale**3
        r = 5*scale**3+10
        q = scale
        while (q+1)**3 <= r:
            # Integer binary search rather than a fractional cube root.
            lo, hi = q, 2*q
            while hi-lo > 1:
                mid = (lo+hi)//2
                if mid**3 <= r:
                    lo = mid
                else:
                    hi = mid
            q = lo
        for h in sorted({4, 5, 6, 9, 100, q//20, q//10-1, q//10, q//10+1, q, d}):
            if (10*h)**3 < r:
                u = isqrt((r-1)//h)
                v = max(2*u, (r+comb(h+1, 2)-1)//comb(h+1, 2))
                assert h*u*u < r <= h*(u+1)**2
                assert h*v+d <= r and (u+1)**2+h <= r
                assert v <= d and u+1 <= v
                assert min(comb(u+2, 3), comb(h+1, 2)*u*u, h*u*comb(u+1, 2),
                           comb(h+1, 2)*v, h*comb(v+1, 2)) >= r
            else:
                u, v = q//11, 1000*(q+1)
                a = min(h, v)
                assert u**3 < r and comb(u+3, 4) >= r
                assert v*v+d <= r and v <= d
                assert min(comb(a+1, 2)*v, a*comb(v+1, 2), comb(v+2, 3)) >= r
            count += 1
    return {"tangent_block_ranks": [len(diag), len(cross)], "parameters": count}


def main():
    report = {
        "scope": "Exact finite controls only. The asymptotic results require the proof.",
        "finite_witness": finite_ideal(), "independent_rank_certificate": hermite(),
        "lattice_fibres": smoothability(), "ordinary_power_quotient_dimensions": block_test(),
        "cap_transfers": cap_transfers(), "graphs": graphs(),
        "maximal_rank_kernel": kernel_checks(), "parameter_instances": growth(), "rectangular": rectangular(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

