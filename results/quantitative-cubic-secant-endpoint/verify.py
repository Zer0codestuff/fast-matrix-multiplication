"""Deterministic finite checks of the quantitative cubic argument."""

import sys
import json
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod

if sys.flags.optimize or not __debug__:
    raise RuntimeError("Run with assertions enabled")
if sys.version_info < (3, 10):
    raise RuntimeError("Python 3.10+ required")

counts = Counter()


def sgn(seq):
    return (-1)**sum(x > y for i, x in enumerate(seq) for y in seq[i+1:])


def subsets(items, parity=None):
    for k in range(len(items)+1):
        if parity is None or k % 2 == parity:
            yield from combinations(items, k)


def gaussian_norm(poly):
    # Tuples are sorted multisets of indices of holomorphic variables.
    return sum(c*c*prod(factorial(n) for n in Counter(m).values()) for m, c in poly.items())


def multiply(f, g):
    res = Counter()
    for m, a in f.items():
        for n, b in g.items():
            res[tuple(sorted(m+n))] += a*b
    return res


def gaussian_checks():
    for dim in (2, 3, 5):
        for degree in range(1, 5):
            monomials = tuple(combinations_with_replacement(range(dim), degree))
            for seed in range(7):
                f = {m: (sum((j+3)*(x+1) for j, x in enumerate(m))+seed) % 7-3
                     for m in monomials}
                n = gaussian_norm(f)
                for other in range(1, 4):
                    g = {m: (i+3*seed) % 5-2 for i, m in enumerate(
                        combinations_with_replacement(range(dim), other))}
                    assert gaussian_norm(multiply(f, g)) >= n*gaussian_norm(g)
                    counts["gaussian_products"] += 1
                linear = {(j,): (j+seed) % 5-2 for j in range(dim)}
                assert gaussian_norm(multiply(f, linear)) <= (degree+1)*n*gaussian_norm(linear)
                counts["gaussian_linear_bounds"] += 1

    for rows, cols, variables in product(range(1, 5), repeat=3):
        def a(i, j, k):
            return ((i+1)*(j+3)+(k+1)*(i+4)+j*k) % 7-3
        # Independently integrate the four indices of tr((TT*)^2).
        wick = 0
        for i, h in product(range(rows), repeat=2):
            for j, l in product(range(cols), repeat=2):
                for x, y in product(range(variables), repeat=2):
                    for z, w in set(permutations((x, y))):
                        wick += ((1+(x == y))*a(i, j, x)*a(h, j, z)
                                 * a(h, l, y)*a(i, l, w))
        left = sum(sum(a(i, j, x)*a(h, j, x)
                       for j in range(cols) for x in range(variables))**2
                   for i, h in product(range(rows), repeat=2))
        right = sum(sum(a(i, j, x)*a(i, l, x)
                        for i in range(rows) for x in range(variables))**2
                    for j, l in product(range(cols), repeat=2))
        assert wick == left+right
        counts["wick_pencils"] += 1


def minors(n, seed):
    def entry(i, j):
        if i >= j:
            return 0 if i == j else -entry(j, i)
        return (seed*(i+3)*(j+5)+i*i+2*j) % 11-5

    @cache
    def pf(seq):
        if not seq:
            return 1
        return sum((-1)**(j-1)*entry(seq[0], seq[j])*pf(seq[1:j]+seq[j+1:])
                   for j in range(1, len(seq)))

    universe = tuple(range(n))
    masses = {a: pf(a)**2 for a in subsets(universe, 0)}
    for rows in subsets(universe):
        r = len(rows)
        if r > 4:
            continue
        volume = 0
        for cols in combinations(universe, r):
            det = sum(sgn(p)*prod(entry(i, j) for i, j in zip(rows, p))
                      for p in permutations(cols))
            expansion = 0
            for sub in subsets(cols, r % 2):
                if not set(rows).isdisjoint(sub):
                    continue
                rest = tuple(j for j in cols if j not in sub)
                expansion += (sgn(sub+rest)*(-1)**(len(rest)//2)
                              * pf(rows+sub)*pf(rest))
            assert expansion == (-1)**comb(r, 2)*det
            counts["mixed_minor_expansions"] += 1
            counts["overlapping_nonzero_minors"] += bool(set(cols) & set(rows) and det)
            volume += det**2
        upper = sum(v for a, v in masses.items() if set(rows) <= set(a) and len(a) <= 2*r)
        assert volume <= 2**r*upper*sum(masses.values())
        counts["aggregate_bounds"] += 1


def ordered_norm():
    # A skew pencil with three ordinary variables and two auxiliary columns.
    # Enumerate matchings and independently enumerate all ordered wedge words.
    n = 6
    edges = {}
    for i, j in combinations(range(n), 2):
        edges[i, j] = {v: ((i+1)*(j+3)+v*(j+1)+v*v) % 9-4 for v in range(3)}
    for i, v in product(range(n), range(2)):
        edges[i, n+v] = {3+v: ((i+1)*(v+2)) % 7-3}

    @cache
    def pf(indices):
        if not indices:
            return Counter({(): 1})
        poly = Counter()
        for j in range(1, len(indices)):
            pair = indices[0], indices[j]
            for v, c in edges.get(pair, {}).items():
                for m, a in pf(indices[1:j]+indices[j+1:]).items():
                    poly[tuple(sorted((v,)+m))] += (-1)**(j-1)*a*c
        return poly

    for indices in subsets(tuple(range(n+2)), 0):
        ordinary = tuple(i for i in indices if i < n)
        aux = tuple(i for i in indices if i >= n)
        ell = len(aux)
        k = len(indices)//2-ell
        if k < 0:
            continue
        ordered = Counter()
        for word in permutations(ordinary):
            if any(word[i] > word[i+1] for i in range(0, 2*k, 2)):
                continue
            for chosen in permutations(aux):
                a = sgn(word)*prod(edges[i, j][3+j-n] for i, j in zip(word[2*k:], chosen))
                for colors in product(range(3), repeat=k):
                    b = prod(edges[word[2*i], word[2*i+1]][v] for i, v in enumerate(colors))
                    ordered[chosen, tuple(sorted(colors))] += a*b
        norm = sum(v*v for v in ordered.values())
        g = gaussian_norm(pf(indices))
        check = sum(F(c*c*prod(factorial(x) for x in Counter(m).values()),
                      factorial(k)**2*factorial(ell))
                    for (_, m), c in ordered.items())
        assert g == check and g <= norm
        counts["ordered_norms"] += 1
        counts["mixed_positive_norms"] += bool(k and ell and g)


def shells():
    def parts(n, maximum):
        if n == 0:
            yield ()
        for v in range(1, min(n, maximum)+1):
            for rest in parts(n-v, v):
                yield (v,)+rest

    def contents(shape):
        return sum(comb(w, 2)-i*w for i, w in enumerate(shape))

    for p in range(1, 18):
        for shape in parts(p, p):
            for first in (0, 1):
                old = shape
                step = first
                while old:
                    if step % 2:
                        nxt = old[1:]
                        sign = 1
                    else:
                        nxt = tuple(v-1 for v in old if v > 1)
                        sign = -1
                    assert (contents(old)-contents(nxt)
                            - sign*comb(sum(old)-sum(nxt), 2) == -sign*sum(nxt))
                    counts["nested_removals"] += 1
                    step += 1
                    old = nxt
    for b in range(1, 40):
        for h in range(1, 25):
            for i in (0, 1, 2, 3):
                # Empty, one or several intervals of weighted incidence.
                weights = [F((t*t+3*t+i) % 13, 17) for t in range(b)]
                loss = [F(0) for _ in range(h)]
                for t, w in enumerate(weights):
                    for j in {(t+i) % h, (3*t+b) % h}:
                        loss[j] += w
                assert h*min(loss) <= 2*sum(weights)
                counts["weighted_cuts"] += 1


def transfer_order():
    # In the permutation module distinguish one letter among p positions.
    # The negative part of L_j is the projection onto (1,...,1,1-j,0,...).
    for p in range(3, 18):
        one = (1,)*p
        for b in range(2, p):
            def P(v):
                return v[:-b]+(F(sum(v[-b:]), b),)*b

            def Q(v):
                return (0,)*(p-b)+v[-b:]

            directions = []
            for j in range(p-b+1, p+1):
                u = (1,)*(j-1)+(1-j,)+(0,)*(p-j)
                # Literal sum of the j-1 swaps in the natural representation.
                out = [0]*p
                for i in range(j-1):
                    moved = list(u)
                    moved[i], moved[j-1] = moved[j-1], moved[i]
                    out = [a+c for a, c in zip(out, moved)]
                assert tuple(out) == tuple(-x for x in u)
                assert all(sum(x*y for x, y in zip(u, w)) == 0 for w in directions)
                directions.append(u)

            def cutoff(v):
                result = [0]*p
                for w in directions:
                    coeff = F(sum(x*y for x, y in zip(w, v)), sum(x*x for x in w))
                    result = [a+coeff*x for a, x in zip(result, w)]
                return tuple(result)

            assert not any(Q(P(cutoff(one))))
            assert any(cutoff(P(Q(one))))
            counts["false_transfer_examples"] += 1
            for i in range(p):
                basis = tuple(int(i == k) for k in range(p))
                assert P(Q(basis)) == Q(P(basis))
                assert P(cutoff(basis)) == cutoff(P(basis))
                assert cutoff(cutoff(basis)) == cutoff(basis)
                counts["spectral_basis_checks"] += 1


def schur_coefficients():
    # Divide a bordered minor by its leading determinant through degree two.
    # This route uses no matrix inverse. Compare with the diagonal pivot formula.
    def det_series(m):
        n = len(m)
        ans = [0, 0, 0]
        for perm in permutations(range(n)):
            vec = [sgn(perm), 0, 0]
            for i, j in enumerate(perm):
                a, b = m[i][j]
                vec = [a*vec[0], a*vec[1]+b*vec[0], a*vec[2]+b*vec[1]]
            ans = [x+y for x, y in zip(ans, vec)]
        return ans

    for r in range(1, 6):
        for seed in range(17):
            diag = [1+(i+seed) % 4 for i in range(r)] + [seed % 3-1]
            m = [[(diag[i] if i == j else 0, ((i+1)*(seed+j+1)+j*j) % 7-3)
                  for j in range(r+1)] for i in range(r+1)]
            den = det_series([row[:-1] for row in m[:-1]])
            num = det_series(m)
            q = []
            for i in range(3):
                q.append(F(num[i]-sum(q[k]*den[i-k] for k in range(i)), den[0]))
            assert q[:2] == [diag[-1], m[r][r][1]]
            assert q[2] == -sum(F(m[r][i][1]*m[i][r][1], diag[i]) for i in range(r))
            counts["schur_coefficients"] += 1



def constants():
    for r in range(1, 1001):
        j = r//2
        ell = j+1
        assert 2*ell > r and 1000*r-9-80*r > 800*r
        # Bound 4^r by u^(-r) and (delta_j/r)^(2 ell) below by u^(2 ell).
        assert 800*r-r-8*(ell-1)-4 > 2*ell+1
        for R in (max(2, r), 3*r+1):
            arm = F(1, 100*R) if not j else 2*j-1+F(j, 10*R)
            assert r+arm+F(1, 100*R) <= 2*r-1+F(r, 10*R)
            counts["halving_steps"] += 1
    for K in range(5, 401):
        price = F(1, 100*K*K)
        eps = F(1, 10000*K)
        smoothing = F(1, K**20)
        assert 4*F(45, 100)*F(245, 1000)*price > (3*eps+F(1, 20*K))**2
        assert ((1+(price+smoothing/2)*K)/(F(1, 2)+F(1, 30*K))
                + F(1, 100*K) <= 2-F(1, 20*K))
        counts["endpoint_constants"] += 1
    for k in range(1, 80):
        a = tuple(F((k-i)**2, sum(j*j for j in range(1, k+1))) for i in range(k))
        trace = tuple(1-F(i % 7, 37) for i in range(k))
        prefix = tuple(sum(trace[:i+1]) for i in range(k))
        needed = tuple((v+F(9, 10))/2 for v in prefix)
        diff = tuple(a[i]-b for i, b in enumerate(a[1:]+(0,)))
        assert (sum(x*y for x, y in zip(needed, diff)) ==
                sum(x*y for x, y in zip(a, trace))/2+F(45, 100)*a[0])
        counts["prefix_summations"] += 1


if __name__ == "__main__":
    transfer_order()
    schur_coefficients()
    gaussian_checks()
    for size in range(2, 9):
        minors(size, 3)
        minors(size, 5)
    ordered_norm()
    shells()
    constants()
    assert counts["overlapping_nonzero_minors"] and counts["mixed_positive_norms"]
    print(json.dumps(counts, indent=2, sort_keys=True))

