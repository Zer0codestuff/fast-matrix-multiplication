"""Independent integer and native-field coefficient checks, stdlib only."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json


@lru_cache(None)
def brute(n, w):
    if not w:
        return True
    return any(w[0] + w[j] >= n and brute(n, w[1:j] + w[j+1:])
               for j in range(1, len(w)))


def greedy(n, w):
    v = sorted(w)
    return all(v[i] + v[~i] >= n for i in range(len(v) // 2))


def layout(m, n, p, a, c, widths):
    """Emit coordinate wrappers; independent coefficient scatter below."""
    full = [(k, 0, n) for k, b in enumerate(widths) if b == n]
    proper = sorted((b, k) for k, b in enumerate(widths) if b < n)
    jobs = [[x] for x in full]
    for i in range(len(proper) // 2):
        b, k = proper[i]
        br, kr = proper[~i]
        assert b + br >= n
        jobs.append([(k, 0, b), (kr, b, n)])
    tiles = list(product(range(0, m, a), range(0, p, c)))
    assert len(jobs) == len(tiles)
    observed = Counter()
    for (r, s), calls in zip(tiles, jobs):
        for k, lo, hi in calls:
            assert hi - lo <= widths[k]
            for i, t, j in product(range(r, r+a), range(lo, hi), range(s, s+c)):
                observed[(i,t,t,j,i,j)] += 1
    count = 0
    for i, t, q, j, u, v in product(range(m), range(n), range(n),
                                    range(p), range(m), range(p)):
        assert observed[(i,t,q,j,u,v)] == int(t == q and i == u and j == v)
        count += 1
    return count


def times_binomial(poly, a, b, mod):
    out = Counter()
    for k, v in poly.items():
        out[k+a] += v
        out[k+b] -= v
    out = {k: (v % mod if mod else v) for k, v in out.items()}
    return {k: v for k, v in out.items() if v}


def contexts(n, d, widths):
    slots = [list() for _ in range(n)]
    remain, cur = n*d, 0
    for i, b in enumerate(widths, 1):
        for _ in range(min(b, remain)):
            slots[cur % n].append(i)
            cur += 1
            remain -= 1
    assert remain == 0
    assert all(len(set(g)) == len(g) == d for g in slots)
    return slots


def check_laurent(n, d, widths, mod):
    count = 0
    for g in contexts(n, d, widths):
        pairs = list(combinations(g, 2))
        den = {0: 1}
        for a,b in pairs:
            den = times_binomial(den, a, b, mod)
        v = min(den)
        quotient = {}
        for j, i in enumerate(g):
            pieces = {0: -1 if j % 2 else 1}
            for a,b in pairs:
                if i not in (a,b):
                    pieces = times_binomial(pieces, a, b, mod)
            quotient[i] = pieces
        for alpha, beta in product(range(d), repeat=2):
            k = d-1 + alpha-beta
            coef = Counter()
            for i in g:
                for q,vv in quotient[i].items():
                    coef[q+k*i] += vv
            def red(x):
                return x % mod if mod else x
            assert not any(red(c) for q,c in coef.items() if q < v)
            assert red(coef[v]) == red(den[v] * (alpha == beta))
            count += 1
    return count


def main():
    matching = 0
    for n in range(2, 9):
        for pairs in range(1, 5):
            for w in combinations_with_replacement(range(1, n), 2*pairs):
                assert greedy(n, w) == brute(n, w)
                matching += 1
    candidate_fail = (1,5,6,6)
    assert sum(candidate_fail) > 2*8 and not greedy(8, candidate_fail)
    exact = [
        (2, 8, 1, 1, 1, (2,4,4,6)),
        (4, 7, 3, 1, 3, (7,2,3,3,4,4,5)),
        (6, 8, 4, 2, 2, (2,2,2,3,3,3,5,5,5,6,6,6)),
    ]
    border = [(8,2,candidate_fail), (8,2,exact[0][-1]), (7,4,exact[1][-1])]
    for n in range(3, 9):
        # Volume-tight, growing ratio (2n−2)/n.
        border.append((n,n-1,(n-1,)*n))
        # Square target; D=n, with minimal padding of the final primitive.
        border.append((n,n,(n-1,)*(n+2)))
    totals = {str(mod): sum(check_laurent(*entry, mod) for entry in border)
              for mod in (0,2,3,5,7,11)}
    print(json.dumps({"matching_multisets":matching,
                      "integral_tensor_coefficients":sum(layout(*x) for x in exact),
                      "laurent_coefficients_per_field":totals,
                      "laurent_coefficients_total":sum(totals.values()),
                      "border_menu_count":len(border)}, indent=2))


if __name__ == "__main__":
    main()
