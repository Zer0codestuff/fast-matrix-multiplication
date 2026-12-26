#!/usr/bin/env python3
"""Replay every exact physical tensor coefficient of the seven-block punctual cubic lift."""
import argparse
import hashlib
import itertools
import json

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")



def labels(n):
    m = n // 2
    table = []
    for mode in range(3):
        layer = []
        for i, j in itertools.product(range(n), repeat=2):
            if i >= 2*m or j >= 2*m:
                key = ('extra', mode, i, j)
            elif i < m <= j:
                key = ('P', i, j-m)
            elif j < m <= i:
                key = ('private', mode, i-m, j)
            elif i >= m and j >= m:
                key = ('pair', mode, i-m, j-m)
            else:
                key = ('pair', (mode-1) % 3, i, j)
            layer.append(key)
        table.append(layer)
    keys = sorted(set(itertools.chain.from_iterable(table)))
    lookup = {key: k for k, key in enumerate(keys)}
    return [[lookup[key] for key in layer] for layer in table], keys


def rank_sparse(rows, p):
    echelon = {}
    for raw in rows:
        a = {i: x % p for i, x in raw.items() if x % p}
        while a:
            lead = min(a)
            if lead not in echelon:
                inv = pow(a[lead], -1, p)
                echelon[lead] = {i: x*inv % p for i, x in a.items()}
                break
            c = a[lead]
            for i, x in echelon[lead].items():
                y = (a.get(i, 0) - c*x) % p
                if y:
                    a[i] = y
                else:
                    a.pop(i, None)
    return len(echelon)


def fixture(n):
    L, keys = labels(n)
    e = 3*n*n - 5*(n//2)**2
    assert len(keys) == e
    assert all(len(set(layer)) == n*n for layer in L)
    # Construct only from the actual multiplication monomial triples.
    moments = set()
    for i, j, k in itertools.product(range(n), repeat=3):
        moments.add(tuple(sorted((L[0][i*n+j], L[1][j*n+k], L[2][k*n+i]))))
    # Independent exhaustive all ordered physical coefficients, including zeros.
    nz = 0
    for A, B, C in itertools.product(range(n*n), repeat=3):
        i, j = divmod(A, n)
        j2, k = divmod(B, n)
        k2, i2 = divmod(C, n)
        expect = j == j2 and k == k2 and i == i2
        got = tuple(sorted((L[0][A], L[1][B], L[2][C]))) in moments
        assert got == expect, (n, A, B, C, expect, got)
        nz += got
    assert nz == n**3
    # Degree 1 x degree 2 pairing. All other nontrivial Hankel blocks
    # are its transpose and the unit <-> top-moment block.
    pair_id = {}
    H = [{} for k in keys]
    for mon in sorted(moments):
        for i in set(mon):
            a = list(mon)
            a.remove(i)
            j = pair_id.setdefault(tuple(a), len(pair_id))
            H[i][j] = 1
    ranks = {str(p): rank_sparse(H, p) for p in (2, 3, 5, 101)}
    if n % 2 == 0:
        diagonal = [i for i, key in enumerate(keys)
                    if key[0] == 'private' and key[-1] == key[-2]]
        assert len(diagonal) == 3*(n//2)
        assert all(sum(H[i].get(j, 0) for i in diagonal) % 2 == 0
                   for j in pair_id.values())
        assert ranks['2'] < e
    return {
        'n': n, 'ambient_affine_variables': e, 'degree_three_moments': len(moments),
        'ordered_tensor_coefficients_checked': n**6, 'ones': nz,
        'moments_sha256': hashlib.sha256(json.dumps(sorted(moments), separators=(',',':')).encode()).hexdigest(),
        'degree_1_2_modular_rank': ranks,
        'certified_hankel_quotient_length_over_Fp': {p: 2+2*r for p, r in ranks.items()},
        'uniform_upper_bound': 2+2*e,
    }


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--sizes', type=int, nargs='+', default=[2, 3, 4, 5, 6, 8])
    ns = ap.parse_args()
    assert ns.sizes and all(n >= 1 for n in ns.sizes)
    print(json.dumps({'fixtures': [fixture(n) for n in ns.sizes]}, indent=2))
