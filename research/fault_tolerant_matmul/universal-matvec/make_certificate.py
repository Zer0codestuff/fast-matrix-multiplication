#!/usr/bin/env python3
"""Build a division-free online encoder via exact offline integer elimination."""
from fractions import Fraction
from itertools import combinations
from math import gcd
from random import Random
import json
from pathlib import Path


def monomials(h, d):
    return [g for g in range(1 << h) if g.bit_count() <= d]


def map_rows(h, d, t, masks):
    L, R = monomials(h, h-d-t-1), monomials(h, d)
    D = []
    for mask in masks:
        pts = [g for g, w in enumerate(mask) if w]
        W = [sum(mask[g] for g in pts if q & g == q) for q in range(1 << h)]
        D.extend([W[s | q] for s in L] for q in R)
    return D


def select_mod2(D):
    bits = [sum((D[i][j] & 1) << i for i in range(len(D)))
            for j in range(len(D[0]))]
    pivots = {}
    cols = []
    for j, v in enumerate(bits):
        while v:
            p = v.bit_length()-1
            if p not in pivots:
                pivots[p] = v
                cols.append(j)
                break
            v ^= pivots[p]
    return cols


def minor(D, cols):
    return [[row[j] for j in cols] for row in D]


def det(A):
    B = [list(row) for row in A]
    size = len(B)
    last, sign = 1, 1
    for i in range(size-1):
        p = next((p for p in range(i, size) if B[p][i]), None)
        if p is None:
            return 0
        if p != i:
            B[i], B[p] = B[p], B[i]
            sign = -sign
        k = B[i][i]
        for j in range(i+1, size):
            v = B[j][i]
            for z in range(i+1, size):
                w = B[j][z]*k - v*B[i][z]
                B[j][z] = w // last
                assert B[j][z]*last == w
            B[j][i] = 0
        last = k
    return sign*B[-1][-1]


def xgcd(a, b):
    x, y = 1, 0
    u, v = 0, 1
    while b:
        q, r = divmod(a, b)
        a, b = b, r
        x, u = u, x-q*u
        y, v = v, y-q*v
    return (a, x, y) if a >= 0 else (-a, -x, -y)


def adj(A, determinant):
    r = len(A)
    B = [[Fraction(x) for x in row] + [Fraction(j == i) for j in range(r)]
         for i, row in enumerate(A)]
    for i in range(r):
        p = next(j for j in range(i,r) if B[j][i])
        B[i], B[p] = B[p], B[i]
        u = B[i][i]
        B[i] = [x/u for x in B[i]]
        for j in range(r):
            if j != i and (v := B[j][i]):
                B[j] = [x-v*y for x,y in zip(B[j], B[i])]
    C = [[x*determinant for x in row[r:]] for row in B]
    assert all(x.denominator == 1 for row in C for x in row)
    return [[int(x) for x in row] for row in C]


def find():
    h,d,t,m = 7,2,1,2
    b = len(monomials(h,d))
    a = len(monomials(h,h-d-t-1))
    r = m*b
    for seed in range(200):
        rng = Random(seed)
        masks = [[rng.getrandbits(1) for _ in range(1<<h)] for _ in range(m)]
        D = map_rows(h, d, t, masks)
        basis = select_mod2(D)
        if len(basis) != r:
            continue
        rem = sorted(set(range(a))-set(basis))
        stream = [basis]
        stream.extend(sorted(set(basis)-{j}|{k}) for j,k in zip(basis,rem))
        stream.extend(sorted(rng.sample(range(a),r)) for _ in range(35))
        g = 0
        witness = []
        for cols in stream:
            value = det(minor(D, cols))
            if gcd(g, value) == g:
                continue
            g, x, y = xgcd(g, value)
            witness = [(c,e,z*x) for c,e,z in witness] + [(cols,value,y)]
            if g == 1:
                break
        if g != 1:
            continue
        R = [[0]*r for _ in range(a)]
        for cols,value,w in witness:
            J = adj(minor(D, cols), value)
            for i,c in enumerate(cols):
                for j in range(r):
                    R[c][j] += w*J[i][j]
        assert all(sum(x*y for x,y in zip(row,col)) == (i==j)
                   for i,row in enumerate(D) for j,col in enumerate(zip(*R)))
        return {"h":h,"d":d,"t":t,"m":m,"seed":seed,"masks":masks,
                "minor_witness":[{"columns":c,"determinant":e,"multiplier":z}
                                 for c,e,z in witness],
                "right_inverse":R}
    raise RuntimeError("Increase seeded trial range")


if __name__ == '__main__':
    data = find()
    path = Path(__file__).with_name('matvec-2x29.json')
    path.write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(f'{path.name}: seed {data["seed"]}, {len(data["minor_witness"])} maximal minors',
          [x['determinant'] for x in data['minor_witness']])
