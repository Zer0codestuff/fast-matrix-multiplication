#!/usr/bin/env python3
"""Exact certificate for the skew CW4 square. Python 3.10+, standard library."""

import itertools
import json
from pathlib import Path


D = 25
R = 42
MODULUS = 0x11D
TERMS = [i for i in range(8) if MODULUS >> i & 1]


def gf_tables():
    # Build GF(2^8) by successive multiplication by z, verifying its order.
    cycle = []
    x = 1
    for _ in range(255):
        cycle.append(x)
        x <<= 1
        if x & 256:
            x ^= MODULUS
    assert x == 1 and set(cycle) == set(range(1, 256))
    logs = {x: j for j, x in enumerate(cycle)}
    mul = [bytes(cycle[(logs[x] + logs[y]) % 255] if x and y else 0
                 for y in range(256)) for x in range(256)]
    inv = [0] + [cycle[-logs[x] % 255] for x in range(1, 256)]
    return mul, inv


MUL, INV = gf_tables()


def target():
    s = {}
    for i in (1, 2):
        for a in itertools.permutations((0, i, i + 2)):
            sign = (-1) ** sum(a[j] > a[k] for j in range(3) for k in range(j + 1, 3))
            s[a] = sign
    t = {tuple(5 * i + j for i, j in zip(a, b)): u * v
         for a, u in s.items() for b, v in s.items()}
    assert len(t) == 144
    assert all(t[x] == t[tuple(sorted(x))] for x in t)
    return t


def jacobian_row(X, indices):
    row = bytearray(D * R)
    i, j, k = indices
    for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
        for s in range(R):
            row[a * R + s] ^= MUL[X[b][s]][X[c][s]]
    return bytes(row)


def solve(matrix, rhs):
    # Pivot on the first nonzero byte. The last byte is the right hand side.
    pivots = {}
    n = D * R
    for row, b in zip(matrix, rhs, strict=True):
        v = int.from_bytes(row + bytes([b]), "little")
        while v:
            j = ((v & -v).bit_length() - 1) // 8
            assert j < n
            c = (v >> (8 * j)) & 255
            if j in pivots:
                v ^= int.from_bytes(pivots[j].translate(MUL[c]), "little")
            else:
                pivots[j] = v.to_bytes(n + 1, "little").translate(MUL[INV[c]])
                break
        assert v, "Dependent Jacobian rows"
    y = bytearray(n)
    for j in sorted(pivots, reverse=True):
        row = pivots[j]
        b = row[n]
        for k in range(j + 1, n):
            b ^= MUL[row[k]][y[k]]
        y[j] = b
    for row, b in zip(matrix, rhs, strict=True):
        for a, c in zip(row, y, strict=True):
            b ^= MUL[a][c]
        assert b == 0
    return y


def digits(x):
    return [(x >> j) & 1 for j in range(8)]


def multiply(x, y, mod):
    # Independent arithmetic in (Z/mod)[z]/(z^8 + z^4 + z^3 + z^2 + 1).
    z = [0] * 15
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                z[i + j] += a * b
    for i in range(14, 7, -1):
        for j in TERMS:
            z[i + j - 8] -= z[i]
    return [a % mod for a in z[:8]]


def residual(X, mask, t, mod):
    pairs = {}
    for i, j, k in mask:
        if (i, j) not in pairs:
            pairs[i, j] = [multiply(x, y, mod) for x, y in zip(X[i], X[j])]
        values = [multiply(x, y, mod) for x, y in zip(pairs[i, j], X[k])]
        v = [sum(column) for column in zip(*values)]
        v[0] -= t.get((i, j, k), 0)
        yield [a % mod for a in v]


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for the replay.")
    cert = json.loads(Path(__file__).with_name("certificate.json").read_text())
    w, X = cert["weights"], cert["columns"]
    assert cert["field_modulus"] == MODULUS
    assert len(w) == D and all(type(a) is int for a in w)
    assert len(X) == D and all(len(row) == R for row in X)
    assert all(type(a) is int and 0 <= a < 256 for row in X for a in row)
    t = target()
    totals = {e: sum(w[i] for i in e)
              for e in itertools.combinations_with_replacement(range(D), 3)}
    zero = {e for e, value in totals.items() if not value}
    assert zero == {tuple(sorted(e)) for e in t} and len(zero) == 24
    mask = [e for e, value in totals.items() if value <= 0]
    assert len(mask) == 654
    print("ordered entries", len(t), "weight zero", len(zero), "negative", len(mask) - len(zero))
    J = [jacobian_row(X, e) for e in mask]
    Z = [[digits(x) for x in row] for row in X]
    # Check the signed target and explicitly lift it three times.
    for step in (2, 4, 8):
        rhs = []
        for v in residual(Z, mask, t, 2 * step):
            assert all(a in (0, step) for a in v)
            rhs.append(sum((a // step) << i for i, a in enumerate(v)))
        y = solve(J, rhs)
        if step == 2:
            print("Jacobian", len(J), "x", len(J[0]), "row rank", len(J))
        for i, row in enumerate(Z):
            for j, x in enumerate(row):
                row[j] = [a + step * b for a, b in zip(x, digits(y[i * R + j]))]
        print("lift modulo", 2 * step, "corrected variables", sum(a != 0 for a in y))
    assert not any(any(v) for v in residual(Z, mask, t, 16))
    print("PASS all 654 signed equations modulo 16")


if __name__ == "__main__":
    main()
