#!/usr/bin/env python3
"""Replay the literal integer circuit modulo primes; certificate is in README."""
import hashlib
import itertools
import json
import math


def transpose(a):
    return [list(row) for row in zip(*a)]


def mul(a, b, p):
    b = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) % p for col in b] for row in a]


def blocks(rows):
    return [list(itertools.chain(*row)) for block_row in rows for row in zip(*block_row)]


def rref(a, p, left_cols=None):
    a = [row[:] for row in a]
    nr, nc = len(a), len(a[0])
    r = 0
    for c in range(nc if left_cols is None else left_cols):
        j = next((j for j in range(r, nr) if a[j][c] % p), None)
        if j is None:
            continue
        a[r], a[j] = a[j], a[r]
        pivot = pow(a[r][c] % p, -1, p)
        a[r] = [x*pivot % p for x in a[r]]
        for j in range(nr):
            x = a[j][c] % p
            if j != r and x:
                a[j] = [(u-x*v) % p for u, v in zip(a[j], a[r])]
        r += 1
        if r == nr:
            break
    return r, a


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def inv(a, p):
    n = len(a)
    k, led = rref([left + right for left, right in zip(a, eye(n))], p, n)
    assert k == n and [r[:n] for r in led] == eye(n)
    return [r[n:] for r in led]


def scalar(a, s, p):
    return [[x*s % p for x in row] for row in a]


def comm(a, b, p):
    return [[(x-y) % p for x, y in zip(l, r)]
            for l, r in zip(mul(a, b, p), mul(b, a, p))]


def replay(n, prime):
    assert n >= 16 and n % 4 == 0
    s, q = n//2, 11*n//8-1
    d = 3*n*n - (n-s)**2
    p0 = q*(2*n+1)
    assert d > p0
    d0 = 1 + max(p0, math.factorial(d)*4**p0)
    d1 = n*(n-1)//2 + 2*n + 8
    b0 = 1 + max(d1*d0, n, 3*s, n*(n-1)//2)
    mm = prime-1
    ss = pow(4*d0, p0, mm)
    kk = pow(2, n*(n-1)//2 + 4*n, mm)*pow(n, 5, mm) % mm
    eta = (ss**2 + (d0 % mm)*ss*(q+1) + (d0 % mm)*kk + ss + (n+s)**3) % mm
    z = 1

    def value():
        nonlocal z
        out = pow(2, eta*z % mm, prime)
        z = z*b0 % mm
        return out

    def rect(m, n):
        return [[value() for _ in range(n)] for _ in range(m)]

    a = [value() for _ in range(n)]
    assert len(set(a)) == n
    lower = [[value() if j < i else int(i == j) for j in range(n)] for i in range(n)]
    upper = [[value() if j > i else int(i == j) for j in range(n)] for i in range(n)]
    change = mul(lower, upper, prime)
    ci = inv(change, prime)
    r = rect(n, n)
    u = rect(n, s)
    w = rect(n, s-1)
    b = [value() for _ in range(n)]
    v = [[-sum(ui[j+1]*wi[j] for j in range(s-1)) % prime]
         + [ui[0]*x % prime for x in wi] for ui, wi in zip(u, w)]
    m = mul(u, transpose(v), prime)
    assert all(m[i][i] == 0 for i in range(n))
    assert rref(m, prime)[0] == s
    assert rref([row[:s] for row in m[:s]], prime)[0] == s
    delta = math.prod(a[i]-a[j] for i in range(n) for j in range(i+1, n)) % prime
    dc = [[a[i]*ci[i][j] % prime for j in range(n)] for i in range(n)]
    bprime = [[m[i][j]*pow((a[i]-a[j]) % prime, -1, prime) % prime
               if i != j else b[i] for j in range(n)] for i in range(n)]
    first = scalar(r, delta, prime)
    second = mul(mul(change, dc, prime), first, prime)
    third = mul(mul(mul(change, bprime, prime), ci, prime), first, prime)
    firsti = inv(first, prime)
    ax, bx = mul(second, firsti, prime), mul(third, firsti, prime)
    cmp = comm(ax, bx, prime)
    assert cmp == mul(mul(change, m, prime), ci, prime)
    zmat = [[0]*n for _ in range(n)]
    minus = lambda a: scalar(a, -1, prime)
    koszul = blocks([[zmat, minus(third), second],
                     [third, zmat, minus(first)],
                     [minus(second), first, zmat]])
    kr = rref(koszul, prime)[0]
    assert kr == 2*n+s
    checksum = hashlib.sha256(json.dumps([first, second, third], separators=(',', ':')).encode()).hexdigest()
    return dict(n=n, prime=prime, commutator_rank=s, koszul_matrix_rank=kr,
                strongest_koszul_bound=kr//2,
                border_bound_from_proof=q+1, tensor_sha256=checksum)


if __name__ == '__main__':
    data = [replay(n, p) for n in (16, 20, 24, 32)
            for p in (1000000007, 1000000009)]
    print(json.dumps(data, indent=2))
