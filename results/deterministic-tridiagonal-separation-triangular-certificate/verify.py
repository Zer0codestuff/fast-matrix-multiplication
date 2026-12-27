#!/usr/bin/env python3
"""Deterministic diagonal ramp selection, with independent exact Sturm checks."""
import sys
if sys.flags.optimize != 0:
    raise SystemExit("Verification requires assertions. Remove -O or -OO.")

from fractions import Fraction as F
from math import ceil, isqrt, lcm
from random import Random


def ceilpow(n):
    return 1 << (n - 1).bit_length()


def floor_scaled(x, scale):
    return x.numerator * scale // x.denominator


def sturm_oracle(a, b, p):
    """Integer data in units q. Force every pivot to be nonzero."""
    qinv = 1 << p
    squares = [v*v for v in b]
    def count(x):
        pivot = a[0] - x or 1
        neg = int(pivot < 0)
        for i, b2 in enumerate(squares, 1):
            pivot = a[i] - x - b2 // pivot or 1
            neg += pivot < 0
        return neg
    out = []
    for k in range(len(a)):
        lo, hi = -4*qinv, 4*qinv
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if count(mid) <= k:
                lo = mid
            else:
                hi = mid
        out.append(lo)
    return sorted(out)


class Kernel:
    """Dyadic Cauchy sums. Sites use q^16, weights q^2, results q^16."""
    def __init__(self, sites, weights, p, k=1, leaf=None):
        self.p, self.k = p, k
        self.S = 1 << (16*p)
        self.leaf = p if leaf is None else leaf
        self.sites, self.weights = sites, weights
        self.cache = []
        self.root = self.build(0, len(sites), 0, 8*self.S)

    def build(self, i, j, c, r):
        if j-i <= self.leaf:
            return (i, j, c, r, (), None)
        assert r >= 2
        m = i
        while m < j and self.sites[m] < c:
            m += 1
        children = tuple(self.build(l, h, z, r//2)
                         for l, h, z in ((i, m, c-r//2), (m, j, c+r//2))
                         if l < h)
        self.cache.append(None)
        return (i, j, c, r, children, len(self.cache) - 1)

    def far(self, i, j, c, r, x, key):
        if self.cache[key] is None:
            coeff = [0] * (64*self.p)
            for s in range(i, j):
                z = self.sites[s] - c
                w = self.weights[s] << (78*self.p)
                for l in range(len(coeff)):
                    coeff[l] += w
                    w = w*z // r
            if self.k == 2:
                coeff = [(l+1)*v for l, v in enumerate(coeff)]
            self.cache[key] = coeff
        y = x-c
        val = 0
        for w in reversed(self.cache[key]):
            val = w + val*r // y
        return val*self.S**self.k // y**self.k

    def visit(self, node, x):
        i, j, c, r, children, key = node
        if not children:
            # One division per term. Keep 20p fractional bits for direct sums.
            return sum((self.weights[s] << ((18+16*self.k)*self.p)) //
                       (x-self.sites[s])**self.k for s in range(i, j)) << (60*self.p)
        if abs(x-c) >= 3*r:
            return self.far(i, j, c, r, x, key)
        return sum(self.visit(ch, x) for ch in children)

    def __call__(self, x):
        return self.visit(self.root, x) >> (64*self.p)


def arrow_oracle(a, b, p, leaf=None):
    """Balanced arrowhead recursion. No eigenvector matrix is formed."""
    Q, S = 1 << p, 1 << (16*p)
    unit = S // Q
    tol = Q*Q

    def rec(start, end):
        if end-start == 1:
            return [a[start]], [Q], [Q]
        m = (start+end)//2
        poles = []
        if m > start:
            d, first, last = rec(start, m)
            poles.extend((x, b[m-1]*v // Q or 1, f, 0)
                         for x, v, f in zip(d, last, first))
        if m+1 < end:
            d, first, last = rec(m+1, end)
            poles.extend((x, b[m]*v // Q or 1, 0, f)
                         for x, v, f in zip(d, first, last))
        poles.sort()
        sites = [(row[0]+i)*unit for i, row in enumerate(poles)]
        v = [row[1] for row in poles]
        vv = [u*u for u in v]
        secular = Kernel(sites, vv, p, 1, leaf)
        norm2 = Kernel(sites, vv, p, 2, leaf)
        row_sums = [Kernel(sites, [row[k]*row[1] for row in poles], p, 1, leaf)
                    for k in (2, 3)]
        roots, left, right = [], [], []
        for lo, hi in zip([-8*S]+sites, sites+[8*S]):
            while hi-lo > tol:
                x = (lo+hi)//2
                fx = a[m]*unit - x + secular(x)
                if abs(fx) <= 2*tol:
                    break
                if fx > 0:
                    lo = x
                else:
                    hi = x
            else:
                x = (lo+hi)//2
            roots.append(x // unit)
            length = isqrt((S+norm2(x))*S)
            assert length > 0
            for row, fn, at_center in zip((left, right), row_sums,
                                          (start == m, end-1 == m)):
                row.append(((S if at_center else 0)+fn(x))*Q // length)
        assert roots == sorted(roots)
        return roots, left, right

    return rec(0, len(a))[0]


def separate(diag, off, delta, oracle=sturm_oracle):
    """off contains (real, imaginary) pairs. Return the diagonal of E."""
    n = len(diag)
    assert n >= 2 and len(off) == n-1 and delta > 0
    N, M = ceilpow(n), ceilpow(8*n**3)
    delta = F(delta)
    scale = max(F(1), delta)
    tau = F(delta, scale)
    h = tau / (2*M*N)
    p = (ceil(F(2**14*N**5)/h) - 1).bit_length()
    Q = 1 << p
    assert h*Q >= 2**14*N**5
    assert Q*h < 2**15*N**5
    b = [isqrt(floor_scaled((r*r+i*i)/scale**2, Q*Q)) for r, i in off]
    cache = {}

    def value(j):
        if j not in cache:
            a = [floor_scaled(F(d, scale) + h*j*k, Q)
                 for k, d in enumerate(diag, 1)]
            lam = oracle(a, b, p)
            cache[j] = 2*sum((2*k-n-1)*x for k, x in enumerate(lam, 1))
        return cache[j]

    def diff(j):
        return value(j+1)-value(j)

    lo, hi = 0, M
    while hi-lo > 1:
        mid = (lo+hi)//2
        if diff(mid)-diff(mid-1) < Q*h/2:
            hi, lo = mid, mid-1
            break
        if 2*diff(mid) <= diff(lo)+diff(hi):
            hi = mid
        else:
            lo = mid
    assert diff(hi)-diff(lo) < Q*h*F(1, 2)
    return [F(k*hi, 2*M*N) for k in range(1, n+1)], len(cache), p


def certify(a, off, bits):
    """Simultaneously isolate every eigenvalue by exact strict inertia counts."""
    den = lcm(1 << bits, *(x.denominator for x in a),
              *(v.denominator for pair in off for v in pair))
    d = [int(x*den) for x in a]
    b2 = [int(r*den)**2+int(i*den)**2 for r, i in off]

    def below(x):
        # Split at zeros. For each block, omit zero determinants.
        flips = 0
        prev, cur, sign = 0, 1, 1
        for i, t in enumerate(d):
            if i and not b2[i-1]:
                prev, cur, sign = 0, 1, 1
            prev, cur = cur, (t-x)*cur - (b2[i-1]*prev if i else 0)
            if cur:
                new = 1 if cur > 0 else -1
                flips += new != sign
                sign = new
        return flips

    radius = max(abs(t) for t in d) + 2*(isqrt(max(b2))+1) + den
    radius = ceilpow((radius+den-1)//den)*den
    todo = [(-radius, radius, 0, len(a))]
    intervals = []
    while todo:
        lo, hi, first, stop = todo.pop()
        if hi-lo <= den >> bits:
            intervals.extend([(F(lo, den), F(hi, den))]*(stop-first))
            continue
        mid = (lo+hi)//2
        boundary = below(mid)
        assert first <= boundary <= stop
        if boundary > first:
            todo.append((lo, mid, first, boundary))
        if boundary < stop:
            todo.append((mid, hi, boundary, stop))
    intervals.sort()
    assert len(intervals) == len(a)
    return intervals


def examples():
    rng = Random(1559)
    yield "zero", [0]*32, [0]*31, F(1, 32)
    yield "Wilkinson", [F(abs(i), 16) for i in range(-13, 14)], [F(1, 16)]*26, F(1, 4096)
    yield "double well", [F(-1, 2)]+[F(1, 2)]*22+[F(-1, 2)], [F(1, 16)]*23, F(1, 8)
    yield "Toeplitz", [F(1, 8)]*31, [F(3, 8)]*30, F(1, 4)
    yield "tiny", [0]*16, [F(1, 2**180)]*15, F(1, 2**45)
    yield "blocks", [F(-1, 4), 0, F(1, 4)]*8, [F(1, 8), F(1, 8), 0]*7+[F(1, 8)]*2, F(1, 1000)
    yield "clusters", [F(i%3, 4) for i in range(48)], [F(1, 2**60)]*47, F(1, 16)
    yield "crossing", [F(-j, 128) for j in range(1, 17)], [0]*15, F(1, 2)
    yield "complex", [0]*13, [(F(3, 16), F(-1, 4))]*12, F(1, 7)
    yield "random", [F(rng.randint(-8, 8), 32) for _ in range(33)], [
        (F(rng.randint(-4, 4), 32), F(rng.randint(-4, 4), 32)) for _ in range(32)], F(1, 9)
    yield "large delta", [F(1, 2)]*5, [0]*4, F(177)
    yield "two", [0, 0], [0], F(1)


def main():
    checks = 0
    for name, a, b, delta in examples():
        a = list(map(F, a))
        b = [x if isinstance(x, tuple) else (F(x), F(0)) for x in b]
        n = len(a)
        assert all(abs(t)+sum(abs(r)+abs(i) for r, i in b[max(0,j-1):j+1]) <= 1
                   for j, t in enumerate(a))
        if name in ("Wilkinson", "double well"):
            original = certify(a, b, 106)
            upper = min(y[1]-x[0] for x, y in zip(original, original[1:]))
            assert upper < F(1, 2**60)
            print(f"{name} initial gap <= {float(upper):.4g}")
        for fn in (sturm_oracle, arrow_oracle):
            if fn == arrow_oracle and n > 16 and name not in ("Wilkinson", "blocks"):
                continue
            e, calls, p = separate(a, b, delta, fn)
            assert max(map(abs, e)) <= 1
            if name == "crossing":
                assert calls > 3 and e[0] != F(1, 64)
            target = delta/(256*n**4)
            bits = max(1, ceil(4/target).bit_length())
            spans = certify([t+delta*z for t, z in zip(a, e)], b, bits)
            gap = min(y[0]-x[1] for x, y in zip(spans, spans[1:]))
            assert gap > target
            print(f"{name:12} {fn.__name__:13} n={n:2} p={p:3} calls={calls:2} "
                  f"gap >= {float(gap):.5g}  bound={float(target):.3g}")
            checks += 1
    # Exercise far expansions with signed weights even on a small problem.
    p = 24
    Q, S = 1 << p, 1 << (16*p)
    sites = [i*S//32 for i in range(-16, 17)]
    weights = [(i-10)*Q*Q//16 for i in range(len(sites))]
    for k in (1, 2):
        kernel = Kernel(sites, weights, p, k, leaf=2)
        for x in (-3*S, 2*S, S//64, 1, S//2-1):
            exact = sum(F(w, Q**2)*F(S, x-d)**k for d, w in zip(sites, weights))
            assert abs(F(kernel(x), S)-exact) <= F(1, Q**14)
        assert any(entry is not None for entry in kernel.cache)
    print(f"PASS {checks} exact gap certificates and 10 kernel checks")


if __name__ == "__main__":
    main()
