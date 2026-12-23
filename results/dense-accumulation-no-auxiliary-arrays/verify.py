#!/usr/bin/env python3
"""Replay actual dirty-address schedules and exact interval ledgers."""
import hashlib
import itertools
import math
import json
import random

Z = (0, 0, 0, 0)
FORMULA = (
    (((0, 1), (3, 1)), ((0, 1), (3, 1)), ((0, 1), (3, 1))),
    (((2, 1), (3, 1)), ((0, 1),), ((2, 1), (3, -1))),
    (((0, 1),), ((1, 1), (3, -1)), ((1, 1), (3, 1))),
    (((3, 1),), ((2, 1), (0, -1)), ((0, 1), (2, 1))),
    (((0, 1), (1, 1)), ((3, 1),), ((0, -1), (1, 1))),
    (((2, 1), (0, -1)), ((0, 1), (1, 1)), ((3, 1),)),
    (((1, 1), (3, -1)), ((2, 1), (3, 1)), ((0, 1),)),
)
COUNTS = [0, 0, 0, 0]
HASH = hashlib.sha256()
SWAPS = [0, 0]
PIVOT = [0, 0]


def plus(x, y, sign, p):
    return tuple((a + sign * b) % p for a, b in zip(x, y))


def prod(x, y, p):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e+b*g) % p, (a*f+b*h) % p,
            (c*e+d*g) % p, (c*f+d*h) % p)


def quadrants(v, n):
    h = n // 2
    return tuple(tuple(v[(i+h*x)*n+j+h*y] for i in range(h) for j in range(h))
                 for x in range(2) for y in range(2))


def need(n):
    return 0 if n == 1 else 3*(n//2)**2 + need(n//2)


class Machine:
    def __init__(self, words, p, a_set, b_set, c_set, lender):
        self.words, self.p = words, p
        self.a, self.b, self.c = a_set, b_set, c_set
        self.allowed = c_set | lender

    def read(self, adr):
        return Z if adr is None else self.words[adr]

    def acc(self, adr, x, s):
        if adr is not None:
            assert adr in self.allowed
            self.words[adr] = plus(self.words[adr], x, s, self.p)
            COUNTS[2] += 1
        else:
            COUNTS[3] += 1

    def combine(self, target, banks, form, sign):
        for j, a in enumerate(target):
            for i, e in form:
                self.acc(a, self.read(banks[i][j]), sign*e)

    def update(self, x, y, t, n, loan, sign):
        assert len(loan) == need(n)
        if n == 1:
            self.acc(t[0], prod(self.read(x[0]), self.read(y[0]), self.p), sign)
            COUNTS[1] += 1
            return
        assert set(loan).isdisjoint(x + y + t)
        h = n//2
        w = h*h
        u, v, z, deeper = loan[:w], loan[w:2*w], loan[2*w:3*w], loan[3*w:]
        old = tuple(self.words[a] for a in loan)
        xs, ys, ts = quadrants(x, n), quadrants(y, n), quadrants(t, n)
        for cx, cy, cz in FORMULA:
            for i, k in cz:
                for a, b in zip(ts[i], z):
                    self.acc(a, self.read(b), -sign*k)
            for k in (1, -1):
                self.update(u, v, z, h, deeper, k)
                self.combine(u, xs, cx, 1)
                self.update(u, v, z, h, deeper, -k)
                self.combine(v, ys, cy, 1)
                self.update(u, v, z, h, deeper, k)
                self.combine(u, xs, cx, -1)
                self.update(u, v, z, h, deeper, -k)
                self.combine(v, ys, cy, -1)
                if k == 1:
                    for i, e in cz:
                        for a, b in zip(ts[i], z):
                            self.acc(a, self.read(b), sign*e)
            assert all(self.words[a] == q for a, q in zip(loan, old))
        COUNTS[0] += 1


    def scale(self, bank, s):
        if s == -1:
            for a in bank:
                assert a is not None and a in self.allowed
                self.words[a] = tuple(-x % self.p for x in self.words[a])

    def pivot_update(self, x, y, t, n):
        if n == 1:
            self.acc(t[0], prod(self.read(x[0]), self.read(y[0]), self.p), 1)
            PIVOT[0] += 1
            return
        assert set(x+y+t).issubset(self.allowed)
        xs, ys, ts = quadrants(x, n), quadrants(y, n), quadrants(t, n)
        for cx, cy, cz in FORMULA:
            i, a = cx[0]
            j, b = cy[0]
            k, w = cz[0]
            self.scale(xs[i], a)
            self.scale(ys[j], b)
            self.combine(xs[i], xs, cx[1:], 1)
            self.combine(ys[j], ys, cy[1:], 1)
            for dst, tcoef in cz[1:]:
                self.combine(ts[dst], ts, ((k, tcoef*w),), -1)
            self.scale(ts[k], w)
            self.pivot_update(xs[i], ys[j], ts[k], n//2)
            self.scale(ts[k], w)
            for dst, tcoef in cz[1:]:
                self.combine(ts[dst], ts, ((k, tcoef*w),), 1)
            self.combine(xs[i], xs, cx[1:], -1)
            self.combine(ys[j], ys, cy[1:], -1)
            self.scale(xs[i], a)
            self.scale(ys[j], b)
        PIVOT[1] += 1


def product(seq):
    n = 1
    for value in seq:
        n *= value
    return n


def permutation(words, bank, radices, start, end):
    digits = list(start)
    for pos, digit in enumerate(end):
        j = digits.index(digit)
        while j > pos:
            a, b = radices[digits[j-1]], radices[digits[j]]
            tail = product(radices[c] for c in digits[j+1:])
            prefix = len(bank)//(a*b*tail)
            p = [(v % b)*a + v//b for v in range(a*b)]
            seen = set()
            cycles = []
            for begin in range(a*b):
                cycle = []
                curr = begin
                while curr not in seen:
                    seen.add(curr)
                    cycle.append(curr)
                    curr = p[curr]
                if len(cycle) > 1:
                    cycles.append(cycle)
            for x in range(prefix):
                base = x*a*b*tail
                for c in cycles:
                    for high in c[1:]:
                        r, s = base + c[0]*tail, base + high*tail
                        for z in range(tail):
                            u, v = bank[r+z], bank[s+z]
                            words[u], words[v] = words[v], words[u]
                            SWAPS[0] += 1
            digits[j-1], digits[j] = digits[j], digits[j-1]
            j -= 1
            SWAPS[1] += 1
    assert tuple(digits) == end


def perm_tests():
    r = random.Random(261225)
    for _ in range(597):
        k = r.randrange(2, 6)
        sizes = tuple(r.randrange(2, 6) for _ in range(k))
        orig = tuple(range(k))
        final = tuple(r.sample(orig, k))
        seq = list(itertools.product(*(range(sizes[q]) for q in orig)))
        words = [-1] + seq[:] + [-2]
        bank = tuple(range(1, len(words)-1))
        permutation(words, bank, sizes, orig, final)
        assert words[0] == -1 and words[-1] == -2
        assert words[1:-1] == sorted(seq, key=lambda a: tuple(a[j] for j in final))
        permutation(words, bank, sizes, final, orig)
        assert words[1:-1] == seq


def run(shape, role, p, seed, n, major, one=False, pivot=False):
    dims = {"A": (shape[0], shape[1]), "B": (shape[1], shape[2]),
            "C": (shape[0], shape[2])}
    area = {name: m*k for name, (m, k) in dims.items()}
    assert area[role] == max(area.values())
    rng = random.Random(seed)
    words, addr, bands = [], {}, None
    for name in "ABC":
        m, k = dims[name]
        lookup = {}
        # The external data are genuinely in their prescribed major order.
        coords = ((i, j) for i in range(m) for j in range(k)) if major[name] == "r" else (
                  (i, j) for j in range(k) for i in range(m))
        outer, inner = (m, k) if major[name] == "r" else (k, m)
        start = len(words)
        for i, j in coords:
            lookup[i, j] = len(words)
            words.append(tuple(rng.randrange(p) for _ in range(4)))
        if name == role:
            assert outer > n
            split = n * max(1, (outer//n+1)//2) * inner
            bands = range(start, start+split), range(start+split, len(words))
        addr[name] = lookup
    top_need = 3*n*n + (0 if pivot else need(n))
    assert bands and all(len(r) >= top_need for r in bands)
    orig = tuple(words)
    aset, bset, cset = (set(addr[d].values()) for d in "ABC")
    mach = Machine(words, p, aset, bset, cset, set(addr[role].values()))
    q = n.bit_length()-1
    assert 2**q == n
    row, col = tuple(range(q)), tuple(range(q, 2*q))
    packed = tuple(itertools.chain.from_iterable(zip(row, col)))
    radices = (2,)*(2*q)

    def ix(i, j, order):
        digits = tuple(int(c) for c in f"{i:0{q}b}{j:0{q}b}")
        value = 0
        for t in order:
            value = value*2+digits[t]
        return value

    def natural(bank):
        return tuple(bank[ix(i, j, packed)] for i in range(n) for j in range(n))

    def tile(name, i, j):
        return tuple(addr[name].get((i+s, j+t)) for s in range(n) for t in range(n))

    def scan(name, bank, raw, sign, into_bank):
        assert set(bank).issubset(mach.allowed)
        order = row+col if major[name] == "r" else col+row
        permutation(words, bank, radices, packed, order)
        for offset in range(n*n):
            i, j = divmod(offset, n)
            other = raw[offset if major[name] == "r" else j*n+i]
            if into_bank:
                mach.acc(bank[offset], mach.read(other), sign)
            else:
                mach.acc(other, mach.read(bank[offset]), sign)
        permutation(words, bank, radices, order, packed)

    m, k, l = shape
    calls = list(itertools.product(*(range(0, d, n) for d in shape)))
    if one:
        calls = [calls[-1]]
    for i, k0, j in calls:
        views = tile("A", i, k0), tile("B", k0, j), tile("C", i, j)
        lender_tile = {a for a in views["ABC".index(role)] if a is not None}
        assert lender_tile
        band = next(t for t in bands if all(a in t for a in lender_tile))
        other = bands[1] if band is bands[0] else bands[0]
        loan = tuple(other[:top_need])
        if len(other) > top_need and (i//n+k0//n+j//n) % 2:
            loan = tuple(other[1:1+top_need])
        assert all(set(loan).isdisjoint(x) for x in views)
        before = tuple(words[a] for a in loan)
        w = n*n
        u, v, z, deeper = loan[:w], loan[w:2*w], loan[2*w:3*w], loan[3*w:]
        def child(sign):
            if pivot:
                mach.scale(u, sign)
                mach.pivot_update(natural(u), natural(v), natural(z), n)
                mach.scale(u, sign)
            else:
                mach.update(natural(u), natural(v), natural(z), n, deeper, sign)

        a, b, t = views
        scan("C", z, t, -1, False)
        for sign in (1, -1):
            child(sign)
            scan("A", u, a, 1, True)
            child(-sign)
            scan("B", v, b, 1, True)
            child(sign)
            scan("A", u, a, -1, True)
            child(-sign)
            scan("B", v, b, -1, True)
            if sign == 1:
                scan("C", z, t, 1, False)
        assert tuple(words[a] for a in loan) == before
        assert all(words[a] == orig[a] for a in aset | bset)
    out = []
    for i, j in itertools.product(range(m), range(l)):
        c = addr["C"][i, j]
        expected = orig[c]
        for x in range(k):
            if one and (i//n*n, x//n*n, j//n*n) != calls[0]:
                continue
            lft, rgt = (orig[addr["A"][i, x]], orig[addr["B"][x, j]])
            expected = plus(expected, prod(lft, rgt, p), 1, p)
        assert words[c] == expected
        out.extend(words[c])
    HASH.update(bytes(out))
    return m*l


def touch(lo, hi, width):
    assert lo < hi and width > 0
    return lo//width*width, ((hi+width-1)//width)*width


def lines():
    cases = 0
    checksum = 0
    for big, mid, small in itertools.product(range(1, 12), repeat=3):
        if not big >= mid >= small:
            continue
        for start in range(17):
            for length in range(1, 19):
                a, b = start, start+length
                d, e = touch(*touch(*touch(a, b, small), mid), big)
                count = (e-d)//big
                assert d <= a < b <= e
                assert count <= (length+big-1)//big + 6
                checksum += count
                cases += 1
    return cases, checksum


def ledgers():
    # Bound: |v(suffix i+1)|_infty <= mu_j + sum max v(intervening).
    rng = random.Random(261223)
    for count in range(2, 9):
        for _ in range(1_000):
            parts = [[rng.randrange(31) for _ in range(3)] for i in range(count)]
            v = lambda a: (a[1]+a[2], a[2]+a[0], a[0]+a[1])
            modes = list(map(v, parts))
            for i in range(count-1):
                for j in range(i+1, count):
                    suf = max(map(sum, zip(*modes[i+1:])))
                    res = max(map(sum, zip(*modes[j:])))
                    assert suf <= res + sum(map(max, modes[i+1:j]))


def bezout(a, b):
    g, h = abs(a), abs(b)
    sx, sy, tx, ty = 1, 0, 0, 1
    while h:
        q, rem = divmod(g, h)
        g, h = h, rem
        sx, tx = tx, sx-q*tx
        sy, ty = ty, sy-q*ty
    return g, sx*(-1 if a < 0 else 1), sy*(-1 if b < 0 else 1)


def apply_pair(y, j, a, b, c, d):
    x, z = y[0], y[j]
    y[0], y[j] = a*x+b*z, c*x+d*z


def gcd_controls():
    r = random.Random(261226)
    tests = 0
    for _ in range(5222):
        n = r.randrange(2, 9)
        coef = [r.randrange(-31, 32) for i in range(n)]
        data = [r.randrange(-51, 52) for i in range(n)]
        if not any(coef):
            continue
        x = coef[0]
        steps = []
        for j in range(1, n):
            y = coef[j]
            if x == 0 and y == 0:
                continue
            g, a, b = bezout(x, y)
            c, d = x//g, y//g
            assert a*c+b*d == 1
            steps.append((j, a, b, c, d))
            x = g
        g = x
        assert g == math.gcd(*coef) and g > 0
        left, out = data[:], coef[:]
        for j, a, b, c, d in steps:
            apply_pair(left, j, c, d, -b, a)
            apply_pair(out, j, a, b, -d, c)
        assert left[0]*g == sum(a*b for a, b in zip(coef, data))
        assert out == [g]+[0]*(n-1)
        for j, a, b, c, d in reversed(steps):
            apply_pair(left, j, a, -d, b, c)
            apply_pair(out, j, c, -b, d, a)
        assert left == data and out == coef
        tests += 1
    return tests


def main():
    outputs = 0
    specs = (((9, 12, 8), "A"), ((8, 12, 9), "B"), ((10, 7, 9), "C"),
             ((7, 7, 7), "A"), ((7, 7, 7), "B"), ((7, 7, 7), "C"))
    for j, (shape, role) in enumerate(specs):
        for p in (2, 101):
            order = dict(zip("ABC", ("rcr" if j % 2 else "crc")))
            outputs += run(shape, role, p, 20261223 + j, 2, order, pivot=(p == 101))
    for j, (shape, role, order) in enumerate(
            (((13, 16, 11), "A", "rrc"), ((11, 16, 13), "B", "ccr"),
             ((16, 7, 13), "C", "rcr"))):
        outputs += run(shape, role, 101, 20261242 + j, 4, dict(zip("ABC", order)),
                       one=True, pivot=(j != 1))
    perm_tests()
    ledgers()
    intervals, fills = lines()
    integer_gcd = gcd_controls()
    print(json.dumps({"arena_controls": COUNTS, "outputs": outputs,
                      "outputs_sha256": HASH.hexdigest(), "line_intervals": intervals,
                      "permutation_swaps": SWAPS, "digit_round_trips": 597, "unit_pivot_controls": PIVOT,
                      "integer_gcd_maps": integer_gcd,
                      "line_fill_sum": fills, "mode_profile_ledgers": 7000}, sort_keys=True))


if __name__ == "__main__":
    main()
