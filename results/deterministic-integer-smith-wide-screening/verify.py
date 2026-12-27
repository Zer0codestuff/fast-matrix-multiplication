"""Wide screening, delayed actions and truncated joins. Exact, small-scale replay.
Adapted from deterministic-integer-smith-adaptive-triangular/verify.py at 17b206551."""
if not __debug__:
    raise SystemExit("Assertions required. Run python3 -IB verify.py")

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm, prod
from random import Random

stats = Counter()


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return [list(row) for row in zip(*a, strict=True)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mv(a, x):
    return [dot(row, x) for row in a]


def mm(a, b):
    return tr([mv(a, col) for col in tr(b)])


def add(x, y, k=1):
    return [a+k*b for a, b in zip(x, y, strict=True)]


def plus(a, b, k=1):
    return [add(x, y, k) for x, y in zip(a, b, strict=True)]


def ints(x):
    assert all(t.denominator == 1 for t in x)
    return list(map(int, x))


def frac(x):
    return [t % 1 for t in x]


def order(x):
    return lcm(*(t.denominator for t in x))


def mod(x, q):
    return [t.numerator * pow(t.denominator, -1, q) % q for t in x]


def det(a):
    if not a:
        return 1
    return sum((-1)**i * v * det([row[:i]+row[i+1:] for row in a[1:]])
               for i, v in enumerate(a[0]) if v)


def inv(a):
    n = len(a)
    x = [[F(y) for y in row+e] for row, e in zip(a, eye(n))]
    for j in range(n):
        pos = next(i for i in range(j, n) if x[i][j])
        x[pos], x[j] = x[j], x[pos]
        x[j] = [y / x[j][j] for y in x[j]]
        for i in range(n):
            if i != j:
                x[i] = add(x[i], x[j], -x[i][j])
    return [row[n:] for row in x]


def minors(a):
    out, prev = [], 1
    for j in range(1, len(a)+1):
        g = gcd(*(det([[a[i][k] for k in cols] for i in rows])
                  for rows in combinations(range(len(a)), j)
                  for cols in combinations(range(len(a)), j)))
        if not g:
            return out+[0]*(len(a)-len(out))
        assert not g % prev
        out.append(g//prev)
        prev = g
    return out


def snf(a):
    """Integer Smith with both transforms by Euclidean elimination."""
    m, n = len(a), len(a[0])
    x, u, v = [row[:] for row in a], eye(m), eye(n)
    for k in range(min(m, n)):
        while True:
            nz = [(abs(x[i][j]), i, j) for i in range(k, m)
                  for j in range(k, n) if x[i][j]]
            if not nz:
                break
            _, i, j = min(nz)
            for b in (x, u):
                b[k], b[i] = b[i], b[k]
            for b in (x, v):
                for row in b:
                    row[k], row[j] = row[j], row[k]
            if x[k][k] < 0:
                for b in (x, u):
                    b[k] = [-t for t in b[k]]
            d = x[k][k]
            for i in range(k+1, m):
                q = x[i][k]//d
                for b in (x, u):
                    b[i] = add(b[i], b[k], -q)
            for j in range(k+1, n):
                q = x[k][j]//d
                for b in (x, v):
                    for row in b:
                        row[j] -= q*row[k]
            if any(x[i][k] for i in range(k+1, m)) or any(x[k][k+1:]):
                continue
            bad = next((i for i in range(k+1, m)
                        if any(t % d for t in x[i][k+1:])), None)
            if bad is None:
                break
            for b in (x, u):
                b[k] = add(b[k], b[bad])
    assert mm(mm(u, a), v) == x
    assert all(i == j or not t for i, row in enumerate(x) for j, t in enumerate(row))
    return u, [x[i][i] if i < m else 0 for i in range(n)], v


def kernel(a, q):
    _, d, v = snf(a)
    return [frac([F(x, gcd(t, q)) for x in col])
            for t, col in zip(d, tr(v)) if gcd(t, q) > 1]


def solve(a, b, q):
    u, d, v = snf(a)
    y = mv(u, b)
    z = []
    for t, val in zip(d, y):
        g = gcd(t, q)
        assert val % g == 0
        z.append(val//g * pow(t//g, -1, q//g) % (q//g))
    x = mod(mv(v, z), q)
    assert mod(mv(a, x), q) == mod(b, q)
    return x


def bezout(v, d):
    g, row = d, []
    for x in v:
        a, b, c, e, r, s = g, x, 1, 0, 0, 1
        while b:
            q = a//b
            a, b, c, e, r, s = b, a-q*b, e, c-q*e, s, r-q*s
        sign = 1 if a > 0 else -1
        row = [(sign*c*y) % d for y in row]+[sign*r % d]
        g = abs(a)
    assert g == 1 and dot(row, v) % d == 1
    return row


def idem(m, t):
    f = gcd(m, pow(t, m.bit_length(), m))
    return (m//f)*pow(m//f, -1, f) % m


def prime(d):
    p = 3
    while d % p == 0 or any(p % j == 0 for j in range(2, p)):
        p += 2
    return p


def peel(a, start=1):
    # A smaller starting precision forces multiple rounds on tiny inputs.
    n = len(a)
    N = n*(2*n*max(1, max(abs(t) for row in a for t in row))-1).bit_length()
    c, s, w = [row[:] for row in a], 0, start
    primary = [1]*n
    while 3**s <= 2**N:
        assert det(a) == 3**s * det(c)
        idx = range(n)
        i, j = next((i, j) for r in reversed(range(n+1))
                    for i in combinations(idx, r) for j in combinations(idx, r)
                    if det([[c[h][k] for k in j] for h in i]) % 3)
        f = n-len(i)
        if not f:
            assert det(c) % 3
            assert primary == [gcd(3**s, d) for d in minors(a)]
            stats['primary lists'] += 1
            return c, s
        assert f*w <= 2*N
        e = eye(n)
        b = [row+[int(k == t) for t in idx if t not in i] for k, row in enumerate(c)]
        b += [e[t]+[0]*f for t in idx if t not in j]
        assert det(b) % 3
        q = 3**w
        bank = [mod(row[n:], q) for row in inv(b)]
        x, W = bank[:n], bank[n:]
        assert all(t % 3 == 0 for row in W for t in row)
        _, diag, v = snf(W)
        cols = list(reversed(list(zip(map(lambda t: gcd(t, q), diag), tr(mm(x, v))))))
        row_orders = [1]*(n-f)+sorted(d for d, _ in cols)
        primary = [t*d for t, d in zip(primary, row_orders)]
        out, piv = [row[:] for row in c], []
        for d, col in cols:
            assert d >= 3
            for k, y in piv:
                col = add(col, y, -col[k])
            k = next(k for k in idx if col[k] % 3)
            col = [t*pow(col[k], -1, q) % q for t in col]
            piv.append((k, col))
            num = mod(col, d)
            assert all(num[l] == int(k == l) for l, _ in piv)
            for row, z in zip(out, mv(c, num)):
                assert z % d == 0
                row[k] = z//d
            while d > 1:
                s += 1
                d //= 3
        assert det(a) == 3**s*det(out)
        c, w = out, 2*w
        stats['peeling rounds'] += 1
    assert det(a) == 0
    return None, s


def lift(a, p):
    n = len(a)
    ai = inv(a)
    h = max(1, max(abs(t) for row in a for t in row))
    X = p
    while X < (2*n*h)**4:
        X *= p

    def center(b):
        return [[(t+X//2) % X-X//2 for t in mod(row, X)] for row in b]

    def div(b):
        return [ints([F(t, X) for t in row]) for row in b]

    d = base = center(ai)
    j = 1
    r = div(plus(eye(n), mm(a, d), -1))
    # Materialize the implicit lift only for the finite check.
    while j < 3 or X**j <= (2*n*h)**(2*n):
        rr = mm(r, r)
        c = center(mm(base, rr))
        d = plus(mm(d, plus(eye(n), r, X**j)), c, X**(2*j))
        j = 2*j+1
        r = div(plus(rr, mm(a, c), -1))
        assert mm(a, d) == plus(eye(n), r, -X**j)
        assert max(abs(t) for row in r for t in row) <= n*h
        assert max(abs(t) for row in d for t in row) <= X**j
    y = mm(ai, r)
    assert plus(d, y, X**j) == ai
    assert all(order(row) == 1 for row in mm(y, a))
    assert max(abs(t) for row in y for t in row) <= 2
    return y, X**j


def recover(res, Q, C, D):
    out = []
    for t in res:
        # Euclidean convergents of t/Q.
        a, b, u, v = Q, t, 0, 1
        while b and abs(v) <= D:
            k = a//b
            a, b, u, v = b, a-k*b, v, u-k*v
        if not b and abs(v) <= D:
            a, u = b, v
        if not u or abs(u) > D or gcd(u, Q) != 1 or abs(a) > C*abs(u):
            return None
        out.append(F(a, u))
    return out if order(out) <= D else None


class Epoch:
    def __init__(self, a, p):
        self.base = a
        self.n = len(a)
        self.p = p
        self.y, self.scale = lift(a, p)
        self.updates = []

    def query(self, c, w, row=False):
        n = self.n
        D = 2**w
        C = 2*n*max(1, *map(abs, c))+len(self.updates)
        H = max(abs(t) for line in self.base for t in line)
        Q = self.p
        while Q <= max(2*C*D*D, 2*n*H*C*D):
            Q *= self.p
        if row:
            y = mv(tr(self.y), c[:n])
            for a, z in self.updates:
                y = add(y, frac([dot(c[:len(a)], a)*v for v in z]))
            assert order(mv(tr(self.base), y)) == 1
            top, bottom = y, []
        else:
            y = mv(self.y, c)+[0]*len(self.updates)
            for a, z in self.updates:
                t = dot(z, c) % 1
                y[:len(a)] = add(y[:len(a)], frac([v*t for v in a]))
            top, bottom = y[:n], frac(y[n:])
            y = top+bottom
        assert frac(y) == frac(mv(tr(self.truth) if row else self.truth, c))
        got = recover(mod(top, Q), Q, C, D)
        if got is not None:
            got += bottom
            if order(got) > D:
                got = None
        assert (got is not None) == (order(y) <= D)
        if got is not None:
            assert got == y
        stats['row tests' if row else 'column tests'] += 1
        if self.updates:
            stats['corrected queries'] += 1
        return None if got is None else frac(got)

    def promote(self, g):
        depth = 0
        while True:
            d = order(g)
            u = [(-t) % d for t in bezout(ints([d*x for x in g]), d)]
            w = 2*(d-1).bit_length()
            z = self.query(u, w, True)
            if z is not None:
                assert order(z) % d == 0
                return g, u, z
            stats['promotions'] += 1
            depth += 1
            stats['promotion depth'] = max(stats['promotion depth'], depth)
            while z is None:
                w *= 2
                z = self.query(u, w, True)
            e = order(z)
            c = bezout(ints([e*t for t in z]), e)
            w = (e-1).bit_length()
            g = self.query(c, w)
            while g is None:
                w *= 2
                g = self.query(c, w)
            assert order(g) % e == 0 and order(g) > d*d

def balance(R, col, lattice=False):
    """Append to unit upper R. Use approximate solves at prescribed splits."""
    j = len(col)
    size = 1 << max(1, j.bit_length())
    grid = 1 << (100*size.bit_length()**2)
    y = list(map(F, col))

    def rnd(t):
        return F(round(t*grid), grid)

    def visit(lo, hi):
        if hi-lo == 1:
            return
        mid = (lo+hi)//2
        if j < mid:
            visit(lo, mid)
            return
        visit(mid, hi)
        sol = [F(0)]*j
        for i in reversed(range(mid, j)):
            sol[i] = rnd(rnd(y[i])-dot(list(map(rnd, R[i][i+1:])), sol[i+1:]))
        for i in reversed(range(lo, mid)):
            target = rnd(dot(list(map(rnd, R[i][mid:])), sol[mid:]))
            shift = round(target-rnd(y[i]))
            y[i] += shift
            if lattice:
                for k in range(i):
                    y[k] += shift*R[k][i]
            stats['nonzero shifts'] += bool(shift)
        if mid < j:
            old = [row[mid:] for row in R[mid:]]
            true = mv(inv(old), y[mid:])
            assert all(abs(y[i]-dot(R[i][mid:], true)) <= 1 for i in range(lo, mid))

    visit(0, size)
    R = [row+[z] for row, z in zip(R, y)]+[[0]*j+[1]]
    assert max(abs(x) for row in R+inv(R) for x in row) <= size**size.bit_length()
    return R, y


def delayed(mat, actions, q):
    if not actions:
        return mat
    h = len(mat)+len(actions)
    U = [u+[0]*(h-len(u)) for a, u in actions]
    V = tr([a+[0]*(h-len(a)) for a, u in actions])
    Y = mat+[[0]*len(mat[0]) for _ in actions]
    lower = [[int(i == j)-(x if j < i else 0) for j, x in enumerate(row)]
             for i, row in enumerate(mm(U, V))]
    if lower != eye(len(actions)):
        stats['nonzero triangle'] += 1
    T = [mod(row, q) for row in mm(inv(lower), mm(U, Y))]
    out = [mod(row, q) for row in plus(Y, mm(V, T))]
    for a, u in actions:
        c = mv(tr(mat), u)
        mat = [mod(add(row, c, t), q) for row, t in zip(mat+[[0]*len(c)], a)]
    assert mat == out
    stats['delayed actions'] += 1
    return out


def truncate(mat, q, k):
    def split(M):
        U, diag, V = snf(M)
        plans = []
        for d0, u, num in zip(diag, U, tr(mm(M, V))):
            d = q//gcd(q, d0)
            if d > 1:
                f = pow(d0//gcd(q, d0), -1, d)
                g = frac([F(t, q) for t in num])
                assert order(g) == d
                plans.append((g, [-t*f % d for t in u]))
        for i, (g, u) in enumerate(plans):
            assert all((dot(u, y)+F(int(i == j), order(g))) % 1 == 0
                       for j, (y, _) in enumerate(plans) if j >= i)
        return plans

    def rec(M):
        w = len(M[0])
        direct = split(M)
        if w <= k:
            return direct
        halves = rec([row[:w//2] for row in M])+rec([row[w//2:] for row in M])
        if not halves:
            assert not direct
            return []
        short = split(tr([ints([q*t for t in g]) for g, _ in halves]))[:k]
        assert [order(g) for g, _ in short] == [order(g) for g, _ in direct[:k]]
        if len(direct) > k:
            stats['truncations'] += 1
        return short
    return rec(mat)


def bucket_product(A, B, orders, h=2):
    def size(z):
        u = h
        while u < abs(z).bit_length():
            u *= 2
        return u

    assert all(f % d == 0 for d, f in zip(orders, orders[1:]))
    out = [[0]*len(A) for _ in orders]
    for w in sorted(set(map(size, orders))):
        ids = [j for j, t in enumerate(orders) if size(t) == w]
        q = orders[ids[-1]]
        left = [[v if abs(v) < q else v % q for v in col] for col in tr(A)]
        lengths = [max(map(size, col)) for col in left]
        for u in sorted(set(lengths)):
            sub = [i for i, t in enumerate(lengths) if t == u]
            digits, where = [], []
            for j in ids:
                for shift in range(0, w, u):
                    digits.append([((B[i][j] % orders[j]) >> shift) % (1 << u)
                                   for i in sub])
                    where.append((j, shift))
            partial = tr(mm(tr([left[i] for i in sub]), tr(digits)))
            for (j, shift), col in zip(where, partial, strict=True):
                out[j] = mod(add(out[j], col, 1 << shift), orders[j])
            stats['bucket products'] += 1
    assert out == [mod(col, t) for col, t in zip(tr(mm(A, B)), orders)]
    return tr(out)


def arithmetic():
    orders = [1, 2, 6, 12, 72, 72, 72*2**35, 72*2**88*13]
    A = [[(-1)**(i+j)*(2**(j*j)+i) for j in range(9)] for i in range(5)]
    B = [[(i+1)*t//13-5 for t in orders] for i in range(9)]
    for h in (1, 2, 7, 64):
        bucket_product(A, B, orders, h)
    for a, p in (([[2, -3], [1, 2]], 3), ([[3, 1, 0], [1, 2, 2], [4, 0, 1]], 5)):
        n = len(a)
        ai = inv(a)
        X = p**12

        def center(mat):
            return [[(v+X//2) % X-X//2 for v in mod(row, X)] for row in mat]

        def divide(mat):
            return [ints([F(v, X) for v in row]) for row in mat]

        first = center(ai)
        r = divide(plus(eye(n), mm(a, first), -1))
        levels = []
        j = 1
        for _ in range(4):
            rr = mm(r, r)
            c = center(mm(first, rr))
            levels.append((j, r, c))
            r = divide(plus(rr, mm(a, c), -1))
            j = 2*j+1
        for Q in (p, p**17, X**8, X**j):
            def red(mat):
                return [mod(row, Q) for row in mat]

            def short_times_long(left, right):
                data = red(right)
                z = [[0]*n for _ in range(n)]
                for shift in range(0, Q.bit_length(), 4):
                    block = [[(t >> shift) % 16 for t in row] for row in data]
                    z = plus(z, mm(left, block), 1 << shift)
                return red(z)

            def apply(idx, bank):
                if idx < 0:
                    return short_times_long(first, bank)
                t, old, c = levels[idx]
                next_bank = red(plus(bank, short_times_long(old, bank), pow(X, t, Q)))
                return red(plus(apply(idx-1, next_bank), short_times_long(c, bank),
                                pow(X, 2*t, Q)))

            assert apply(len(levels)-1, r) == red(mm(ai, r))
            stats['wide recurrence'] += 1


def ledger():
    # 8a^2+4a-3=0 brackets the continuous minimum.
    lo, hi = F('.4114378'), F('.4114379')
    assert 8*lo**2+4*lo < 3 < 8*hi**2+4*hi
    assert 2+hi+F(1,4)/(1+hi) < F('2.588563')
    for a, ell, tau, vec, wide, target in [
            (F('.4114'), F('.33'), F('2.2501'), F('2.0001'), F('2.5887'), F('2.589')),
            (F('.342'), F('.297'), F('2.372'), F('2.0015'), F('2.659'), F('2.670'))]:
        b, c = 1-a, 1-ell
        if tau < F('2.3'):
            assert a < F('.5') and 2+a+1/(4*(1+a)) < wide
        else:
            assert a <= F('.35') and F('2.536')+(a-F('.2'))*F('.259')/F('.3') < wide
        assert b <= c and max(wide, vec+b, 2+b, 2+a+b*(tau-2),
                              2+a+c*(tau-2), tau+ell, 3*c+ell, 1+2*c,
                              1+c*tau, 1+c*(target-1)) < target


def extra():
    arithmetic()
    replay([[4, 0], [0, 8]], 3, 2, 2)
    # Orders with overlapping groups, p-powers and noncoprime interactions.
    for q in (4, 12, 72, 210):
        for k in (1, 2, 3):
            truncate([[1, 0, 0, 0, 2, 3, 5], [0, 1, 0, 0, 4, 5, 6],
                      [0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 1, 1, 0, 3]], q, k)
    # Three nodes in one level. The second mixes labels from the first.
    mixed = [[int(i == j)*d for j in range(6)]
             for i, d in enumerate((3, 4, 3, 4, 5, 7))]
    mixed[0][2], mixed[1][3] = 3, -4
    replay(mixed, 3, 1, 1)
    assert stats['nonzero triangle']
    delayed([[2, 3], [4, 1]], [([1, 2, -3], [2, 0]),
                                ([-1, 4, 1, -6], [1, 0, 1])], 12)
    replay([[3, 0, 0, 0], [0, 4, 0, 0], [0, 0, 5, 0], [0, 0, 0, 7]], 3, 1, 1)
    replay([[3**16, 1, 0], [0, 7, 0], [0, 0, 2]], 2, 1, 1)
    replay([[2, 0, 0], [0, 3, 0], [0, 0, 5]], 2, 3, 1)


class Quotient:
    def __init__(self, a, p):
        self.a = self.b = a
        self.n, self.p = len(a), p
        self.R = eye(self.n)
        self.ds = []

    def remove(self, g, u):
        d = order(g)
        self.ds.append(d)
        self.R, col = balance(self.R, [-v for v in g])
        v = ints([-d*x for x in col])
        assert (1+dot(u, v)) % d == 0
        newcol = ints(mv(self.b, [-t for t in col]))
        new = [row+[t] for row, t in zip(self.b, newcol)] + [u+[(1+dot(u, v))//d]]
        assert det(self.b) == d*det(new)
        self.b = new
        stats['deletions'] += 1
        return v+[-d]

    def tree(self, T, k, L):
        ep = Epoch(self.a, self.p)
        ep.truth = ep.y
        D = 2**T
        C = 2+sum(1 for _ in self.a)*1000*D
        Q = self.p
        H = max(abs(t) for row in self.a for t in row)
        while Q <= max(2*C*D**2, 2*self.n*H*C*D):
            Q *= self.p
        cache = [mod(col, Q) for col in tr(ep.y)]
        leaves = [list(range(i, min(i+k, self.n))) for i in range(0, self.n, k)]

        def visit(panels):
            if len(panels) == 1:
                return [scan(panels[0])]
            mid = len(panels)//2
            start = len(ep.updates)
            left = visit(panels[:mid])
            ids = sum(panels[mid:], [])
            digits, residues = [], []
            for a, z in ep.updates[start:]:
                power = 1
                top = a[:self.n]
                while any(top):
                    digits.append([(1 if v >= 0 else -1)*(abs(v) % D) for v in top])
                    residues.append(mod(frac([power*z[j] for j in ids]), Q))
                    top = [v//D if v >= 0 else -((-v)//D) for v in top]
                    power *= D
                if power > D:
                    stats['multiple digits'] += 1
            if digits:
                stats['shifted products'] += 1
                assert len(digits)*D+2 <= C
                for j, delta in zip(ids, tr(mm(tr(digits), residues)), strict=True):
                    cache[j] = mod(add(cache[j], delta), Q)
            return left+visit(panels[mid:])

        def scan(ids):
            prefix = {}
            while True:
                g = [0]*len(self.b)
                for j in ids:
                    if j not in prefix:
                        bottom = [0]*len(ep.updates)
                        for a, z in ep.updates:
                            for i, t in enumerate(a[self.n:]):
                                bottom[i] += t*z[j]
                        bottom = frac(bottom)
                        assert bottom == frac(tr(ep.truth)[j][self.n:])
                        top = recover(cache[j], Q, C, D)
                        x = None if top is None else top+bottom
                        bad = x is None or order(x) > D
                        assert bad == (order(tr(ep.truth)[j]) > D)
                        stats['cached decisions'] += 1
                        if bad:
                            w, g = T, None
                            while g is None:
                                w *= 2
                                g = ep.query(eye(self.n)[j], w)
                            break
                        prefix[j] = frac(x)
                    col = prefix[j]
                    assert col == frac(tr(ep.truth)[j])
                    d, f = order(g), order(col)
                    q = lcm(d, f)
                    h = idem(q, d//gcd(d, f))
                    g = frac([h*x+(1-h)*y for x, y in zip(g, col)])
                    assert order(g) == q
                    if q > D:
                        stats['crossings'] += 1
                        break
                else:
                    return ids, order(g)
                g, u, z = ep.promote(g)
                a = self.remove(g, u)
                for j in ids:
                    if j in prefix:
                        old = prefix[j]
                        prefix[j] = frac(add(old+[0], a, z[j]))
                        assert order(old) % order(prefix[j]) == 0
                        stats['prefix updates'] += 1
                    else:
                        delta = frac([v*z[j] for v in a[:self.n]])
                        cache[j] = mod(add(cache[j], mod(delta, Q)), Q)
                ep.updates.append((a, z))
                ep.truth = plus(ep.truth+[[0]*self.n],
                                [[x*y for y in mv(tr(ep.truth), u)] for x in a])
                assert all(order(row) == 1 for row in mm(self.b, ep.truth))
                assert [frac([ep.scale*x for x in row]) for row in ep.truth] == [
                    frac(row[:self.n]) for row in inv(self.b)]
                if len(ep.updates) >= 2:
                    stats['chained updates'] += 1

        levels = visit(leaves)
        while len(levels) > 1:
            nxt, actions = [], []
            y, scale = lift(self.b, self.p)
            for j in range(0, len(levels)-1, 2):
                (a, x), (b, z) = levels[j:j+2]
                ids, q = a+b, lcm(x, z)
                mat = [ints([row[t]*q % q for t in ids]) for row in y]
                mat = delayed(mat, actions, q)
                assert [mod([scale*v for v in row], q) for row in mat] == [
                    ints([row[t]*q % q for t in ids]) for row in inv(self.b)]
                M = self.cut(mat, q, T, actions)
                assert all(M % order([row[t] for t in ids]) == 0 for row in inv(self.b))
                nxt.append((ids, M))
            levels = nxt+(levels[-1:] if len(levels) % 2 else [])
        ids, q = levels[0]
        assert all(q % order(row) == 0 for row in inv(self.b))
        mat = [ints([q*row[t] % q for t in ids]) for row in inv(self.b)]
        pre_panel = snf(self.b)[1]
        old_count = len(self.ds)
        M = self.cut(mat, q, L, None)
        mod_order = prod(gcd(x, M) for x in pre_panel)
        removed = prod(gcd(x, M) for x in self.ds[old_count:])
        assert mod_order == removed*abs(det(self.b))
        if removed > 1:
            stats['shared terminal primes'] += 1
        assert all(M % order(row) == 0 for row in inv(self.b))
        magnitude = prod(self.ds)*prod(gcd(t, M) for t in snf(self.b)[1])
        signed = magnitude if (magnitude-det(self.a)) % self.p == 0 else -magnitude
        assert signed == det(self.a)
        return M

    def cut(self, mat, q, w, actions):
        # The fixture can use the actual determinant as a smaller bit bound.
        limit = (abs(det(self.b)).bit_length()-1)//w+1 if w else len(mat[0])+1
        plans = truncate(mat, q, limit)
        before = len(self.b)
        remain = 1
        for g, u in plans:
            d = order(g)
            if d <= 2**w:
                remain = lcm(remain, d)
                continue
            pad = [0]*(len(self.b)-before)
            assert order(mv(self.b, g+pad)) == 1
            if actions is not None:
                a = self.remove(g+pad, u+pad)
                actions.append((a, u+pad))
                stats['join deletions'] += 1
            else:
                # Terminal panel uses literal fractions and a diagonal new tail.
                self.ds.append(d)
                col = ints(mv(self.b, g+pad))
                self.b = [row+[v] for row, v in zip(self.b, col)]+[
                    u+pad+[ints([F(1, d)+dot(u, g)])[0]]]
                self.R = [row+[-t] for row, t in zip(self.R, g+pad)]+[
                    [0]*(len(self.b)-1)+[1]]
                stats['terminal removals'] += 1
        return remain
    def high(self, M):
        n, r = self.n, len(self.ds)
        if not r:
            return []
        V = [row[n:] for row in self.b[:n]]
        F0, L = [ints([v*d for v, d in zip(row[n:], self.ds)]) for row in self.R[:n]], [
            ints([v*d for v, d in zip(row[n:], self.ds)]) for row in self.R[n:]]
        assert det(L) == prod(self.ds)
        assert not any(any(row) for row in plus(mm(self.a, F0), mm(V, L)))
        K = kernel([row+[-t for t in ar] for row, ar in zip(V, self.a)], M)
        cols = [ints([M*t for t in col[:r]]) for col in K]
        cols += [[M*t for t in row] for row in eye(r)]
        # Exact column Hermite via a last-row Smith transform.
        H = hermite(tr(cols))
        assert H == modular_hermite(cols[:-r], r, M)
        R = []
        for j, col in enumerate(tr(H)):
            R, _ = balance(R, [F(col[i], H[i][i]) for i in range(j)], True)
        H = [ints([H[i][i]*x for x in row]) for i, row in enumerate(R)]
        S = [ints(row) for row in mm(inv(H), L)]
        assert mm(H, S) == L
        assert abs(det(S)) == prod(t//gcd(t, M) for t in minors(self.a))
        if abs(det(S)) < prod(self.ds):
            stats['proper compressed images'] += 1
        out = []
        for x in kernel(S, abs(det(S))):
            g = frac([-t for t in mv(F0, x)])
            assert order(g) == order(x)
            assert frac(mv(inv(self.a), mv(V, mv(H, mv(S, x))))) == g
            label = ints(mv(self.a, g))
            z = solve(self.a, label, M)
            b = ints([F(t, M) for t in add(label, mv(self.a, z), -1)])
            lift0 = mv(inv(self.a), b)
            t = order(x)
            assert frac([M*v for v in lift0]) == g
            e = idem(M*t, t)
            xx = frac([e*v for v in lift0])
            assert order(xx) == t*gcd(M, t**M.bit_length())
            assert frac([M*v for v in xx]) == g
            out.append(xx)
        return out


def modular_hermite(cols, r, M):
    if not r:
        return []
    if not cols:
        return [[M*t for t in row] for row in eye(r)]
    _, d, W = snf([[col[-1] for col in cols]])
    x = tr(mm(tr(cols), W))
    g = gcd(d[0], M)
    unit = pow(d[0]//g, -1, M//g)
    t = idem(M, M//g)
    unit = (unit*t+1-t) % M
    assert gcd(unit, M) == 1
    pivot = [unit*v % M for v in x[0][:-1]]
    assert (unit*x[0][-1]-g) % M == 0
    rest = [mod(col[:-1], M) for col in x[1:]]
    rest.append([v*(M//g) % M for v in pivot])
    H = modular_hermite(rest, r-1, M)
    for j in reversed(range(r-1)):
        k = pivot[j]//H[j][j]
        for i in range(j+1):
            pivot[i] = (pivot[i]-k*H[i][j]) % M
    return [row+[z] for row, z in zip(H, pivot)]+[[0]*(r-1)+[g]]


def hermite(a):
    if not a:
        return []
    _, d, V = snf([a[-1]])
    x = mm(a, V)
    assert d[0] > 0
    H = hermite([row[1:] for row in x[:-1]])
    col = [row[0]*(x[-1][0]//d[0]) for row in x]
    for j in reversed(range(len(H))):
        q = col[j]//H[j][j]
        for i in range(j+1):
            col[i] -= q*H[i][j]
    return [row+[t] for row, t in zip(H, col)]+[[0]*len(H)+[d[0]]]


def labels(a, xs):
    return [ints(mv(a, x)) for x in xs]


def pair(a, primal, dual):
    assert [order(x) for x in primal] == [order(x) for x in dual]
    if not primal:
        return []
    ds = list(map(order, primal))
    q = lcm(*ds)
    tab = [ints([q*dot(c, x) for x in primal]) for c in labels(tr(a), dual)]
    out = []
    for j, d in enumerate(ds):
        c = solve(tr(tab), [q//d*t for t in eye(len(ds))[j]], q)
        assert all((d*t) % e == 0 for t, e in zip(c, ds))
        row = mod(ints([d*t for t in mv(tr(dual), c)]), d)
        assert all(t % d == 0 for t in mv(tr(a), row))
        out.append(row)
    return out


def replay(a, T, k, L):
    L = min(T, L)
    p = prime(det(a))
    q1, q2 = Quotient(a, p), Quotient(tr(a), p)
    M = lcm(q1.tree(T, k, L), q2.tree(T, k, L))
    high, dhigh = q1.high(M), q2.high(M)
    low = kernel(a+labels(tr(a), dhigh), M)
    dlow = kernel(tr(a)+labels(a, high), M)
    xs = high+low
    rows = pair(a, high, dhigh)+pair(a, low, dlow)
    if high and low:
        stats['both paired blocks'] += 1
    assert prod(map(order, xs)) == abs(det(a))
    for j in range(len(xs)):
        for i in reversed(range(j)):
            d, f = order(xs[i]), order(xs[i+1])
            e = idem(lcm(d, f), d//gcd(d, f))
            for vecs in (xs, rows):
                x, y = vecs[i:i+2]
                z = add(x, add(y, x, -1), e)
                w = add(y, add(x, y, -1), e)
                if vecs is xs:
                    vecs[i:i+2] = frac(z), frac(w)
                else:
                    vecs[i:i+2] = mod(z, gcd(d, f)), mod(w, lcm(d, f))
    assert [order(x) for x in xs if order(x) > 1] == [t for t in minors(a) if t > 1]
    for i, (x, row) in enumerate(zip(xs, rows)):
        d = order(x)
        assert not any(mod(mv(tr(a), row), d))
        W = ints([F(t, d) for t in mv(tr(a), row)])
        for j, (xx, b) in enumerate(zip(xs, labels(a, xs))):
            assert (dot(row, b)-int(i == j)) % d == 0
            assert (dot(W, xx)-F(int(i == j), d)) % 1 == 0
    for b in eye(len(a)):
        z = [0]*len(a)
        for x, row in zip(xs, rows):
            z = add(z, x, dot(row, b))
        assert frac(z) == frac(mv(inv(a), b))
    stats['Smith and map replays'] += 1


def expansion_checks():
    # A two-digit long row and its column transpose, signed low digit.
    A = [[5, 2], [257, -62]]
    U = [[5, 2, 0], [1, 2, 16], [-16, 4, 1]]
    for a, u in ((A, U), (tr(A), tr(U))):
        assert det(a) == det(u)
        assert [row[:2] for row in inv(u)[:2]] == inv(a)
        for col in tr(inv(u)):
            assert order(col) == order(col[:2])
            assert order(mv(a, col[:2])) == 1
        stats['digit expansions'] += 1
    # Compare bordering before elimination with bordering after elimination.
    g = frac(tr(inv(U))[0])
    d = order(g)
    v = ints([d*t for t in g])
    u = [(-x) % d for x in bezout(v[:2], d)]
    beta = (1+dot(u, v[:2]))//d
    expanded = [row+[z] for row, z in zip(U, ints(mv(U, g)))]+[u+[0, beta]]
    short = [row+[z] for row, z in zip(A, ints(mv(A, g[:2])))]+[u+[beta]]
    assert det(expanded) == det(short) == det(A)//d
    idx = (0, 1, 3)
    ei = inv(expanded)
    assert [[ei[i][j] for j in idx] for i in idx] == inv(short)
    # A nonsplit subgroup with tiny order, forced outside the normal cutoff.
    a = [[2, 1], [0, 2]]
    q = Quotient(a, 3)
    q.remove([F(1, 2), 0], [1, 0])
    assert abs(det(q.b)) == 2 and minors(a) == [1, 4]
    assert [order(x) for x in q.high(2)] == [4]
    # Balanced normalization of diagonally scaled skew triangular bases.
    size = 14
    diag = [2**(j+4) for j in range(size)]
    raw = [[(diag[i] if i == j else (diag[i]-1)*(i < j and (j-i) % 2))
            for j in range(size)] for i in range(size)]
    R = []
    for j in range(size):
        R, _ = balance(R, [F(raw[i][j], diag[i]) for i in range(j)], True)
    adjusted = [ints([diag[i]*x for x in row]) for i, row in enumerate(R)]
    assert all(order(row) == 1 for row in mm(inv(raw), adjusted))
    assert all(order(row) == 1 for row in mm(inv(adjusted), raw))


def main():
    ledger()
    extra()
    for d in range(1, 10):
        for x in range(-2*d, 2*d+1):
            if d % 3:
                y = [F(x, d)]
                assert recover(mod(y, 729), 729, 2, 9) == y
    expansion_checks()
    for entries in product(range(-2, 3), repeat=4):
        a = [list(entries[:2]), list(entries[2:])]
        c, _ = peel(a)
        if c is None:
            stats['singular inputs'] += 1
        else:
            replay(a, 1, 2, 0)
    for a in ([[0]], [[-3**27]], [[3, 0], [0, -3**19]],
              [[0, 0, 0], [0, 9, 0], [0, 0, 27]],
              [[-3, 6, 9], [9, -18, 30], [0, 0, 27]]):
        c, _ = peel(a)
        assert (c is None) == (det(a) == 0)
    # First label has order 3 while its coordinate character has order 3*101.
    # An order-two subgroup of a cyclic four also forces a nonsplit quotient.
    for a, T, k, selector in [([[3, 1], [0, 101]], 1, 2, 10),
                         ([[3, -9, 9], [0, 3**7, -3**7], [0, 0, 3**22]], 1, 3, 200),
                         ([[2, 1], [0, 2]], 1, 1, 8),
                         ([[3, 0], [0, 4]], 2, 2, 8),
                         ([[3, 0], [0, 4]], 2, 1, 8),
                         ([[9, 0, 0], [0, 15, 0], [0, 0, 35]], 2, 3, 50),
                         ([[12, 4, 8], [0, 20, 2], [0, 0, 6]], 1, 2, 3),
                         ([[4, 1], [0, 4]], 1, 2, 50),
                         ([[1]], 1, 1, 5), ([[-125]], 1, 1, 4)]:
        replay(a, T, k, selector % (T+1))
    rng = Random(26051227)
    for M in (1, 2, 4, 6, 12, 72, 210, 2**11*3**9*5**5):
        for r in range(1, 7):
            cols = [[rng.randrange(M) for _ in range(r)] for _ in range(r)]
            cols[-1] = [M//gcd(M, 6)*x % M for x in cols[-1]]
            raw = tr(cols+[[M*t for t in row] for row in eye(r)])
            assert modular_hermite(cols, r, M) == hermite(raw)
            stats['modular basis comparisons'] += 1
    rng = Random(26051227)
    for n in (3, 4):
        for i in range(55):
            a = [[rng.randrange(-7, 8) for _ in range(n)] for _ in range(n)]
            if i % 2:
                a = [[2*t for t in row] for row in a]
            c, _ = peel(a)
            if c is not None:
                replay(a, 1+i % 4, 1+i % n, i % 3)
    rng = Random(27)
    for n in (2, 3, 4):
        for _ in range(75):
            choices = [2, 4, 8, 3, 27, 64, 5, 7, 9, 10, 12, 15, 32, 49]
            a = [[rng.choice(choices) if j == k else (rng.randint(-5, 5) if j < k else 0)
                  for k in range(n)] for j in range(n)]
            for _ in range(4):
                j, k = rng.sample(range(n), 2)
                a[j] = add(a[j], a[k], rng.randint(-3, 3))
                a = tr(a)
            replay(a, rng.randint(1, 6), rng.randint(1, n), rng.randint(0, 3))
            c, s = peel(a)
            assert det(c)*3**s == det(a)
    assert stats['promotion depth'] >= 2
    for key in ('singular inputs', 'peeling rounds', 'join deletions', 'crossings',
                'shifted products', 'multiple digits', 'prefix updates', 'delayed actions', 'truncations',
                'terminal removals', 'nonzero triangle', 'shared terminal primes', 'promotions', 'corrected queries', 'chained updates',
                'proper compressed images', 'both paired blocks', 'nonzero shifts'):
        assert stats[key], key
    print('PASS')
    for key in sorted(stats):
        print(f'{key} = {stats[key]}')


if __name__ == '__main__':
    main()
