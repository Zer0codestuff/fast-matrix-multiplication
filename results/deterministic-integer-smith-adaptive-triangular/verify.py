"""Finite exact replay for PROOF.md, using elementary arithmetic only."""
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

    def start(self, ids, T):
        self.truth = self.y
        self.C, self.D, self.Q = 2+2*self.n, 2**T, self.p
        H = max(abs(t) for line in self.base for t in line)
        while self.Q <= max(2*self.C*self.D**2, 2*self.n*H*self.C*self.D):
            self.Q *= self.p
        self.top = {j: mod(tr(self.y)[j], self.Q) for j in ids}
        self.bottom = {j: [] for j in ids}
        self.E = 1

    def low(self, j):
        top = recover(self.top[j], self.Q, self.C, self.D)
        bottom = [F(x, self.E) for x in self.bottom[j]]
        assert bottom == frac(tr(self.truth)[j][self.n:])
        candidate = None if top is None else top+bottom
        if candidate is not None and order(candidate) > self.D:
            candidate = None
        actual = frac(tr(self.truth)[j])
        assert (candidate is None) == (order(actual) > self.D)
        if candidate is not None:
            assert frac(candidate) == actual
        stats['cached decisions'] += 1
        return candidate if candidate is None else frac(candidate)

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

    def update(self, a, u, z, new):
        e = order(z)
        for j in self.top:
            delta = frac([v*z[j] for v in a])
            self.top[j] = mod(add(self.top[j], mod(delta[:self.n], self.Q)), self.Q)
            old = [e*t for t in self.bottom[j]+[0]]
            num = ints([e*t for t in delta[self.n:]])
            self.bottom[j] = mod(add(old, num, self.E), e*self.E)
        self.E *= e
        self.updates.append((a, z))
        self.truth = plus(self.truth+[[0]*self.n],
                          [[x*y for y in mv(tr(self.truth), u)] for x in a])
        assert all(order(row) == 1 for row in mm(new, self.truth))
        assert [frac(row) for row in mm([[self.scale*x for x in row]
                                          for row in eye(len(new))], self.truth)] == [
            frac(row[:self.n]) for row in inv(new)]
        if len(self.updates) >= 2:
            stats['chained updates'] += 1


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

    def leaf(self, indices, T, cap):
        while True:
            ep = Epoch(self.b, self.p)
            ep.start(indices, T)
            weight = 1
            while True:
                g = [0]*len(self.b)
                for j in indices:
                    c = eye(ep.n)[j]
                    col = ep.low(j)
                    if col is None:
                        w = T
                        while col is None:
                            w *= 2
                            col = ep.query(c, w)
                        g = col
                        break
                    d, f = order(g), order(col)
                    q = lcm(d, f)
                    h = idem(q, d//gcd(d, f))
                    g = frac([h*x+(1-h)*y for x, y in zip(g, col)])
                    assert order(g) == q
                    if q > 2**T:
                        stats['crossings'] += 1
                        break
                else:
                    return order(g)
                g, u, z = ep.promote(g)
                weight *= order(g)
                a = self.remove(g, u)
                ep.update(a, u, z, self.b)
                if weight >= 2**cap:
                    stats['restarts'] += 1
                    break

    def tree(self, T, k, cap):
        levels = []
        for j in range(0, self.n, k):
            ids = list(range(j, min(self.n, j+k)))
            levels.append((ids, self.leaf(ids, T, cap)))
        while len(levels) > 1:
            nxt = []
            for j in range(0, len(levels)-1, 2):
                (a, x), (b, y) = levels[j:j+2]
                ids, q = a+b, lcm(x, y)
                mat = [ints([row[t]*q % q for t in ids]) for row in inv(self.b)]
                U, diag, V = snf(mat)
                size = len(self.b)
                remain = 1
                for d0, u, num in zip(diag, U, tr(mm(mat, V))):
                    d = q//gcd(q, d0)
                    if d <= 2**T:
                        remain = lcm(remain, d)
                    else:
                        f = pow(d0//gcd(q, d0), -1, d)
                        g = frac([F(t, q) for t in num])+[0]*(len(self.b)-size)
                        u = [-t*f % d for t in u]+[0]*(len(self.b)-size)
                        assert order(g) == d
                        self.remove(g, u)
                        stats['join deletions'] += 1
                assert all(order([row[t] for t in ids]) <= remain
                           and remain % order([row[t] for t in ids]) == 0 for row in inv(self.b))
                nxt.append((ids, remain))
            levels = nxt+(levels[-1:] if len(levels) % 2 else [])
        M = levels[0][1]
        assert all(M % order(row) == 0 for row in inv(self.b))
        magnitude = prod(self.ds)*prod(gcd(t, M) for t in snf(self.b)[1])
        signed = magnitude if (magnitude-det(self.a)) % self.p == 0 else -magnitude
        assert signed == det(self.a)
        return M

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


def replay(a, T, k, cap):
    p = prime(det(a))
    q1, q2 = Quotient(a, p), Quotient(tr(a), p)
    M = lcm(q1.tree(T, k, cap), q2.tree(T, k, cap))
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
    a, b, tau = F(314, 1000), F(686, 1000), F(2372, 1000)
    assert a+b == 1 and a < F(321334, 1000000)
    target = F(2687, 1000)
    assert max(tau+a, F(20005, 10000)+b, 2+b, 1+b*tau,
               3*b+a, 1+b*(target-1), 3*b-a+b) < target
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
            replay(a, 1, 2, 6)
    for a in ([[0]], [[-3**27]], [[3, 0], [0, -3**19]],
              [[0, 0, 0], [0, 9, 0], [0, 0, 27]],
              [[-3, 6, 9], [9, -18, 30], [0, 0, 27]]):
        c, _ = peel(a)
        assert (c is None) == (det(a) == 0)
    # First label has order 3 while its coordinate character has order 3*101.
    # An order-two subgroup of a cyclic four also forces a nonsplit quotient.
    for a, T, k, cap in [([[3, 1], [0, 101]], 1, 2, 10),
                         ([[3, -9, 9], [0, 3**7, -3**7], [0, 0, 3**22]], 1, 3, 200),
                         ([[2, 1], [0, 2]], 1, 1, 8),
                         ([[3, 0], [0, 4]], 2, 2, 8),
                         ([[3, 0], [0, 4]], 2, 1, 8),
                         ([[9, 0, 0], [0, 15, 0], [0, 0, 35]], 2, 3, 50),
                         ([[12, 4, 8], [0, 20, 2], [0, 0, 6]], 1, 2, 3),
                         ([[4, 1], [0, 4]], 1, 2, 50),
                         ([[1]], 1, 1, 5), ([[-125]], 1, 1, 4)]:
        replay(a, T, k, cap)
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
                replay(a, 1+i % 4, 1+i % n, 3 if i % 3 == 0 else 30)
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
            replay(a, rng.randint(1, 6), rng.randint(1, n), rng.randint(3, 60))
            c, s = peel(a)
            assert det(c)*3**s == det(a)
    assert stats['promotion depth'] >= 2
    for key in ('singular inputs', 'peeling rounds', 'join deletions', 'crossings',
                'restarts', 'promotions', 'corrected queries', 'chained updates',
                'proper compressed images', 'both paired blocks', 'nonzero shifts'):
        assert stats[key], key
    print('PASS')
    for key in sorted(stats):
        print(f'{key} = {stats[key]}')


if __name__ == '__main__':
    main()
