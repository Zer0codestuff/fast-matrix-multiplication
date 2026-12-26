"""Finite exact checks for Short epochs. No complexity claims."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm, prod

if not __debug__:
    raise SystemExit("Assertions must be enabled")

counts = Counter()


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return [list(row) for row in zip(*a, strict=True)]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def mv(a, v):
    return [dot(row, v) for row in a]


def mm(a, b):
    cols = tr(b)
    return [[dot(row, col) for col in cols] for row in a]


def combine(a, b, scale=1):
    return [[x + scale*y for x, y in zip(u, v, strict=True)]
            for u, v in zip(a, b, strict=True)]


def outer(x, y):
    return [[v*w for w in y] for v in x]


def integers(v):
    assert all(x.denominator == 1 for x in v)
    return list(map(int, v))


def residues(v, q):
    return [x.numerator * pow(x.denominator, -1, q) % q for x in v]


def order(v):
    return lcm(*(x.denominator for x in v))


def det(a):
    if not a:
        return 1
    return sum((-1)**i * x * det([row[:i]+row[i+1:] for row in a[1:]])
               for i, x in enumerate(a[0]) if x)


def inv(a):
    n = len(a)
    x = [[F(y) for y in row+unit] for row, unit in zip(a, eye(n))]
    for j in range(n):
        pos = next(i for i in range(j, n) if x[i][j])
        x[pos], x[j] = x[j], x[pos]
        x[j] = [y / x[j][j] for y in x[j]]
        for i in range(n):
            if i != j and x[i][j]:
                x[i] = [u-x[i][j]*v for u, v in zip(x[i], x[j])]
    return [row[n:] for row in x]


def smith(a):
    out, prev = [], 1
    for j in range(1, min(len(a), len(a[0]))+1):
        g = gcd(*(det([[a[i][k] for k in cols] for i in rows])
                  for rows in combinations(range(len(a)), j)
                  for cols in combinations(range(len(a[0])), j)))
        if not g:
            return out+[0]*(min(len(a), len(a[0]))-len(out))
        assert not g % prev
        out.append(g//prev)
        prev = g
    return out


def bezout(v, d):
    g, row = d, []
    for x in v:
        a, b, c, e = g, x, 1, 0
        r, s = 0, 1
        while b:
            q = a//b
            a, b, c, e, r, s = b, a-q*b, e, c-q*e, s, r-q*s
        sign = 1 if a > 0 else -1
        row = [(sign*c*y) % d for y in row]+[sign*r % d]
        g = abs(a)
    assert g == 1 and dot(row, v) % d == 1
    return row


class Balance:
    def __init__(self, n, precision=None):
        self.m = 1 << (2*n-1).bit_length()
        self.grid = 1 << (precision or 100*(self.m.bit_length()**2))
        self.r = eye(n)
        self.r0 = eye(n)

    def choose(self, x):
        j = len(x)
        assert j == len(self.r) < self.m
        y = [F(round(-v*self.grid), self.grid) for v in x]
        before = y[:]

        def extend(lo, hi):
            if hi-lo == 1:
                return
            mid = (lo+hi)//2
            if j < mid:
                extend(lo, mid)
                return
            extend(mid, hi)
            sol = [F(0)]*j
            for i in reversed(range(mid, j)):
                sol[i] = y[i]-dot(self.r0[i][i+1:], sol[i+1:])
            for i in range(lo, mid):
                target = dot(self.r0[i][mid:], sol[mid:])
                y[i] -= round(y[i]-target)
                assert abs(y[i]-target) <= F(1, 2)
                counts['split'] += 1

        extend(0, self.m)
        shift = integers([a-b for a, b in zip(before, y)])
        z = [a+s for a, s in zip(x, shift)]
        counts['nonzero shifts'] += sum(bool(s) for s in shift)
        for mat, col in ((self.r0, y), (self.r, [-a for a in z])):
            for row, val in zip(mat, col):
                row.append(val)
            mat.append([0]*j+[1])
        assert all(abs(a+b) <= F(1, self.grid) for a, b in zip(y, z))
        bound = 2*self.m**self.m.bit_length()
        for mat in (self.r, self.r0):
            assert all(abs(v) <= bound for row in mat for v in row)
            assert all(abs(v) <= bound for row in inv(mat) for v in row)
        return z


def border(b, v, d, u):
    assert (1+dot(u, v)) % d == 0
    z = integers([F(x, d) for x in mv(b, v)])
    return [row+[value] for row, value in zip(b, z)]+[u+[(1+dot(u, v))//d]]


def expand(b, n, radix=4):
    a = [row[:] for row in b]
    size = len(b)
    for i in range(n, size):
        while any(abs(v) >= radix for v in a[i][:size]):
            for row in a:
                row.append(0)
            a.append([0]*len(a[0]))
            for j in range(size):
                v = a[i][j]
                q = (abs(v)//radix)*(1 if v >= 0 else -1)
                a[i][j], a[-1][j] = v-radix*q, q
            a[i][-1], a[-1][-1] = radix, -1
            i = len(a)-1
            counts['auxiliary rows'] += 1
    return a


def bounded(a, p):
    """Materialize the lifted matrix here to verify both residual identities."""
    n = len(a)
    size = max(abs(v) for row in a for v in row)
    x = p
    while x < (2*n*size)**4:
        x *= p
    ai = inv(a)
    def center(row):
        return [(v+x//2) % x-x//2 for v in row]
    d1 = [center(residues(row, x)) for row in ai]
    d, t = d1, 1
    def divide(mat, by):
        assert all(v % by == 0 for row in mat for v in row)
        return [[v//by for v in row] for row in mat]
    r = divide(combine(eye(n), mm(a, d), -1), x)
    while t < 3 or x**t <= (2*n*size)**n:
        rr = mm(r, r)
        c = [center(row) for row in mm(d1, rr)]
        d = combine(combine(d, mm(d, r), x**t), c, x**(2*t))
        r = divide(combine(rr, mm(a, c), -1), x)
        t = 2*t+1
        assert combine(eye(n), mm(a, d), -1) == [[x**t*v for v in row] for row in r]
        assert max(abs(v) for row in d for v in row) <= x**t
    y = mm(ai, r)
    s = divide(combine(eye(n), mm(d, a), -1), x**t)
    assert mm(y, a) == s and mm(a, y) == r
    assert max(abs(v) for row in y for v in row) <= 2
    assert [center(residues(row, x)) for row in mm(y, a)] == s
    return y, x**t


def low_check(col, q, cap, height, bottom, rhs):
    result = []
    for y in col:
        candidates = set()
        for d in range(1, cap+1):
            if gcd(d, q) == 1:
                num = (y*d+q//2) % q - q//2
                if abs(num) <= cap*height:
                    candidates.add(F(num, d))
        assert len(candidates) <= 1
        if not candidates:
            return None
        result.append(candidates.pop())
    if order(result) > cap or any(abs(v) > height for v in result):
        return None
    if mv(bottom, result) != rhs:
        counts['bottom failures'] += 1
        return None
    return result


def bounded_test(values, bound, magnitude, prime, left, rhs):
    """Use a separate small power, brute-force reconstruction, and exact products."""
    modulus = prime
    while modulus <= 2*magnitude*bound*bound:
        modulus *= prime
    hit = low_check(residues(values, modulus), modulus, bound, magnitude, left, rhs)
    assert (hit is not None) == (order(values) <= bound)
    if hit is not None:
        assert hit == values
    counts['bounded tests'] += 1
    return hit


def permanent_remove(b, x, balance, u=None):
    n = len(b)
    d = order(x)
    assert d > 1
    if u is None:
        u = [(-v) % d for v in bezout(integers([d*z for z in x]), d)]
    shifted = balance.choose(x)
    v = integers([d*z for z in shifted])
    new = border(b, v, d, u)
    assert det(new)*d == det(b)
    ident = mm(new, balance.r)
    assert ident[-1][-1] == F(1, d)
    assert all(not row[-1] for row in ident[:-1])
    invnew = inv(new)
    assert order(tr(invnew)[-1]) == 1
    for col, result in zip(tr(inv(b)), tr(invnew)):
        w = dot(u, col)
        test = [a+z*w for a, z in zip(col, v)]+[-d*w]
        assert all((a-b) % 1 == 0 for a, b in zip(test, result))
    return new, v


def find_generator(cols, q):
    for w in product(range(q), repeat=len(cols)):
        x = [v % 1 for v in mv(tr(cols), w)]
        if order(x) == q:
            return x
    raise AssertionError('missing generator')


def epoch(b, n, labels, cap, high, limit, bal, prime):
    short = expand(b, n)
    m = len(short)
    baseline, scale = bounded(short, prime)
    y0 = [[row[j] for j in labels] for row in baseline]
    y = y0
    work = short
    active = list(range(len(b)))
    saved = []
    rhs = []
    top = max(abs(v) for row in short for v in row)*(128*(m+limit+1))**limit
    q = prime
    while q <= 2*(2+limit)*cap**2+2*(m+limit)*top*(2+limit)*cap:
        q *= prime
    low = [residues(row, q) for row in y]
    removed = 1
    for step in range(limit):
        assert max(abs(v) for row in work[:m] for v in row) <= top
        ai = inv(work)
        assert [[ai[i][j] for j in active] for i in active] == inv(b)
        assert all(abs(v) <= 2+step for row in y for v in row)
        assert low == [residues(row, q) for row in y]
        assert mm(work[m:], y) == rhs
        for row, v in zip(ai, y):
            assert all((row[j]-scale*t) % 1 == 0 for j, t in zip(labels, v))
        actual = tr(y)
        answers = []
        for j, col in enumerate(tr(low)):
            ans = low_check(col, q, cap, 2+limit, work[m:], [row[j] for row in rhs])
            assert (ans is None) == (order(actual[j]) > cap)
            if ans is not None:
                assert ans == actual[j]
            answers.append(ans)
            counts['low decisions'] += 1
        if None in answers:
            idx = answers.index(None)
            oldcol = tr(y0)[idx]
            assert order(actual[idx])*removed % order(oldcol) == 0
            check = bounded_test(oldcol, high*removed, 2, prime, short,
                                 integers(mv(short, oldcol)))
            if check is None:
                assert order(actual[idx]) > high
                x = [v % 1 for v in tr(inv(b))[labels[idx]]]
                new, _ = permanent_remove(b, x, bal)
                counts['old rejection'] += 1
                return new, None
            x = check
            for pmap, _ in saved:
                x = [v % 1 for v in mv(pmap, x)]
            assert all((a-v) % 1 == 0 for a, v in zip(x, actual[idx]))
            if order(x) > high:
                new, _ = permanent_remove(b, [x[i] % 1 for i in active], bal)
                counts['large forward'] += 1
                return new, None
        else:
            exp = 1
            for j, col in enumerate(answers):
                exp = lcm(exp, order(col))
                if exp > cap:
                    assert exp <= cap**2 <= high
                    x = find_generator(answers[:j+1], exp)
                    counts['prefix'] += 1
                    break
            else:
                assert all(exp % order(tr(inv(b))[j]) == 0 for j in labels)
                return b, exp
        d = order(x)
        assert cap < d <= high
        old = [x[i] % 1 for i in active]
        assert order(old) == d
        uold = [(-v) % d for v in bezout(integers([d*z for z in old]), d)]
        u = [0]*len(work)
        for j, val in zip(active, uold):
            u[j] = val
        f = u
        offset = [0]*len(labels)
        for pmap, corr in reversed(saved):
            offset = [a+z for a, z in zip(offset, mv(tr(corr), f))]
            f = mv(tr(pmap), f)
        test = mv(tr(baseline), f)
        e = order(test)
        row = mv(tr(inv(b)), uold)
        assert e == order(row) == order(mv(tr(ai), u))
        dual = bounded_test(test, high, 2*sum(map(abs, f)), prime, tr(short),
                            integers(mv(tr(mm(baseline, short)), f)))
        if dual is None:
            w = bezout(integers([e*z for z in row]), e)
            xx = mv(inv(b), w)
            assert dot(uold, xx) % 1 == F(1, e)
            assert order(xx) >= e
            new, _ = permanent_remove(b, [v % 1 for v in xx], bal)
            counts['row fallback'] += 1
            return new, None
        rho = [dual[j]-a for j, a in zip(labels, offset)]
        assert rho == mv(tr(y), u)
        z = [a % 1 for a in rho]
        b, vv = permanent_remove(b, old, bal, uold)
        v = integers([d*(a-round(a)) for a in x])
        for j, value in zip(active, vv):
            v[j] = value
        active.append(len(work))
        pmap = combine(eye(len(work)), outer(v, u))+[[-d*a for a in u]]
        work = border(work, v, d, u)
        rank = outer(v+[-d], z)
        center = [[round(a) for a in r] for r in rank]
        frac = combine(rank, center, -1)
        y = combine(y+[[0]*len(labels)], frac)
        low = [residues(r, q) for r in combine(low+[[0]*len(labels)], frac)]
        exact = integers([a-b for a, b in zip(rho, z)])
        corr = combine(center, outer(v+[-d], exact))
        rhs = combine(rhs+[exact], mm(work[m:], center), -1)
        assert mm(work[m:], y) == rhs
        assert [[invrow[j] for j in active] for idx, invrow in enumerate(inv(work))
                if idx in active] == inv(b)
        saved.append((pmap, corr))
        removed *= d
        counts['updates'] += 1
        if step:
            counts['chained updates'] += 1
    counts['restart'] += 1
    return b, None


def run(a, cap=2, high=7, limit=3):
    n = len(a)
    d = det(a)
    assert d
    p = next(p for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31) if d % p)
    b = a
    bal = Balance(n)
    m = None
    while m is None:
        b, m = epoch(b, n, list(range(n)), cap, high, limit, bal, p)
    assert m <= cap
    bi = inv(b)
    assert m == lcm(*map(order, tr(bi)))
    assert prod(gcd(x, m) for x in smith(b)) == abs(det(b))
    true = smith(a)
    low = [gcd(x, m) for x in smith([[v % m for v in row] for row in a])]
    excess = []
    if len(b) > n:
        c = mm(inv(a), [row[n:] for row in b[:n]])
        w = [integers([m*z for z in row[:n]]) for row in bi[n:]]
        cw = mm(c, w)
        assert all((u-m*v) % 1 == 0 for x, y in zip(cw, inv(a)) for u, v in zip(x, y))
        q = lcm(*map(order, c))
        excess = [q//gcd(q, x) for x in reversed(smith([integers([q*y for y in row])
                                                       for row in cw]))]
    excess = [1]*(n-len(excess))+excess
    assert [x*y for x, y in zip(low, excess)] == true
    counts['Smith recovery'] += 1


def singular_test(a):
    n = len(a)
    p = 3
    for rank in reversed(range(n+1)):
        sets = list(combinations(range(n), rank))
        pair = next(((i, j) for i in sets for j in sets
                    if det([[a[x][y] for y in j] for x in i]) % p), None)
        if pair:
            break
    i, j = pair
    b = [row+[int(t == x) for x in range(n) if x not in i] for t, row in enumerate(a)]
    b += [row+[0]*(n-rank) for t, row in enumerate(eye(n)) if t not in j]
    db = det(b)
    assert db % p
    w = [row[n:] for row in inv(b)[n:]]
    assert db*det(w) == det(a)
    primes = [3, 5, 7, 11, 13, 17, 19, 23]
    good = [l for l in primes if db % l and det([residues(row, l) for row in w]) % l]
    assert bool(good) == bool(det(a))
    assert all(det(a) % l for l in good)
    counts['singular borders' if not det(a) else 'nonsingular borders'] += 1


def main():
    for flat in product(range(-2, 3), repeat=4):
        a = [list(flat[:2]), list(flat[2:])]
        singular_test(a)
        if det(a):
            run(a, 1, 3, 2)
    for ds in ([2, 3], [3, 4], [4, 4], [3, 4, 5], [4, 4, 4, 4],
               [4, 5, 6, 7], [5, 5, 5, 5], [7, 2, 3, 9], [2**20, 3**7, 5**9]):
        a = [[x*v for v in row] for x, row in zip(ds, eye(len(ds)))]
        run(a, 3, 11, 2)
        run(a, 2, 7, 3)
        for i in range(len(ds)-1):
            a[i] = [x+3*y for x, y in zip(a[i], a[i+1])]
        for row in a:
            for i in range(1, len(ds)):
                row[i] -= 2*row[i-1]
        run(a, 2, 7, 2)
    for a in ([[3, 1], [0, 3]], [[4, 1], [0, 4]], [[4, 1, 0], [0, 4, 1], [0, 0, 4]],
              [[2, 0, 0], [0, 3, 0], [0, 0, 5]], [[3, 0], [0, 18]]):
        run(a, 2, 7, 2)
    # Force many off-diagonal split constraints with exact non-dyadic input.
    bal = Balance(17, precision=96)
    for j in range(17, 34):
        bal.choose([F((i*j+13*i+17) % 113, 113) for i in range(j)])
    # A spurious all-zero answer meets the top row and residue conditions.
    # The explicit bottom row rejects it.
    misleading = [F(0), F(81, 100)]
    assert mv([[1, 0], [0, 100]], misleading) == [0, 81]
    assert residues(misleading, 81) == [0, 0]
    assert low_check([0, 0], 81, 2, 2, [], []) == [0, 0]
    assert low_check([0, 0], 81, 2, 2, [[0, 100]], [81]) is None
    a, b, c, g, tau = map(F, ('.46', '.54', '.08', '.62', '2.372'))
    assert a+b == 1 and c == b-a and g == b+c
    target = tau+a
    assert target == F('2.832')
    assert F('.92')*F('2.795')+F('.08')*F('3.251') == F('2.83148') < target
    assert max(2+(tau-2)*g, 1+b+c+g, 1+b*(tau-1)+a, 1+2*b)+b < target
    assert max(2+b*(tau-1), 1+3*b) < target
    for key in ('row fallback', 'old rejection', 'chained updates', 'nonzero shifts',
                'prefix', 'restart', 'singular borders', 'auxiliary rows', 'large forward',
                'bounded tests', 'bottom failures'):
        assert counts[key], key
    print('PASS', dict(counts))


if __name__ == '__main__':
    main()
