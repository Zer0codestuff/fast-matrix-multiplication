"""Exact falsification checks for PROOF.md. Standard library only, no timing claims."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm

if not __debug__:
    raise SystemExit("Assertions must be enabled (do not pass -O or -OO).")
counts = Counter()


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return [list(row) for row in zip(*a)]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def mv(a, x):
    return [dot(row, x) for row in a]


def mul(a, b):
    cols = tr(b)
    return [[dot(row, col) for col in cols] for row in a]


def mod(a, q):
    return [[x % q for x in row] for row in a]


def det(a):
    if not a:
        return 1
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**i * x * det([r[:i] + r[i+1:] for r in a[1:]])
               for i, x in enumerate(a[0]) if x)


def factors(a):
    n = len(a)
    out, prev = [], 1
    for size in range(1, n+1):
        subsets = list(combinations(range(n), size))
        d = gcd(*(det([[a[i][j] for j in cols] for i in rows])
                  for rows in subsets for cols in subsets))
        assert d and d % prev == 0
        out.append(d // prev)
        prev = d
    return out


def inv(a):
    n = len(a)
    b = [[Q(x) for x in row + v] for row, v in zip(a, eye(n))]
    for j in range(n):
        pos = next(i for i in range(j, n) if b[i][j])
        b[j], b[pos] = b[pos], b[j]
        b[j] = [x / b[j][j] for x in b[j]]
        for i in range(n):
            if i != j and b[i][j]:
                b[i] = [x-b[i][j]*y for x, y in zip(b[i], b[j])]
    return [row[n:] for row in b]


def smith(a):
    """Integer Euclidean transforms, also usable on residue representatives."""
    a = [row[:] for row in a]
    n, m = len(a), len(a[0])
    left, right = eye(n), eye(m)

    def row(i, j, f):
        for b in a, left:
            b[i] = [x+f*y for x, y in zip(b[i], b[j])]

    def col(i, j, f):
        for b in a, right:
            for z in b:
                z[i] += f*z[j]

    def rs(i, j):
        for b in a, left:
            b[i], b[j] = b[j], b[i]

    def cs(i, j):
        for b in a, right:
            for z in b:
                z[i], z[j] = z[j], z[i]

    for k in range(min(n, m)):
        pos = next(((i, j) for i in range(k, n) for j in range(k, m) if a[i][j]), None)
        if pos is None:
            break
        rs(k, pos[0])
        cs(k, pos[1])
        while True:
            i = next((i for i in range(k+1, n) if a[i][k]), None)
            if i is not None:
                row(i, k, -(a[i][k] // a[k][k]))
                if a[i][k]:
                    rs(i, k)
                continue
            j = next((j for j in range(k+1, m) if a[k][j]), None)
            if j is not None:
                col(j, k, -(a[k][j] // a[k][k]))
                if a[k][j]:
                    cs(j, k)
                continue
            i = next((i for i in range(k+1, n)
                      if any(v % a[k][k] for v in a[i][k+1:])), None)
            if i is None:
                break
            row(k, i, 1)
        if a[k][k] < 0:
            row(k, k, -2)
    return left, a, right


def order(x):
    return lcm(*(v.denominator for v in x))


def integers(x):
    assert all(v.denominator == 1 for v in x)
    return list(map(int, x))


def numerator(x, q):
    return integers([(v*q) % q for v in x])


def image(cols, q):
    """Return generators, orders and column combinations for a fractional image."""
    c = tr([numerator(x, q) for x in cols])
    _, d, v = smith(c)
    out = []
    for i, vec in enumerate(tr(v)[:len(d)]):
        t = q // gcd(q, d[i][i])
        if t > 1:
            x = [Q(y % q, q) for y in mv(c, vec)]
            assert order(x) == t
            out.append((x, t, vec))
    return out


def dual(cols, q):
    """Integer rows pairing with the independent columns by reciprocal orders."""
    c = tr([numerator(x, q) for x in cols])
    left, d, v = smith(c)
    rows = []
    for i, x in enumerate(cols):
        coef = []
        for j in range(len(cols)):
            a = d[j][j]
            b = (q // order(x)) * v[i][j]
            g = gcd(a, q)
            assert b % g == 0
            coef.append((b // g)*pow(a // g, -1, q // g) % (q // g))
        u = [x % q for x in mv(tr(left[:len(cols)]), coef)]
        assert [dot(u, y) % 1 for y in cols] == [
            Q(i == j, order(y)) for j, y in enumerate(cols)]
        rows.append(u)
    return rows


def enlarge(b, x):
    d = order(x)
    v = numerator(x, d)
    u = [(-z) % d for z in dual([x], d)[0]]
    assert (1+dot(u, v)) % d == 0
    y = integers([Q(z, d) for z in mv(b, v)])
    return [row+[z] for row, z in zip(b, y)] + [u+[(1+dot(u, v))//d]]


def tree(a, cap, width):
    n = len(a)
    b = a
    bi = inv(b)

    def query(ids):
        return [[row[j] % 1 for row in bi] for j in ids]

    def remove(x, which):
        nonlocal b, bi
        old = bi
        d = order(x)
        assert d > cap
        b = enlarge(b, x)
        bi = inv(b)
        assert abs(det(b))*d == abs(det([r[:-1] for r in b[:-1]]))
        assert all(order(c) == 1 for c in tr(bi)[n:])
        for before, after in zip(tr(old), tr(bi)):
            assert order(before) % order(after) == 0
        counts[which] += 1

    nodes = []
    for i in range(0, n, width):
        ids = list(range(i, min(n, i+width)))
        while True:
            xs = query(ids)
            large = next((x for x in xs if order(x) > cap), None)
            if large:
                remove(large, 'large column')
                continue
            q = 1
            for j, x in enumerate(xs):
                q = lcm(q, order(x))
                if q > cap:
                    assert q <= cap**2
                    remove(image(xs[:j+1], q)[0][0], 'prefix')
                    break
            else:
                nodes.append((ids, q))
                break
    while len(nodes) > 1:
        new = []
        for i in range(0, len(nodes)-1, 2):
            (ids, l), (js, r) = nodes[i:i+2]
            ids = ids+js
            xs = query(ids)
            q = lcm(l, r)
            assert all(q % order(x) == 0 for x in xs)
            basis = image(xs, q)
            chosen = [x for x, d, _ in basis if d > cap]
            if len(chosen) > 1:
                counts['multiple removals in one join'] += 1
            if chosen:
                rows = dual(chosen, q)
                for j, (x, u) in enumerate(zip(chosen, rows)):
                    # Use planned paired rows, so later generators stay fixed.
                    d = order(x)
                    v = numerator(x, d)+[0]*j
                    u = [(-z) % d for z in u]+[0]*j
                    y = integers([Q(z, d) for z in mv(b, v)])
                    assert (1+dot(u, v)) % d == 0
                    b = [row+[z] for row, z in zip(b, y)]+[u+[(1+dot(u, v))//d]]
                    bi = inv(b)
                    counts['join'] += 1
            exp = max([d for _, d, _ in basis if d <= cap]+[1])
            assert exp == lcm(*map(order, query(ids)))
            new.append((ids, exp))
        nodes = new + (nodes[-1:] if len(nodes) % 2 else [])
    m = nodes[0][1]
    assert m <= cap and all(m % order(c) == 0 for c in tr(bi))
    return b, bi, m


def projector(e, t):
    g = gcd(e, pow(t, e.bit_length(), e))
    return (e//g) * pow(e//g, -1, g) % e


def comparator(a, b):
    (x, u), (y, v) = a, b
    c, d = order(x), order(y)
    g, l = gcd(c, d), lcm(c, d)
    t = projector(l, c//g)

    def mix(x, y, m):
        return [((1-t)*z+t*w) % m for z, w in zip(x, y)]
    out = [(mix(x, y, 1), mix(u, v, g)), (mix(y, x, 1), mix(v, u, l))]
    assert [order(z) for z, _ in out] == [g, l]
    return out


def maps(a, ai, m, high, true):
    n, e = len(a), true[-1]
    xs = []
    for _, t, v in reversed(high):
        x = [y*projector(e, t) % 1 for y in mv(ai, v)]
        assert order(x) == t*gcd(m, pow(t, m.bit_length(), m))
        xs.append(x)
    hs = list(map(order, xs))
    us = [[z*projector(e, h) % e for z in row]
          for h, row in zip(hs, dual(xs, e) if xs else [])]
    out = []
    for x, h, u in zip(xs, hs, us):
        out.append((x, integers([h*(z % 1) for z in mv(tr(ai), u)])))
    _, diag, v = smith(a+us)
    low = [[Q(y % g, g) for y in col] for j, col in enumerate(tr(v))
           if (g := gcd(m, diag[j][j])) > 1]
    if low:
        pi = eye(n)
        if xs:
            pp = tr([numerator(x, h) for x, h in zip(xs, hs)])
            up = [[z % h for z in u] for u, h in zip(us, hs)]
            prod = mul(up, pp)
            tt = [[z % hs[j] if j > i else int(i == j) for j, z in enumerate(row)]
                  for i, row in enumerate(prod)]
            block = [row + integers([Q(y, h) for y, h in zip(ys, hs)])
                     for row, ys in zip(a, mul(a, pp))]
            for u, r, s in zip(up, tt, prod):
                block.append([-z for z in u]+integers([Q(y-z, h) for y, z, h in zip(r, s, hs)]))
            w = mul(inv(tt), up)
            pi = [[x-y for x, y in zip(row, s)] for row, s in zip(eye(n), mul(pp, w))]
            pi += [[h*z for z in row] for h, row in zip(hs, w)]
            assert mul(pi, ai) == [row[:n] for row in inv(block)]
            counts['mixed bases'] += 1
        images = [mv(pi, z) for z in low]
        lab = mul(pi, ai)
        for z, u in zip(low, dual(images, m)):
            out.append((z, integers([order(z)*(y % 1) for y in mv(tr(lab), u)])))
    unit = ([Q(0)]*n, [0]*n)
    out += [unit]*max(0, n-len(out))
    for j in range(1, len(out)):
        for i in range(j, 0, -1):
            out[i-1:i+1] = comparator(out[i-1], out[i])
    assert all(order(x) == 1 for x, _ in out[:-n])
    out = out[-n:]
    assert [order(x) for x, _ in out] == true
    y = tr([integers(mv(a, x)) for x, _ in out])
    ell = [u for _, u in out]
    for i, row in enumerate(mul(ell, y)):
        assert all((z-int(i == j)) % true[i] == 0 for j, z in enumerate(row))
    assert all(all(z % h == 0 for z in row) for row, h in zip(mul(ell, a), true))
    assert mod(mul(tr([x for x, _ in out]), ell), 1) == mod(ai, 1)
    # A row character annihilates all fractional generators exactly on row(A).
    p = tr([numerator(x, h) for (x, _), h in zip(out, true)])
    assert all(all(z % h == 0 for z, h in zip(row, true)) for row in mul(a, p))
    assert mul(a, tr([x for x, _ in out])) == y
    counts['two-way maps'] += 1


def check(a, cap, width, full=True):
    n = len(a)
    true = factors(a)
    ai = inv(a)
    b, bi, m = tree(a, cap, width)
    high = []
    if len(b) > n:
        c = mul(ai, [row[n:] for row in b[:n]])
        w = [integers([m*y for y in row[:n]]) for row in bi[n:]]
        cw = mod(mul(c, w), 1)
        assert cw == mod([[m*y for y in row] for row in ai], 1)
        q = lcm(*map(order, c))
        # Compress the generating columns of W before applying C.
        _, _, v = smith(w)
        v0 = [row[:len(w)] for row in v]
        high = [(x, t, mv(v0, z)) for x, t, z in image(tr(mul(c, mul(w, v0))), q)]
    _, d, _ = smith(mod(a, m))
    low = [gcd(m, row[i]) for i, row in enumerate(d)]
    ts = [1]*(n-len(high))+[t for _, t, _ in reversed(high)]
    assert [x*y for x, y in zip(low, ts)] == true
    if full:
        maps(a, ai, m, high, true)
    counts['Smith lists'] += 1


def lift(a, p, bound):
    """Expand the implicit lifts for small inputs and check the reconstruction test."""
    n = len(a)
    h = (2*n*max(abs(z) for row in a for z in row)).bit_length()
    x = p
    while x < 2**(4*h):
        x *= p
    ai = inv(a)
    ident = eye(n)

    def center(v):
        return (v+x//2) % x-x//2

    def residual(d, t):
        return [integers([Q(z-w, x**t) for z, w in zip(row, s)])
                for row, s in zip(ident, mul(a, d))]

    d1 = [[center(y.numerator*pow(y.denominator, -1, x)) for y in row] for row in ai]
    d, t = d1, 1
    r = residual(d, t)
    for _ in range(3):
        rr = mul(r, r)
        c = [[center(y) for y in row] for row in mul(d1, rr)]
        d = [[y+x**t*z+x**(2*t)*w for y, z, w in zip(row, s, f)]
             for row, s, f in zip(d, mul(d, r), c)]
        r = [integers([Q(z-w, x) for z, w in zip(row, s)]) for row, s in zip(rr, mul(a, c))]
        t = 2*t+1
        assert r == residual(d, t)
        assert max(abs(z) for row in d for z in row) <= x**t
    f = mul(ai, r)
    assert max(abs(z) for row in f for z in row) <= 2
    modulus = x
    while modulus <= 4*bound**2:
        modulus *= x
    assert x**t % modulus == 0
    residues = tr(mod(mul(d, r), modulus))
    for j, (col, y) in enumerate(zip(tr(f), residues)):
        assert order(col) == order(tr(ai)[j])
        candidate = []
        for val in y:
            poss = set()
            for den in range(1, bound+1):
                if den % p:
                    num = (val*den+modulus//2) % modulus-modulus//2
                    if abs(num) <= 2*bound:
                        poss.add(Q(num, den))
            assert len(poss) <= 1
            if not poss:
                break
            candidate.append(poss.pop())
        ok = len(candidate) == n and order(candidate) <= bound and mv(a, candidate) == tr(r)[j]
        assert ok == (order(col) <= bound)
        if ok:
            assert [v*x**t % 1 for v in candidate] == [v % 1 for v in tr(ai)[j]]
        counts['lift accepted' if ok else 'lift rejected'] += 1


def expansion(b, n, base):
    """Use column digits only in the top rows and Horner equations below."""
    a = [row[:] for row in b]

    def digits(z):
        return (1 if z >= 0 else -1)*(abs(z) % base), (1 if z >= 0 else -1)*(abs(z)//base)

    def add():
        for row in a:
            row.append(0)
        a.append([0]*(len(a)+1))
        return len(a)-1

    for j in range(n, len(b)):
        while any(abs(row[j]) >= base for row in a[:n]):
            k = add()
            a[k][k], a[k][j] = 1, -base
            for row in a[:n]:
                row[j], row[k] = digits(row[j])
            j = k
    for i in range(n, len(b)):
        while any(abs(x) >= base for x in a[i][:len(b)]):
            k = add()
            for j in range(len(b)):
                a[i][j], a[k][j] = digits(a[i][j])
            a[i][k], a[k][k] = base, -1
            i = k
    ai = inv(a)
    bi = inv(b)
    assert [row[:len(b)] for row in ai[:len(b)]] == bi
    for j in range(len(b)):
        assert order(tr(ai)[j]) == order(tr(bi)[j])
    counts['mixed expansions'] += 1


def bordered(a, p):
    n = len(a)
    for k in range(n, -1, -1):
        ss = list(combinations(range(n), k))
        pair = next(((i, j) for i in ss for j in ss
                     if det([[a[x][y] for y in j] for x in i]) % p), None)
        if pair:
            break
    i, j = pair
    b = [row+[int(t == u) for u in range(n) if u not in i] for t, row in enumerate(a)]
    b += [row+[0]*(n-k) for u, row in enumerate(eye(n)) if u not in j]
    assert det(b) % p
    w = [row[n:] for row in inv(b)[n:]]
    assert det(w)*det(b) == det(a)
    counts['bordered identities'] += 1


def run():
    for flat in product(range(-3, 4), repeat=4):
        a = [list(flat[:2]), list(flat[2:])]
        if det(a):
            check(a, 2, 1)
            check(a, 3, 2)
            bordered(a, 3)
            if det(a) % 3:
                lift(a, 3, 3)
    print('2x2 census', dict(counts), flush=True)
    for flat in product(range(-1, 2), repeat=9):
        a = [list(flat[i:i+3]) for i in (0, 3, 6)]
        if det(a):
            check(a, 1, 2)
            check(a, 2, 1)
    print('3x3 census', dict(counts), flush=True)
    for q in (4, 6, 8, 9):
        for flat in product(range(q), repeat=4):
            c = [[Q(y, q) for y in flat[i:i+2]] for i in (0, 2)]
            im = image(c, q)
            a, b, d, f = flat
            # Order of the image from the index of the lattice [C | qI].
            idx = gcd(a*f-b*d, q*a, q*b, q*d, q*f, q*q)
            size = 1
            for _, t, _ in im:
                size *= t
            assert size*idx == q*q
            if im:
                dual([x for x, _, _ in im], q)
            counts['modular images'] += 1

    def diag(ds):
        return [[v*x for x in row] for v, row in zip(ds, eye(len(ds)))]

    # Run the lifting and retraction argument for every small diagonal group
    # at every modulus in [1,12], including nonminimal annihilators.
    for a0, a1, m in product(range(1, 13), repeat=3):
        a = diag([a0, a1])
        ai = inv(a)
        true = [gcd(a0, a1), lcm(a0, a1)]
        mg = [[m*z % 1 for z in col] for col in tr(ai)]
        high = image(mg, lcm(a0, a1))
        # Add labels killed after multiplication by m. Lifts keep the same image.
        mixed = []
        for x, t, v in high:
            w = [z+d//gcd(d, m) for z, d in zip(v, (a0, a1))]
            assert [m*z % 1 for z in mv(ai, w)] == x
            if order(mv(ai, w)) != t*gcd(m, pow(t, m.bit_length(), m)):
                counts['unwanted prime components'] += 1
            mixed.append((x, t, w))
        maps(a, ai, m, mixed, true)
    assert counts['unwanted prime components']
    for ds in ([2, 2, 3, 3], [4, 9], [6, 10, 15], [12, 72, 360],
               [2**16, 3**10, 5**8, 7**6], [1, 1, 1, 2**64+1]):
        a = diag(ds)
        for cap in (2, 3, 9, 64):
            check(a, cap, 2)
            check(a, cap, 1)
        for j in range(len(a)-1):
            a[j] = [x+17*y for x, y in zip(a[j], a[j+1])]
        for j in range(len(a)-1, 0, -1):
            for row in a:
                row[j] -= 11*row[j-1]
        check(a, 9, 2)
    for a in ([[4, 0], [1, 4]], [[2, 1], [0, 2]], [[8, 0], [2, 4]],
              [[2, -1, 0], [0, 2, -1], [0, 0, 2]],
              [[2**75, 1, 2], [0, 2**65, 3], [0, 0, 35]]):
        check(a, 1, 1)
        check(a, 2, 2)
        bordered(a, 5)
    # A genuine nonsplit removal. First label has order 2 in a cyclic group of order 4.
    a = [[2, 1], [0, 2]]
    b = enlarge(a, tr(inv(a))[0])
    assert factors(a) == [1, 4] and factors(b) == [1, 1, 2]
    for base in (2, 7, 16):
        expansion([[3, 2, -135, 71], [-1, 5, 996, -84],
                   [375, -273, 1, -492], [-500, 35, 29, 0]], 2, base)
    for key in ('prefix', 'join', 'multiple removals in one join', 'mixed bases',
                'large column', 'lift accepted', 'lift rejected'):
        assert counts[key]
    print('PASS', dict(counts))


if __name__ == '__main__':
    run()
