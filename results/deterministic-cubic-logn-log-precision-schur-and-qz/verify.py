#!/usr/bin/env python3
"""Exact finite identity checks for the path and deflation argument."""
if not __debug__:
    raise SystemExit("Assertions required. Run python3 -IB verify.py")

from fractions import Fraction as F
from itertools import combinations
from math import ceil, comb, log2, prod
from decimal import Decimal as Dec, localcontext


def matrix(rows):
    return [[F(v) for v in row] for row in rows]


def eye(n):
    return matrix([[int(i == j) for j in range(n)] for i in range(n)])


def zero(n, m):
    return [[F(0)] * m for _ in range(n)]


def adj(a):
    return [list(row) for row in zip(*a)]


def mul(*args):
    a = args[0]
    for b in args[1:]:
        assert len(a[0]) == len(b)
        bt = adj(b)
        a = [[sum(x*y for x, y in zip(row, col) if x and y)
              for col in bt] for row in a]
    return a


def scale(c, a):
    return [[F(c)*v for v in row] for row in a]


def add(*args):
    a = args[0]
    assert all((len(b), len(b[0])) == (len(a), len(a[0])) for b in args)
    return [[sum(v) for v in zip(*rows)] for rows in zip(*args)]


def sub(a, b):
    return add(a, scale(-1, b))


def cat(*args):
    assert all(len(a) == len(args[0]) for a in args)
    return [sum(row, []) for row in zip(*args)]


def block(a, b, c, d):
    return cat(a, b) + cat(c, d)


def part(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def eliminate(a, inverse=False):
    n = len(a)
    w = cat(matrix(a), eye(n)) if inverse else matrix(a)
    ans = F(1)
    for j in range(n):
        k = next((h for h in range(j, n) if w[h][j]), None)
        if k is None:
            assert not inverse
            return F(0)
        if k != j:
            w[j], w[k] = w[k], w[j]
            ans = -ans
        b = w[j][j]
        ans *= b
        w[j] = [v/b for v in w[j]]
        for k in range(0 if inverse else j+1, n):
            if k != j and w[k][j]:
                c = w[k][j]
                w[k] = [s-c*t for s, t in zip(w[k], w[j])]
    return [row[n:] for row in w] if inverse else ans


def inv(a):
    return eliminate(a, True)


det = eliminate


def edge(y, r, q):
    n = len(y)
    g = cat(y, scale(-r, eye(n)))
    return add(mul(adj(g), g), scale(q/2, eye(2*n)))


def embed(a, shift, size):
    return zero(shift, len(a[0])) + a + zero(size-shift-len(a), len(a[0]))


def path(s, d):
    n = len(s)//2
    z = (d+1)*n
    return add(*(adj(embed(adj(embed(s, j*n, z)), j*n, z)) for j in range(d)))


def split(a, n):
    e = list(range(n)) + list(range(len(a)-n, len(a)))
    i = range(n, len(a)-n)
    return part(a, e, e), part(a, e, i), part(a, i, i)


def condense(a, n):
    b, c, j = split(a, n)
    return sub(b, mul(c, inv(j), adj(c)))


def blocks(s):
    n = len(s)//2
    i, j = range(n), range(n, 2*n)
    return part(s, i, i), part(s, i, j), part(s, j, j)


def merge(s):
    a, c, b = blocks(s)
    k = inv(add(a, b))
    h = scale(-1, mul(c, k, c))
    return block(sub(a, mul(c, k, adj(c))), h, adj(h),
                 sub(b, mul(adj(c), k, c)))


def check_minors():
    count = 0
    for m in (2, 3):
        y = matrix([[1, 2], [-3, F(1, 3)]])
        r, g = F(5, 4), F(7, 5)
        n = 2*(m-1)

        def design(x):
            rows = []
            for j in range(m):
                a = zero(2, 2*(m+1))
                for i, row in enumerate(cat(y, scale(-x, eye(2)))):
                    a[i][2*j:2*j+4] = row
                rows.extend(row[2:-2] for row in a)
            return rows + scale(F(1, 32), eye(n))

        b, bp, bm = [design(x) for x in (r, r*g, r/g)]
        d, dp, dm = [det(mul(adj(x), x)) for x in (b, bp, bm)]
        assert d*d <= dp*dm
        proj = mul(b, inv(mul(adj(b), b)), adj(b))
        assert mul(proj, proj) == proj
        cross = part(proj, range(2), range(n, n+2))
        s = condense(path(edge(y, r, F(1, 1024)), m), 2)
        assert blocks(s)[1] == scale(r, mul(adj(y), cross))
        for k in (1, 2):
            for i in combinations(range(2), k):
                for j in combinations(range(n, n+2), k):
                    val = det(part(proj, i, j))
                    total = F(0)
                    for rest in combinations(range(len(b)), n-k):
                        if set(rest).intersection(i+j):
                            continue
                        term = det([b[h] for h in i+rest])*det([b[h] for h in j+rest])
                        tilted = det([bp[h] for h in i+rest])*det([bm[h] for h in j+rest])
                        assert tilted == term*g**(k*(m-1))
                        total += tilted
                    assert total == d*val*g**(k*(m-1))
                    assert total**2 <= dp*dm
                    count += 1
    print("tilted projection minors", count)


def check_updates():
    # Nonnormal base, hidden near-zero pivot and a rank-one change.
    n = 3
    y = matrix([[1, 3, 0], [0, 1, 4], [0, 0, 1]])
    x, z = matrix([[1], [0], [-1]]), matrix([[0], [F(1, 16)], [1]])
    yy = add(y, mul(x, adj(z)))
    q, r = F(1, 2**40), F(1)
    s, t = edge(y, r, q), edge(yy, r, q)
    old, new = s, t
    g, gg = [cat(w, scale(-r, eye(n))) for w in (y, yy)]
    h = z + zero(n, 1)
    u, v = cat(mul(adj(gg), x), h), cat(h, mul(adj(g), x))
    assert sub(t, s) == mul(u, adj(v))
    denom = F(1)
    for d in (2, 4, 8):
        a, b = path(s, 2), path(t, 2)
        _, c, j = split(a, n)
        _, cc, jj = split(b, n)
        denom = denom**2 * det(j)
        assert det(split(path(old, d), n)[2]) == denom
        uu, vv = [cat(embed(w, 0, 3*n), embed(w, n, 3*n)) for w in (u, v)]
        assert sub(b, a) == mul(uu, adj(vv))
        ui, vi = uu[n:2*n], vv[n:2*n]
        k = inv(j)
        small = add(eye(len(ui[0])), mul(adj(vi), k, ui))
        kk = sub(k, mul(k, ui, inv(small), adj(vi), k))
        assert kk == inv(jj)
        assert inv(small) == sub(eye(len(ui[0])), mul(adj(vi), kk, ui))
        u = sub(uu[:n] + uu[2*n:], mul(cc, kk, ui))
        v = sub(vv[:n] + vv[2*n:], mul(c, k, vi))
        s, t = merge(s), merge(t)
        assert s == condense(path(old, d), n)
        assert t == condense(path(new, d), n)
        assert sub(t, s) == mul(u, adj(v))
        assert len(u[0]) == 2*d
    # Core continuation with overlapping endpoint spans and cancellation.
    u = matrix([[1, 0], [0, 1], [0, 0]])
    v = matrix([[0, 0], [1, 0], [0, 1]])
    z = matrix([[0, F(1, 4)], [F(1, 3), 0]])
    c = mul(u, z, adj(v))
    s = block(eye(n), c, adj(c), eye(n))
    j = scale(2, eye(n))
    for _ in range(5):
        k = inv(j)
        z = scale(-1, mul(z, adj(v), k, u, z))
        j = sub(j, add(mul(c, k, adj(c)), mul(adj(c), k, c)))
        c = mul(u, z, adj(v))
        s = merge(s)
        a, b, e = blocks(s)
        assert (b, add(a, e)) == (c, j)
    print("updated path sizes 2, 4, 8 and five compressed merges")


def real(a):
    # Complex scalar entries represented by ordered pairs.
    rows = []
    for row in a:
        rows.extend(cat(*(matrix([[x, -y], [y, x]]) for x, y in row)))
    return rows


def power(a, k):
    out = eye(len(a))
    for _ in range(k):
        out = mul(out, a)
    return out


def twist(s, z):
    v = eye(len(z)) + z
    return inv(mul(adj(v), s, v))


def expand(levels, z):
    d = 2**(len(levels)-1)
    xs = [None]*(d+1)
    xs[0] = twist(levels[-1], z)
    xs[d] = mul(z, xs[0])
    for h in reversed(range(len(levels)-1)):
        k = 2**h
        a, c, b = blocks(levels[h])
        for i in range(0, d, 2*k):
            xs[i+k] = scale(-1, mul(inv(add(a, b)),
                                     add(mul(adj(c), xs[i]), mul(c, xs[i+2*k]))))
    return xs[:-1]


def check_filter():
    n = 4
    one = eye(n)
    imag = real([[(0, 1), (0, 0)], [(0, 0), (0, 1)]])
    roots = [power(imag, k) for k in range(4)]
    y = real([[(0, 1), (2, -1)], [(0, 0), (0, 1)]])
    p, t = 8, F(1, 1024)
    qs = [t*t*(1+F(j, p)) for j in range(1, p+1)]
    coeff = [prod(qs)/prod(w-q for w in qs if w != q) for q in qs]
    assert sum(coeff) == 0
    for v in (F(0), t*t, 4*t*t, 256*t*t, F(10**6)):
        assert sum(a/(v+q) for a, q in zip(coeff, qs)) == prod(q/(v+q) for q in qs)
    for case in (y, zero(n, n), real([[(0, 0), (1, 0)], [(0, 0), (0, 0)]])):
        exact = [one for _ in roots]
        approx = [zero(n, n) for _ in roots]
        avgs = {}
        for q, a in zip(qs, coeff):
            s = edge(case, F(1), q)
            levels = [s, merge(s), merge(merge(s))]
            vals = []
            for i, z in enumerate(roots):
                f = sub(case, z)
                sol = inv(add(mul(adj(f), f), scale(q, one)))
                vals.append(sol)
                exact[i] = scale(q, mul(exact[i], sol))
            for h in (0, 1, 2):
                d = 2**h
                for j in range(4//d):
                    group = list(range(j, 4, 4//d))
                    z = power(roots[j], d)
                    avg = twist(levels[h], z)
                    assert avg == scale(F(1, d), add(*(vals[i] for i in group)))
                    avgs[h, j] = add(avgs.get((h, j), zero(n, n)), scale(a, avg))
                    xs = expand(levels[:h+1], z)
                    for i in group:
                        got = add(*(mul(power(adj(roots[i]), b), x) for b, x in enumerate(xs)))
                        assert got == vals[i]
                        if h == 1:
                            approx[i] = add(approx[i], scale(a, got))
        assert approx == exact
        for h in (1, 2):
            for j in range(4//2**h):
                assert scale(2, avgs[h, j]) == add(avgs[h-1, j], avgs[h-1, j+4//2**h])
        tr = lambda a: sum(a[i][i] for i in range(n))
        if case == y:
            assert tr(avgs[2, 0]) > F(1, 2**(4*p))
            j = max((0, 1), key=lambda k: tr(avgs[1, k]))
            col = max(range(n), key=lambda k: avgs[1, j][k][k])
            i = max((j, j+2), key=lambda k: approx[k][col][col])
            x = [[row[col]] for row in approx[i]]
            res = mul(sub(case, roots[i]), x)
            assert i == 1 and sum(v*v for v, in res) <= (17*t)**2*sum(v*v for v, in x)
        else:
            assert tr(avgs[2, 0]) < F(1, 2**(4*p))
    print("complex twists, dyadic grid descent and order-eight rational filter passed")


def check_radius():
    # Reduced scales. The determinant secants are the only Decimal tests.
    with localcontext() as ctx:
        ctx.prec = 100
        l, m, n = 16, 128, 2
        y = matrix([[1, 3], [0, F(63, 64)]])
        def dec(x):
            return Dec(x.numerator)/Dec(x.denominator)
        values, coords = [], []
        for j in range(2*l+1):
            r = F(63, 64)+F(j, 64*l)
            coords.append(dec(r).ln())
            f = Dec(0)
            for q in (F(1, 2**30), F(3, 2**30)):
                s = edge(y, r, q)
                d = Dec(0)
                for depth in range(7):
                    a, c, b = blocks(s)
                    d = 2*d + dec(det(add(a, b))).ln()
                    s = merge(s)
                f += d
            values.append(f)
        slopes = [(values[j+1]-values[j])/(coords[j+1]-coords[j]) for j in range(2*l)]
        tol = Dec('1e-80')
        assert -tol <= slopes[0] and slopes[-1] <= 4*m*n+tol
        assert all(a <= b+tol for a, b in zip(slopes, slopes[1:]))
        lo, hi = 0, l
        while hi-lo > 1:
            mid = (lo+hi)//2
            if slopes[mid]-slopes[lo] < slopes[hi]-slopes[mid]:
                hi = mid
            else:
                lo = mid
        assert slopes[hi]-slopes[lo] <= Dec(4*m*n)/l + tol
    print("100-digit convexity and adaptive radius search passed")


def check_safe():
    # Test the orientation of the predecessor block on a nonorthogonal projector.
    x = matrix([[0, 3], [0, 2]])
    n = 2
    g = cat(eye(n), scale(-1, x))
    s = mul(adj(g), g)
    levels = [s]
    for _ in range(4):
        levels.append(merge(levels[-1]))
    xs = expand(levels, eye(n))
    mean = sub(xs[0], mul(xs[-1], adj(x)))
    assert mean == inv(sub(eye(n), power(x, 16)))
    proj = matrix([[1, F(-3, 2)], [0, 0]])
    assert mul(proj, proj) == proj and mul(x, proj) == mul(proj, x)
    assert max(abs(v) for row in sub(mean, proj) for v in row) < F(1, 2**15)
    # Nilpotent in hidden coordinates, exact discrete Stein mean.
    h = scale(F(1, 3), matrix([[1, 2, 2], [2, 1, -2], [2, -2, 1]]))
    assert mul(h, adj(h)) == eye(3)
    x = mul(h, matrix([[0, 100, 0], [0, 0, -4], [0, 0, 0]]), adj(h))
    g = cat(eye(3), scale(-1, x))
    s = mul(adj(g), g)
    d = twist(merge(merge(s)), eye(3))
    assert sub(d, mul(x, d, adj(x))) == eye(3)
    assert mul(adj(h), d, h) == matrix([[170001, 0, 0], [0, 17, 0], [0, 0, 1]])
    # Test a skinny span with an exactly rank-deficient Gram matrix.
    u = matrix([[1, 1], [0, 0], [0, 0]])
    assert det(mul(adj(u), u)) == 0
    assert mul(matrix([[1, 0, 0], [0, 0, 0], [0, 0, 0]]), u) == u
    print("oriented projector mean, hidden Stein metric and deficient span passed")


def check_deflation():
    a = matrix([[1, 2, 3], [0, 1, 5], [0, 0, 1]])
    x = matrix([[F(1, 3)], [F(2, 3)], [F(2, 3)]])
    w = add(x, matrix([[1], [0], [0]]))
    h = sub(eye(3), scale(2/mul(adj(w), w)[0][0], mul(w, adj(w))))
    assert mul(h, h) == eye(3)
    assert mul(h, x) == matrix([[-1], [0], [0]])
    y = mul(h, a, h)
    assert mul(y, x) == x
    assert mul(h, y, h) == a
    # A singular pencil with an identically vanishing determinant.
    alpha = F(1, 2**20)
    b = matrix([[1, 0, 0], [0, 0, 0], [0, 0, 0]])
    aa = matrix([[0, 1, 0], [0, 0, 0], [0, 0, 0]])
    j = matrix([[1, 0, 0], [0, 2*alpha, 0], [0, 0, 2*alpha]])
    for z in range(-4, 5):
        assert det(sub(aa, scale(z, b))) == 0
    bb = mul(h, b, h)
    bp = mul(h, j, h)
    a = mul(h, aa, h)
    c = scale(alpha/2, mul(inv(bp), a))
    t = mul(h, c, h)
    assert scale(2/alpha, mul(h, j, t, h)) == a
    assert sum(v*v for row in sub(bp, bb) for v in row) == 8*alpha**2
    assert all(t[i][k] == 0 for i in range(3) for k in range(i))
    # Rectangle containment at the extreme permitted radii.
    for i in range(-64, 65):
        for j in range(-64, 65):
            x, y = F(i, 64), F(j, 64)
            d = (16+x)**2+y*y
            if d <= F(65, 4)**2:
                assert -1 <= x <= F(1, 2)
            if d >= F(63, 4)**2:
                assert F(-1, 2) <= x <= 1
    print("reflector, singular pencil repair and rectangle containment passed")


def check_rounding():
    # Exact rounding to nearest on a 160-bit grid, including a near pole.
    unit = 2**160
    def grid(a):
        return [[F(round(v*unit), unit) for v in row] for row in a]
    def product(*args):
        a = args[0]
        for b in args[1:]:
            a = grid(mul(a, b))
        return a
    y = matrix([[1, 1], [0, 1]])
    s = edge(y, F(1), F(1, 2**32))
    exact, stored = s, grid(s)
    for _ in range(6):
        a, c, b = blocks(stored)
        k = grid(inv(add(a, b)))
        cross = scale(-1, product(c, k, c))
        stored = block(sub(a, product(c, k, adj(c))), cross, adj(cross),
                       sub(b, product(adj(c), k, c)))
        exact = merge(exact)
        assert max(abs(v) for row in sub(stored, exact) for v in row) < F(1, 2**120)
    assert max(abs(v) for row in sub(grid(twist(stored, eye(2))),
                                      twist(exact, eye(2))) for v in row) < F(1, 2**80)
    print("160-bit rounded merges at a defective pole passed")



def diag(a, b):
    return block(a, zero(len(a), len(b[0])), zero(len(b), len(a[0])), b)


def check_cached():
    # Two successive rank-one seeds, one dependent. Test unchanged maps.
    n = 2
    y = matrix([[1, 3], [0, 1]])
    g = cat(y, scale(-1, eye(n)))
    q = F(1, 2**18)
    prior = {}
    for count in (1, 2):
        a = matrix([[1, 1][:count], [0, 0][:count]])
        b = matrix([[1, -1][:count], [2, -2][:count]]) + zero(n, count)
        s = edge(y, F(1), q)
        gg = add(g, mul(a, adj(b)))
        t = add(mul(adj(gg), gg), scale(q/2, eye(2*n)))
        u = cat(mul(adj(g), a), b)
        z = block(zero(count, count), eye(count), eye(count), mul(adj(a), a))
        inputs, core, base, changed = u, z, s, t
        for d in (1, 2, 4):
            assert add(s, mul(u, z, adj(u))) == t
            if count == 1:
                prior[d] = u
            else:
                assert s == t
                assert part(u, range(2*n), range(0, 4*d, 2)) == prior[d]
            x, c, e = blocks(s)
            p0 = inv(add(x, e))
            v = cat(embed(u, 0, 3*n), embed(u, n, 3*n))
            ui = v[n:2*n]
            ue = v[:n]+v[2*n:]
            z2 = diag(z, z)
            u = sub(ue, mul(c+adj(c), p0, ui))
            z = mul(inv(add(eye(len(z2)), mul(z2, adj(ui), p0, ui))), z2)
            s, t = merge(s), merge(t)
            assert add(s, mul(u, z, adj(u))) == t
            # One-shot augmented-core formula (7).
            core = diag(core, core)
            inputs = cat(embed(inputs, 0, (2*d+1)*n), embed(inputs, d*n, (2*d+1)*n))
            big = split(path(changed, 2*d), n)[2]
            w = inputs[n:-n]
            assert z == sub(core, mul(core, adj(w), inv(big), w, core))
            base_component = split(path(base, 2*d), n)[2]
            assert big == add(base_component, mul(w, core, adj(w)))
    # Equation (8) on a proper subspace, singular change core, dense base.
    f = scale(F(1, 3), matrix([[1, 2], [2, 1], [2, -2]]))
    assert mul(adj(f), f) == eye(2)
    j = matrix([[3, 1, 0], [1, 4, 1], [0, 1, 7]])
    p0 = inv(j)
    pf = mul(p0, f)
    for d in [zero(2, 2), matrix([[1, -1], [-1, 1]]), matrix([[0, -1], [-1, 0]])]:
        core = mul(inv(add(eye(2), mul(d, adj(f), pf))), d)
        answer = sub(p0, mul(pf, core, adj(pf)))
        assert answer == inv(add(j, mul(f, d, adj(f))))
    print("cached images, dependent appends, one-shot cores and projected inverses passed")


def check_loads():
    # Realification of two complex coordinates and two real RHS per load.
    y = real([[(0, 1), (2, -1)], [(0, 0), (0, 1)]])
    z = matrix([[F(3, 5), F(-4, 5)], [F(4, 5), F(3, 5)]])
    zz = diag(z, z)
    q = F(1, 2**20)
    rhs = eye(2)+zero(2, 2)
    s = edge(y, F(1), q)
    loads = rhs+zero(4, 2)
    for d in (1, 2, 4, 8):
        twist_matrix = power(zz, d)
        b = add(loads[:4], mul(adj(twist_matrix), loads[4:]))
        values = mul(twist(s, twist_matrix), b)
        target = sub(y, zz)
        direct = mul(inv(add(mul(adj(target), target), scale(q, eye(4)))), rhs)
        assert mul(values, sum([power(z, h) for h in range(d)], [])) == direct
        # The conjugate weight gives a different result on this sample.
        if d > 1:
            assert mul(values, sum([power(adj(z), h) for h in range(d)], [])) != direct
        x, c, e = blocks(s)
        a = cat(embed(loads, 0, 12), embed(loads, 4, 12))
        loads = sub(a[:4]+a[8:], mul(c+adj(c), inv(add(x, e)), a[4:8]))
        s = merge(s)
    print("all-site loads and positive Fourier sign at non-real twists passed")


def check_trimmed():
    # Simulate the long simultaneous search without storing a grid.
    for p in (128, 512):
        g = 2**(p//2-5)
        for center in (1, 2, g//3, g//2, g//2+1, 7*g//8, g-1, g):
            def slope(i):
                return sum(F(p*p, j+1) for j in range(10)
                           if i >= center+(j-5)*(g//1024))
            def estimate(i):
                return slope(i)+F(1 if i % 2 else -1, 100)
            lo, hi = 1, g
            history = []
            while hi-lo >= 100*p:
                h = len(history)
                assert F(g, 4*2**h) <= hi-lo <= F(2*g, 2**h)
                assert slope(hi)-slope(lo) <= F(4*p*p, 2**h)+1
                history.append((lo, hi))
                trim = (hi-lo)//(10*p)
                lo, hi = lo+trim, hi-trim
                mid = (lo+hi)//2
                if estimate(mid)-estimate(lo) < estimate(hi)-estimate(mid):
                    hi = mid
                else:
                    lo = mid
            index = (lo+hi)//2
            assert len(history) < p//2
            for h, (a, b) in enumerate(history):
                assert min(index-a, b-1-index)*1000*p*2**h >= g
    print("shared-radius trimmed search with concentrated jumps passed")


def check_cost_and_seed():
    assert 8**300*21**105*38**190 < 60**300*6**228
    a, m, k = F(12, 5), F(29, 100), F(2, 5)
    w = max(1-m, k+m)
    assert a-k == 2 and 1+w*(a-1) < 2 and 1+2*m < 2
    # Verify the full Laurent coefficient array through degree zero.
    coeff = {}
    def term(shift, factor, choices):
        for i, x in choices:
            for j, y in choices:
                for h, z in choices:
                    degree = shift+x+y+z
                    if degree <= 0:
                        key = (i, j, h, degree)
                        coeff[key] = coeff.get(key, 0)+factor
    for i in range(1, 7):
        term(-2, 1, [(0, 0), (i, 1)])
    term(-3, -1, [(0, 0)]+[(i, 2) for i in range(1, 7)])
    term(-3, 1, [(0, 0), (7, 3)])
    term(-2, -6, [(0, 0), (7, 3)])
    expected = {}
    for i in range(1, 8):
        triple = (0, i, i) if i < 7 else (0, 0, 7)
        for h in range(3):
            expected[triple[h:]+triple[:h]+(0,)] = 1
    assert {k: v for k, v in coeff.items() if v} == expected
    # Numerical slack in the O(log(n) log(n/e)) scales, simultaneous search and rounding recurrences.
    for n_val in (2, 10, 1000, 10**6):
        kn = ceil(log2(2 * n_val))
        n0 = 1 << kn
        for l in (34 + kn, 100 + kn, 10000 + kn):
            p = 1 << ceil(log2(10000 * l * kn))
            assert p < 20000 * l * kn
            assert 20 * l + 800 * l * kn + 8 * l <= p // 10
            assert 20 + 2 * ceil(log2(p)) + kn < p // 2 - 2
            assert 10**4 * p**4 > 7 * 10**8
            assert 20 * l > 10 * kn and 80 * n_val < n0**10
            b_w = 10**8 * p
            assert p + 1 < b_w
            assert 410000 * p + 2 * b_w < (10**7 * b_w) // 3
            assert 34000 * b_w + 900 * b_w < 10**7 * b_w
            assert 17 * kn < 20 * b_w
    assert F(3, 4)**3 < F(1, 2)
    print("square seed, entropy inequality and O(log(n) log(n/e)) scale bounds passed")


def merge_two(s1, s2):
    d1, c1, e1 = blocks(s1)
    d2, c2, e2 = blocks(s2)
    k = inv(add(e1, d2))
    d = sub(d1, mul(c1, k, adj(c1)))
    e = sub(e2, mul(adj(c2), k, c2))
    c = scale(-1, mul(c1, k, c2))
    return block(d, c, adj(c), e)


def check_base_loads_and_raw_cores():
    # Section 4.1-4.3: base loads (2)-(3), single cutoff (4)-(5), raw dependent cores (6)-(7)
    # with zero/repeated columns and exact cancellation.
    n = 2
    y = matrix([[1, 3], [0, 1]])
    r, q = F(1), F(1, 2**16)
    g0 = cat(y, scale(-r, eye(n)))
    a_upd = matrix([[1, 1, 0], [0, 0, 1]])
    b_upd = matrix([[1, -1, F(1, 4)], [2, -2, -1]]) + zero(n, 3)
    g1 = add(g0, mul(a_upd, adj(b_upd)))
    s0_1 = edge(y, r, q)
    s1_1 = add(mul(adj(g1), g1), scale(q / 2, eye(2 * n)))
    u1 = cat(mul(adj(g0), a_upd), b_upd)
    z1 = block(zero(3, 3), eye(3), eye(3), mul(adj(a_upd), a_upd))
    assert sub(s1_1, s0_1) == mul(u1, z1, adj(u1))
    b_probe = matrix([[1], [0]]) + zero(n, 1)
    l_arr = cat(u1, b_probe)
    q_arr = zero(len(l_arr[0]), len(l_arr[0]))
    sd, zd = s0_1, z1
    for _ in (1, 2):
        d0, c0, e0 = blocks(sd)
        pd = inv(add(d0, e0))
        le = cat(l_arr[:n], zero(n, len(l_arr[0]))) + cat(zero(n, len(l_arr[0])), l_arr[n:])
        li = cat(l_arr[n:], l_arr[:n])
        bd = c0 + adj(c0)
        l_arr = sub(le, mul(bd, pd, li))
        q_arr = add(diag(q_arr, q_arr), mul(adj(li), pd, li))
        zd = diag(zd, zd)
        sd = merge(sd)
    u_idx = [7 * e + k for e in range(4) for k in range(6)]
    b_idx = [7 * e + 6 for e in range(4)]
    lu, lb = part(l_arr, range(2 * n), u_idx), part(l_arr, range(2 * n), b_idx)
    quu, qub = part(q_arr, u_idx, u_idx), part(q_arr, u_idx, b_idx)
    zc = mul(inv(add(eye(len(u_idx)), mul(zd, quu))), zd)
    sm_changed = add(sd, mul(lu, zc, adj(lu)))
    lb_changed = sub(lb, mul(lu, zc, qub))
    assert sm_changed == condense(path(s1_1, 4), n)
    p4_ch = path(s1_1, 4)
    _, d_ei, d_ii = split(p4_ch, n)
    t_full = zero(5 * n, 4)
    for h in range(4):
        t_full[h * n][h] = F(1)
    assert lb_changed == sub(t_full[:n] + t_full[4 * n:], mul(d_ei, inv(d_ii), t_full[n:4 * n]))
    # Section 4.3 raw dependent cores (6)-(7) including zero and repeated columns.
    d0, c0, e0 = blocks(sd)
    v = cat(lu[:n], lu[n:], c0, eye(n), zero(n, 1))
    w, nu = len(v[0]), len(u_idx)
    k11, k12, k22 = zero(w, w), zero(w, w), zero(w, w)
    for i in range(nu):
        for j in range(nu):
            k11[i][j] = k12[i][nu + j] = k22[nu + i][nu + j] = zc[i][j]
    for i in range(n):
        k12[2 * nu + i][2 * nu + n + i] = F(1)
    k1 = block(k11, k12, adj(k12), k22)
    vv = diag(v, v)
    assert add(diag(d0, e0), mul(vv, k1, adj(vv))) == sm_changed
    pm = inv(add(d0, e0))
    g_gram = mul(adj(v), pm, v)
    kl, s_cur = k1, sm_changed
    for _ in range(2):
        ak, bk, ek = part(kl, range(w), range(w)), part(kl, range(w), range(w, 2 * w)), part(kl, range(w, 2 * w), range(w, 2 * w))
        aa, bb, dd = diag(ak, ek), bk + adj(bk), add(ek, ak)
        kl = sub(aa, mul(bb, g_gram, inv(add(eye(w), mul(dd, g_gram))), adj(bb)))
        s_cur = merge(s_cur)
        assert add(diag(d0, e0), mul(vv, kl, adj(vv))) == s_cur
    d_tw = add(part(kl, range(w), range(w)), part(kl, range(w, 2 * w), range(w, 2 * w)),
               scale(-1, part(kl, range(w), range(w, 2 * w))), scale(-1, part(kl, range(w, 2 * w), range(w))))
    inv_tw = sub(pm, mul(pm, v, inv(add(eye(w), mul(d_tw, g_gram))), d_tw, adj(v), pm))
    assert inv_tw == twist(s_cur, scale(-1, eye(n)))
    print("Section 4 base loads (2)-(5) and raw dependent cores (6)-(7) passed")


def check_binomial_and_bottomup_projector():
    # Exact dyadic binomial filter (8) computed iteratively without factorials.
    for p in (2, 4, 8, 16):
        t = F(1, 1024)
        qs = [t * t * (1 + F(i, p)) for i in range(1, p + 1)]
        c0 = 1
        for k in range(1, p + 1):
            assert (c0 * (p + k)) % k == 0
            c0 = (c0 * (p + k)) // k
        assert c0 == comb(2 * p, p)
        bs = [1]
        for i in range(1, p):
            assert (bs[-1] * (p - i)) % i == 0
            bs.append((bs[-1] * (p - i)) // i)
        a_binom = [((-1) ** i) * (t * t) * c0 * bs[i] for i in range(p)]
        a_direct = [prod(qs) / prod(w - q for w in qs if w != q) for q in qs]
        assert a_binom == a_direct and sum(a_binom) == 0
        for a in a_binom:
            assert a.denominator & (a.denominator - 1) == 0
        for v in (F(0), t * t, 256 * t * t, F(10**5)):
            assert sum(a / (v + q) for a, q in zip(a_binom, qs)) == prod(q / (v + q) for q in qs)
    # Bottom-up (0, 1) two-site spectral projector (9)-(10) on defective 3x3 X (no top-down midpoint).
    x = matrix([[F(1, 2), 3, 0], [0, F(1, 2), 2], [0, 0, 2]])
    n = 3
    g = cat(eye(n), scale(-1, x))
    s1 = mul(adj(g), g)
    pows = [s1]
    for _ in range(3):
        pows.append(merge(pows[-1]))
    s_m1 = pows[0]
    for s in pows[1:]:
        s_m1 = merge_two(s_m1, s)
    assert s_m1 == condense(path(s1, 15), n)
    d_m1, c_m1, e_m1 = blocks(s_m1)
    h01 = add(s1, block(e_m1, adj(c_m1), c_m1, d_m1))
    h01_inv = inv(h01)
    d00, d01 = part(h01_inv, range(n), range(n)), part(h01_inv, range(n), range(n, 2 * n))
    assert sub(d00, mul(d01, adj(x))) == inv(sub(eye(n), power(x, 16)))
    print("exact dyadic binomial filter (8) and bottom-up (0,1) projector (9)-(10) passed")


if __name__ == "__main__":
    check_minors()
    check_updates()
    check_filter()
    check_radius()
    check_safe()
    check_deflation()
    check_rounding()
    check_cached()
    check_loads()
    check_trimmed()
    check_cost_and_seed()
    check_base_loads_and_raw_cores()
    check_binomial_and_bottomup_projector()
    print("All finite checks passed.")
