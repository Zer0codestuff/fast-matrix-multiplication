"""Exact integer checks of selected finite instances in PROOF.md.

The fixed-point kernels round complex components to a common dyadic grid.
Certificates compare raw integer products at their true denominator.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

BITS = 288
D = 1 << BITS
Z, O, I = (0, 0), (D, 0), (0, D)
checks = {}


def check(test, name):
    if not test:
        raise ArithmeticError(name)
    checks[name] = checks.get(name, 0) + 1


def rounded(a, b):
    if b < 0:
        return rounded(-a, -b)
    return (a + b // 2) // b


def number(a, b=1):
    return rounded(a * D, b), 0


def neg(z):
    return -z[0], -z[1]


def bar(z):
    return z[0], -z[1]


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def minus(a, b):
    return a[0] - b[0], a[1] - b[1]


def raw(a, b):
    return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])


def scaled(z, n):
    return z[0] * n, z[1] * n


def norm2(a):
    return a[0]**2 + a[1]**2


def shrink(a, d=D):
    return rounded(a[0], d), rounded(a[1], d)


def times(a, b):
    return shrink(raw(a, b))


def divide(a, b):
    return shrink(scaled(raw(a, bar(b)), D), norm2(b))


def matrix(n, m, f):
    return [[f(i, j) for j in range(m)] for i in range(n)]


def eye(n):
    return matrix(n, n, lambda i, j: O if i == j else Z)


def star(a):
    return [[bar(x) for x in row] for row in zip(*a)]


def hcat(a, b):
    return [x+y for x, y in zip(a, b, strict=True)]


def entrywise(a, f):
    return [[f(x) for x in row] for row in a]


def add(a, b, op=plus):
    return matrix(len(a), len(a[0]), lambda i, j: op(a[i][j], b[i][j]))


def sub(a, b):
    return add(a, b, minus)


def scale(a, z):
    return entrywise(a, lambda x: times(x, z))


def isum(values):
    x, y = 0, 0
    for u, v in values:
        x += u
        y += v
    return x, y


def mm(a, b, unrounded=False):
    if len(a[0]) != len(b):
        raise ValueError("matrix shapes")
    cols = list(zip(*b))
    c = [[isum(raw(x, y) for x, y in zip(row, col))
          for col in cols] for row in a]
    return c if unrounded else entrywise(c, shrink)


def chain(*args):
    a = args[0]
    for b in args[1:]:
        a = mm(a, b)
    return a


def inverse(a):
    n = len(a)
    c = hcat(a, eye(n))
    for j in range(n):
        k = max(range(j, n), key=lambda i: norm2(c[i][j]))
        c[j], c[k] = c[k], c[j]
        p = c[j][j]
        c[j] = [divide(x, p) for x in c[j]]
        for i in range(n):
            if i != j:
                f = c[i][j]
                c[i] = [minus(x, times(f, y)) for x, y in zip(c[i], c[j])]
    return [row[n:] for row in c]


def trace(a):
    return isum(a[i][i] for i in range(len(a)))


def fro2(a):
    return sum(norm2(x) for row in a for x in row)


def cert(a, *factors, name, bits=110):
    b = factors[0]
    den = D
    for c in factors[1:]:
        b = mm(b, c, True)
        den *= D
    gap = sub(entrywise(a, lambda z: scaled(z, den // D)), b)
    check(fro2(gap) << (2*bits) <= den**2, name)


def roots(n):
    z, k = neg(O), 2
    while k < n:
        x = isqrt(D*(D + z[0])//2)
        y = isqrt(D*(D - z[0])//2)
        z, k = (x, y), 2*k
    if n != k:
        raise ValueError(n)
    v = O
    for _ in range(n):
        yield v
        v = times(v, z)
    check(norm2(minus(v, O)) << 300 <= D*D, "root closure")


def hermitian(a):
    return scale(add(a, star(a)), number(1, 2))


def average_sum(terms):
    out = None
    for a in terms:
        out = a if out is None else add(out, a)
    return out


def circle_test():
    # A nonnormal strict contraction with a zero leading pivot in T.
    t = [[Z, number(3, 8), (0, D//4)],
         [number(1, 8), number(-1, 4), Z],
         [(0, D//8), number(1, 4), number(1, 8)]]
    check(2*fro2(t) < D*D, "contraction")
    h = inverse(sub(eye(3), mm(t, star(t))))
    responses, angles, children = [], [], []
    for z in roots(64):
        n = sub(eye(3), scale(t, z))
        r = inverse(n)
        d = chain(star(n), h, n)
        p = sub(add(r, star(r)), eye(3))
        cert(eye(3), d, p, name="Poisson representation")
        u = [n[0][1:]]
        v = [[row[0]] for row in n[1:]]
        g = inverse(sub([row[1:] for row in n[1:]], mm(v, u)))
        children.append(g)
        angles.append(z)
        responses.append(r)
        right = scale(u, neg(O)) + eye(2)
        left = hcat(scale(v, neg(O)), eye(2))
        pivot = matrix(3, 3, lambda i, j: O if i == j == 0 else Z)
        cert(r, add(pivot, chain(right, g, left)), name="bordered solve")

    # Upward matrix moments for two affine lifts. No raw inverse in this sum.
    mom = [average_sum(scale(g, (O, z, times(z, z))[q])
                       for z, g in zip(angles, children)) for q in range(3)]
    u = [t[0][1:]]
    v = [[row[0]] for row in t[1:]]
    top = plus(number(64), chain(u, mom[2], v)[0][0])
    assembled = hcat([[top]], mm(u, mom[1])) + hcat(mm(mom[1], v), mom[0])
    cert(average_sum(responses), assembled, name="upward moments")
    for j in (0, 1, 2):
        a = average_sum(scale(sub(add(r, star(r)), eye(3)),
                              (O, bar(z), bar(times(z, z)))[j])
                        for r, z in zip(responses, angles))
        cert((eye(3), t, mm(t, t))[j], scale(a, number(1, 64)),
             bits=54, name="Laurent coefficients")


def qr(a):
    # Square modified Gram-Schmidt on the stored inputs.
    vectors = []
    for col in zip(*a):
        v = [[x] for x in col]
        for q in vectors:
            v = sub(v, scale(q, mm(star(q), v)[0][0]))
        length = isqrt(fro2(v))
        v = entrywise(v, lambda x: divide(x, (length, 0)))
        vectors.append(v)
    return matrix(len(a), len(a), lambda i, j: vectors[j][i][0])


def masked(a):
    return matrix(len(a), len(a), lambda i, j: a[i][j] if i <= j else Z)


def certify_pair(a, q, t, v, label):
    n = len(a)
    for u in (q, v):
        cert(eye(n), star(u), u, name=label+" Gram", bits=80)
    check(all(t[i][j] == Z for i in range(n) for j in range(i)), label+" mask")
    cert(a, q, t, star(v), name=label+" residual", bits=80)


def batch_test():
    # Similarity of a cyclic permutation by a nonunitary diagonal matrix.
    n = 4
    a = matrix(n, n, lambda i, j: number((1, 2, 4, 2)[i], 8)
               if j == (i+1) % n else Z)
    small = number(1, 1 << 100)
    delta2 = number(1, 256)
    samples = []
    for z in (O, I, neg(O), neg(I)):
        shift = times(z, number(1, 4))
        f = sub(a, scale(eye(n), shift))
        c = scale(inverse(add(mm(star(f), f), scale(eye(n), small))), small)
        samples.append((shift, hermitian(c)))
    g = average_sum(c for _, c in samples)
    x = matrix(n, n, lambda i, j: Z)
    shifts = [Z]*n
    for step in range(60):
        w = scale(inverse(add(mm(x, star(x)), scale(eye(n), delta2))), delta2)
        leverage = chain(star(x), w, x)
        j = min(range(n), key=lambda i: leverage[i][i][0])
        score = chain(w, g, w)
        i = max(range(n), key=lambda p: score[p][p][0])
        v = [[row[i]] for row in w]
        lam, c = max(samples, key=lambda pair: chain(star(v), pair[1], v)[0][0][0])
        new = mm(c, v)
        for h in range(n):
            x[h][j] = new[h][0]
        shifts[j] = lam
        if all(z != Z for z in shifts):
            try:
                inv = inverse(x)
            except ZeroDivisionError:
                continue
            if fro2(inv) < 100*D*D:
                break
    else:
        raise ArithmeticError("batch did not terminate")
    cert(eye(n), inv, x, name="batch inverse")
    check(fro2(inv) < 100*D*D, "batch conditioning")
    diagonal = matrix(n, n, lambda i, j: shifts[i] if i == j else Z)
    diff = sub(mm(a, x, True), mm(x, diagonal, True))
    check(fro2(diff) << 100 <= D**4, "batch column residual")
    q = qr(x)
    t = masked(chain(star(q), a, q))
    certify_pair(a, q, t, q, "Schur")
    # Use the chart B'^{-1} A with a dense invertible B', then a zero pencil.
    b = matrix(n, n, lambda i, j: number((-1)**((i & j).bit_count()), 4)
               if i != j else number(2, 4))
    b = scale(b, number(1, 2))
    check(fro2(b) <= D**2, "pencil coefficient contraction")
    left = qr(mm(b, q))
    upper = masked(chain(star(left), b, q))
    certify_pair(mm(b, a), left, mm(upper, t), q, "QZ first")
    certify_pair(b, left, upper, q, "QZ second")
    zero = scale(b, Z)
    certify_pair(zero, left, zero, q, "singular zero pencil")
    print("batch selections", step+1)


def graph_test():
    # Two replicated Jordan chains. Domain S is the first site in each chain.
    n, r = 6, 2
    a = matrix(n, n, lambda i, j: number(1, 2) if j == i+2 else Z)
    s = [row[:r] for row in eye(n)]
    u = [row[-r:] for row in eye(n)]
    sc = [row[r:] for row in eye(n)]
    tau = number(1, 1024)
    y = [[O, (0, D//2)], [Z, O]]
    v = eye(r) + y
    ap = add(a, scale(chain(u, y, star(s)), tau))
    check(fro2(sub(ap, a)) << 16 < D*D, "small repair")
    # Uniform certificate on |w|=1/32. The cube is a block diagonal
    # multiple of y with inverse Frobenius norm below 12000.
    cube = chain(ap, ap, ap)
    ci = inverse(cube)
    cert(eye(n), cube, ci, name="cube inverse")
    check(fro2(ci) < (12000*D)**2 and fro2(ap) < 2*D*D,
          "uniform Neumann bounds")
    # ||(ap - wI)^(-1)|| < 3*12000/(1-12000/32^3) < 2^16
    check(3*12000*32**3 < (1 << 16)*(32**3-12000), "uniform circle margin")
    for z in roots(32):
        w = times(z, number(1, 32))
        f = sub(a, scale(eye(n), w))
        m = hcat(f, scale(u, tau))
        d = hcat(mm(f, s), scale(u, tau))
        c = mm(f, sc)
        b = inverse(mm(m, star(m)))
        bc = mm(b, c)
        constrained = sub(b, chain(bc, inverse(mm(star(c), bc)), star(bc)))
        p = chain(star(d), constrained, d)
        k0 = sub(eye(4), chain(star(d), b, d))
        cert(p, p, p, name="graph projection")
        cert(p, star(p), name="self-adjoint projection")
        cert(scale(p, Z), k0, p, name="restricted kernel")
        cert([[number(r)]], [[trace(p)]], name="graph rank")
        vv = mm(p, v)
        g = mm(star(vv), vv)
        gi = inverse(g)
        cert(eye(r), g, gi, name="graph inverse")
        check(fro2(gi) < (100*D)**2, "graph transversality")
        first = [[row[0]] for row in vv]
        second = [[row[1]] for row in v]
        gi0 = inverse(mm(star(first), first))
        pj = sub(p, chain(first, gi0, star(first)))
        z0 = mm(first, gi0)
        lower = chain(star(second), pj, second)[0][0]
        gain = plus(O, chain(star(second), z0, star(z0), second)[0][0])
        # Exact numerator comparison for the additive trace update.
        error = minus(raw(minus(trace(gi), trace(gi0)), lower), scaled(gain, D))
        check(norm2(error) << 210 <= D**4, "trace recurrence")
        repaired = sub(ap, scale(eye(n), w))
        cert(eye(n), repaired, inverse(repaired), name="repaired solve")


def implicit_elimination_test():
    # Test the midpoint pivot estimate on dyadic levels for a contraction
    # with a near-unit circle eigenvalue and a strictly nonnormal block.
    t = [[number(255, 256), Z, Z],
         [Z, number(3, 4), number(1, 4)],
         [Z, Z, number(-1, 2)]]
    check(fro2([row[1:] for row in t[1:]]) < D**2, "tail contraction")
    for count in (4, 8, 16, 32, 64):
        h = number(1, count)
        samples = []
        for z in roots(count):
            r = scale(t, times(minus(O, h), z))
            n = sub(eye(3), r)
            inv = inverse(n)
            p = sub(add(inv, star(inv)), eye(3))
            cert(p, star(inv), sub(eye(3), mm(star(r), r)), inv,
                 name="damped Poisson identity")
            samples.append(trace(p)[0])
        check(sum(samples) <= count*12*D, "Poisson dimension budget")


# Exact rational comparisons for the new block, selection and geometry lemmas.
def tr(a):
    return [list(row) for row in zip(*a, strict=True)]


def prod(a, *others):
    for b in others:
        columns = tr(b)
        a = [[sum(x*y for x, y in zip(row, col, strict=True))
              for col in columns] for row in a]
    return a


def diff(a, b):
    return [[x-y for x, y in zip(u, v, strict=True)]
            for u, v in zip(a, b, strict=True)]


def ident(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def invdet(a):
    n = len(a)
    c = hcat(a, ident(n))
    det = F(1)
    for i in range(n):
        j = next(z for z in range(i, n) if c[z][i])
        if j != i:
            c[i], c[j] = c[j], c[i]
            det = -det
        p = c[i][i]
        det *= p
        c[i] = [F(x)/p for x in c[i]]
        for j in range(n):
            if j != i:
                c[j] = [x-c[j][i]*y for x, y in zip(c[j], c[i], strict=True)]
    return [row[n:] for row in c], det


def sq(a):
    return sum(x*x for row in a for x in row)


def diag_sum(a):
    return sum(row[i] for i, row in enumerate(a))


def inv(a):
    return invdet(a)[0]


def gram(a):
    return prod(tr(a), a)


def direct(p, y):
    w = prod(p, y, inv(prod(tr(y), p, y)))
    return diff(p, prod(w, tr(y), p)), w


def jump(r, w, block):
    j = prod(tr(block), r, block)
    ji = inv(j)
    e = prod(r, block, ji)
    z = prod(tr(block), w)
    out = diff(r, prod(e, tr(block), r))
    dual = hcat(diff(w, prod(e, z)), e)
    check(gram(e) == ji, "block inverse Gram")
    check(sq(prod(tr(e), w)) == 0, "block orthogonality")
    check(sq(dual)-sq(w) == diag_sum(ji)+diag_sum(prod(tr(z), ji, z)),
          "block trace growth")
    return out, dual


def jump_test():
    for t in (F(-3, 5), F(0), F(1, 4), F(1), F(7, 3)):
        u = ident(6) + [[t**(j+1) for j in range(6)],
                        [F((j*7+1) % 5, 6) for j in range(6)]]
        p = prod(u, inv(gram(u)), tr(u))
        check(p == tr(p) == prod(p, p), "rational projector")
        y = [[a[0]] for a in ident(8)]
        a = [row[1:3] for row in ident(8)]
        b = [row[3:6] for row in ident(8)]
        a[-1][0], a[-2][1], b[-1][2] = F(1, 5), F(-1, 7), F(4, 17)
        r, w = direct(p, y)
        mid = jump(r, w, a)
        both = hcat(a, b)
        last = jump(*mid, b)
        check(mid == direct(p, hcat(y, a)), "prefix update")
        check(last == jump(r, w, both) == direct(p, hcat(y, both)),
              "balanced jump associativity")
        gi = inv(prod(tr(hcat(y, both)), p, hcat(y, both)))
        check(inv(prod(tr(both), r, both)) == [row[1:] for row in gi[1:]],
              "principal inverse jump")
        check(sq(last[0]) == 0, "exhausted projector")


def compressed_test():
    # A direct sum of two different real diagonal systems. Use an uneven tree.
    vals = [F(i, 8) for i in range(6)]
    u = [[F(int(i % 3 == j), 2) for j in range(3)] for i in range(6)]
    points = [0, 3, 2, 4, 1, 0, 0, 0, 0, 5, 2]
    t = F(1, 2**14)
    mats = [[[t*t/((x-vals[z])**2+t*t) if i == j else F(0)
              for j in range(6)] for i, x in enumerate(vals)] for z in points]
    cs = [prod(tr(u), c, u) for c in mats]
    x = [[F(0)]*3 for _ in range(3)]
    choices = [None]*3
    d2 = F(1, 1024**2)

    def state(x):
        return invdet(diff(ident(3), [[-y/d2 for y in row]
                                      for row in prod(x, tr(x))]))

    for _ in range(12):
        w, det = state(x)
        if diag_sum(w) < F(1, 20):
            break
        v = [max(tr(w), key=lambda col: sum(x*x for x in col))]
        scores = [prod(v, c, tr(v))[0][0] for c in cs]
        ids = list(range(len(scores)))

        def mean(ids):
            return sum(scores[i] for i in ids)/len(ids)

        while len(ids) > 1:
            j = max(1, len(ids)//3)
            nxt = max((ids[:j], ids[j:]), key=mean)
            check(mean(nxt) >= mean(ids), "subtree mean descent")
            ids = nxt
        h = ids[0]
        gains = [1-prod([col], w, tr([col]))[0][0]/d2 for col in tr(x)]
        check(sum(gains) == diag_sum(w), "deletion sum")
        idx = gains.index(max(gains))
        y = prod(cs[h], tr(v))
        wy = prod(w, y)
        choices[idx] = (h, tr(v))
        for row, col in zip(x, y, strict=True):
            row[idx] = 0
        check(state(x)[1] == gains[idx]*det, "exact determinant deletion")
        for row, col in zip(x, y, strict=True):
            row[idx] = col[0]
        check(state(x)[1] >= gains[idx]*det*(1+sq(wy)/d2) > 2*det,
              "exact ridge gain")
    check(all(choices) and sq(inv(x)) < 1000, "compressed conditioning")
    full = tr([tr(prod(mats[i], u, v))[0] for i, v in choices])
    check(prod(tr(u), full) == x, "simultaneous recovery")
    residual = [[(vals[i]-vals[points[h]])*full[i][j]
                 for j, (h, _) in enumerate(choices)] for i in range(6)]
    check(sq(residual) < 3*t*t, "full residual from compression")


def ceil_grid(x):
    return F(-((-x.numerator << 48)//x.denominator), 1 << 48)


def sign_rule(tests, n):
    # A test gives a predictable coefficient function and a variance budget.
    s = []
    for _, budget in tests:
        v = F(1)
        if budget > 0:
            while v*v < budget:
                v *= 2
            while v*v >= 4*budget:
                v /= 2
        s.append(v)
    capital = [[F(1), F(1)] for _ in tests]
    exact = [[F(1), F(1)] for _ in tests]
    used = [F(0)]*len(tests)
    values = [F(0)]*len(tests)
    seq = []
    for i in range(n):
        terms = [fn(i, seq) for fn, _ in tests]
        for j, a in enumerate(terms):
            used[j] += a*a
            check(used[j] <= s[j]**2, "predictable budget")
        choices = []
        for bit in (1, -1):
            choices.append([[x*(1+bit*sign*terms[j]/(2*s[j]))
                             for x, sign in zip(row, (1, -1), strict=True)]
                            for j, row in enumerate(capital)])
        totals = [sum(map(sum, c)) for c in choices]
        check(sum(totals) == 2*sum(map(sum, capital)), "fair sign identity")
        pick = int(totals[1] < totals[0])
        bit = 1-2*pick
        seq.append(bit)
        capital = [[ceil_grid(x) for x in row] for row in choices[pick]]
        check(sum(map(sum, capital)) <= 2*len(tests)*(1+F(i+1, 1 << 48)),
              "rounded capital budget")
        for j, a in enumerate(terms):
            values[j] += bit*a
            for z, sign in enumerate((1, -1)):
                exact[j][z] *= 1+sign*bit*a/(2*s[j])
                check(0 < exact[j][z] <= capital[j][z], "upward rounding")
    for j in range(len(tests)):
        check(abs(values[j]) <= 100*s[j], "sign discrepancy")
    return seq, values


def signed_block_test():
    n = 16
    u = [[F((-1)**((i & j).bit_count()), 4) for j in range(10)]
         for i in range(n)]
    p = prod(u, tr(u))
    r, w = direct(p, [row[:2] for row in u])
    tests, initials = [], []
    for a, b in product((1, -1), repeat=2):
        def mass(seq, a=a, b=b):
            def chance(i, sign):
                return F(seq[i] == sign) if i < len(seq) else F(1, 2)
            return sum(r[i][j]**2*chance(i, a)*chance(j, b)
                       for i in range(n) for j in range(n) if i != j)
        initials.append(mass)
        tests.append((lambda i, seq, f=mass: f(seq+[1])-f(seq), 32*mass([])))
    for a in (1, -1):
        def diag(seq, a=a):
            return sum(r[i][i]*(F(seq[i] == a) if i < len(seq) else F(1, 2))
                       for i in range(n))
        initials.append(diag)
        tests.append((lambda i, seq, f=diag: f(seq+[1])-f(seq), 16*diag([])))
    labels, changes = sign_rule(tests, n)
    for f, change in zip(initials, changes, strict=True):
        check(f(labels)-f([]) == change, "conditional mass telescope")
    bins = (1, -1)
    tests = []
    for i, c in product(range(n), bins):
        def coeff(j, seq, i=i, c=c):
            return r[i][j] if j < i and labels[j] == c else F(0)
        tests.append((coeff, sum(coeff(j, [])**2 for j in range(n))))
    for a, c in product(bins, repeat=2):
        def crossing(i, seq, a=a, c=c):
            return sum(r[i][j]*x for j, x in enumerate(seq)
                       if labels[j] == c) if labels[i] == a else F(0)
        budget = sum(r[i][j]**2 for i in range(n) for j in range(i)
                     if labels[i] == a and labels[j] == c)
        tests.append((crossing, 1000000*budget))
    for a, col in product(bins, tr(w)):
        def dual(i, seq, a=a, col=col):
            return col[i] if labels[i] == a else F(0)
        tests.append((dual, sum(dual(j, [])**2 for j in range(n))))
    signs, sums = sign_rule(tests, n)
    d = [[F(signs[i] if labels[i] == a else 0) for a in bins] for i in range(n)]
    j = prod(tr(d), r, d)
    for i, a in enumerate(bins):
        for l, b in enumerate(bins):
            x = sums[2*n+2*i+l]+sums[2*n+2*l+i]
            if a == b:
                x += sum(r[z][z] for z in range(n) if labels[z] == a)
            check(j[i][l] == x, "edge decomposition")
    check(sq(prod(tr(d), w)) == sum(x*x for x in sums[-4:]), "dual energy")
    check(min(j[0][0], j[1][1])-abs(j[0][1]) >= 2, "signed block margin")
    jump(r, w, d)


def planar_test():
    # Visit a family of monotone affine arcs, including points, shared edges
    # and simultaneous opposite-direction crossings. Half-open sides matter.
    arcs = [(F(i, 8), F(j, 8), F(p, 8), F(q, 8))
            for i, j, p, q in ((0, 0, 8, 8), (0, 8, 8, 0), (4, 0, 4, 8),
                               (4, 4, 4, 4), (0, 4, 8, 4), (-2, 1, 4, 2),
                               (1, 7, 2, 6), (0, 0, 0, 0), (8, 8, 8, 8),
                               (3, 5, 5, 1), (10, 4, -2, 7), (0, 8, 8, 8))]
    def visits(arc, cell):
        x, y, z, w = arc
        left, low, size = cell
        cuts = {F(0), F(1)}
        for a, b, lo in ((x, z, left), (y, w, low)):
            if a != b:
                cuts.update((t-a)/(b-a) for t in (lo, lo+size)
                            if 0 <= (t-a)/(b-a) <= 1)
        def inside(v, lo):
            return lo <= v < lo+size or v == lo+size == 1
        ordered = sorted(cuts)
        cuts.update((a+b)/2 for a, b in zip(ordered, ordered[1:]))
        return any(inside(x+t*(z-x), left) and inside(y+t*(w-y), low) for t in cuts)

    cell = (F(0), F(0), F(1))
    seen = arcs
    for _ in range(16):
        x, y, size = cell
        children = [(x+i*size/2, y+j*size/2, size/2)
                    for i, j in product(range(2), repeat=2)]
        hits = [[a for a in seen if visits(a, c)] for c in children]
        check(all(1 <= sum(a in group for group in hits) <= 3 for a in seen),
              "half-open monotone bound")
        z = min(range(4), key=lambda k: len(hits[k]))
        check(4*len(hits[z]) <= 3*len(seen), "quadtree count drop")
        cell, seen = children[z], hits[z]
    check(not seen, "empty cell")
    x, y, size = cell
    x, y = x+size/2, y+size/2
    for a, b, c, d in arcs:
        u, v = c-a, d-b
        t = min(1, max(0, ((x-a)*u+(y-b)*v)/(u*u+v*v))) if u or v else 0
        check((x-a-t*u)**2+(y-b-t*v)**2 >= size*size/4,
              "entire segment clearance")


def accounting_test():
    for a, g, bound in ((F("2.37134"), F("2.04278"), F("2.701996")),
                        (F("2.25001"), F("2.00001"), F("2.608")),
                        (F(9, 4), F(2), F(73, 28))):
        x = a/(g+F(3, 2))
        result = 1+a-x
        check(x*(a+1) <= a and a <= g+F(1, 2), "search and inverse exponent")
        check(1+x*(g+F(1, 2)) == result <= bound, "balanced exponents")
        check(max(a, 1+2*x, 1+a*x) <= result, "graph preparation exponent")
    for n in (1, 2, 3, 16, 97, 255, 511, 4099, 17239, 65537):
        # Remove polylog factors in this schedule replay.
        sizes, h = [], n
        while h:
            p = 1 << (isqrt(h).bit_length()-1)
            sizes.append(p)
            h -= p
        check(sum(sizes) == n and len(sizes) <= 4*isqrt(n)+4,
              "block count")
        level = [sizes]
        while level:
            lefts = [x[:len(x)//2] for x in level if len(x) > 1]
            check(sum(map(sum, lefts)) <= n, "jump size level")
            level = [part for x in level if len(x) > 1
                     for part in (x[:len(x)//2], x[len(x)//2:])]
    # Highly unbalanced splits with repeated retries.
    for n in (7, 125, 1000, 10000):
        remaining, removed = [n], 0
        for depth in range(24):
            children = []
            successful = 0
            for m in remaining:
                for _ in range((depth+m) % 4):
                    if m <= 1:
                        break
                    k = isqrt(m)
                    removed += k
                    m -= k
                successful += m
                if m >= 2:
                    children.extend([1, m-1] if depth % 3 else [m])
                else:
                    removed += m
            check(successful <= n and sum(children)+removed == n,
                  "indices across retries")
            remaining = children


def terminal_test():
    # A weighted nilpotent with unsorted diagonal Stein metric.
    weights = [F(1, 16), F(12), F(1, 64), F(256), F(1, 8), F(0)]
    n = len(weights)
    x = [[weights[i] if j == i+1 else F(0) for j in range(n)] for i in range(n)]
    power = ident(n)
    g = [[F(0)]*n for _ in range(n)]
    for _ in range(n):
        term = prod(power, tr(power))
        g = [[a+b for a, b in zip(row, col)] for row, col in zip(g, term)]
        power = prod(x, power)
    check(sq(power) == 0 and diff(g, prod(x, g, tr(x))) == ident(n),
          "exact terminal Stein")
    order = sorted(range(n), key=lambda i: -g[i][i])
    check(order != list(range(n)), "Stein reorder")
    for i, a in enumerate(order):
        for b in order[:i+1]:
            check(abs(x[a][b]) <= 1, "Stein lower mask")
    # Singular pencil with a common null vector and a nonzero first matrix.
    # B is positive semidefinite, so lifting the zero diagonal gives the chart.
    b = matrix(4, 4, lambda i, j: number((2, 0, 3, 1)[i], 4) if i == j else Z)
    a = matrix(4, 4, lambda i, j: number((i+1)*(-1)**j, 32)
               if i <= j and j != 1 else Z)
    alpha = number(1, 1 << 100)
    bp = [row[:] for row in b]
    bp[1][1] = scaled(alpha, 2)
    c = scale(mm(inverse(bp), a), shrink(alpha, 2))
    check(fro2(c) < D*D and all(row[1] == Z for row in a+b),
          "nonzero singular chart")
    first = scale(mm(bp, c), number(1 << 101))
    certify_pair(a, eye(4), first, eye(4), "singular chart A")
    certify_pair(b, eye(4), bp, eye(4), "singular chart B")


def bordered_test():
    # Rational saddle border for a two-dimensional compressed kernel.
    s = [row[:2] for row in ident(4)]
    sc = [row[2:] for row in ident(4)]
    u = [row[2:] for row in ident(4)]
    y = [[F(1), F(0)], [F(0), F(1)], [F(1, 3), F(2)], [F(1), F(-1, 5)]]
    for shift in (F(0), F(1, 3), F(-2, 5), F(3, 4), F(-1)):
        f = [[F(i+2 == j)-shift*int(i == j) for j in range(4)] for i in range(4)]
        tau = [[x/32 for x in row] for row in u]
        m = hcat(f, tau)
        d = hcat(prod(f, s), tau)
        c = prod(f, sc)
        mmh = prod(m, tr(m))
        zeros = [[F(0)]*2 for _ in range(2)]
        saddle = hcat(mmh, c)+hcat(tr(c), zeros)
        lifted = d+[[F(0)]*4 for _ in range(2)]
        p = prod(tr(lifted), inv(saddle), lifted)
        check(p == prod(p, p) and diag_sum(p) == 2, "saddle projection")
        k0 = diff(ident(4), prod(tr(d), inv(mmh), d))
        check(sq(prod(k0, p)) == 0, "saddle kernel")
        lam = F(1 << 24)
        corner = [[x*(1+1/lam) for x in row] for row in ident(4)]
        border = hcat(mmh, d)+hcat(tr(d), corner)
        got = [[a/lam for a in row[4:]] for row in inv(border)[4:]]
        want = inv([[x+lam*z for x, z in zip(a, b)]
                    for a, b in zip(ident(4), k0)])
        check(got == want, "scaled inverse border")
        dy = prod(lifted, y)
        border = hcat(saddle, dy)+hcat(tr(dy), zeros)
        got = [[-a for a in row[6:]] for row in inv(border)[6:]]
        check(got == inv(prod(tr(y), p, y)), "bordered Gram inverse")


if __name__ == "__main__":
    terminal_test()
    bordered_test()
    accounting_test()
    compressed_test()
    jump_test()
    signed_block_test()
    planar_test()
    implicit_elimination_test()
    circle_test()
    batch_test()
    graph_test()
    print("grid bits", BITS)
    print("passed", sum(checks.values()), "checks in", len(checks), "groups")
    for name in sorted(checks):
        print(f"{checks[name]:5d}  {name}")
