"""Deterministic fixed-point regression. Python 3, standard library only."""
from collections import Counter
from math import isqrt, log2

stats = Counter()
zero = (0, 0)


def parameters(h, bits):
    global H, S, one, depth, width, audit
    H, S, depth, width = 1 << h, 1 << bits, 12 * h, bits
    one = (S, 0)
    audit = bits >= 68 * h


def check(test):
    if not test:
        raise ArithmeticError("failed certificate")


def div(x, d):
    return (x + d // 2) // d


def scale(z, a, b=1):
    return div(z[0] * a, b), div(z[1] * a, b)


def conj(z):
    return z[0], -z[1]


def neg(z):
    return -z[0], -z[1]


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def sub(z, w):
    return z[0] - w[0], z[1] - w[1]


def sq(z):
    return z[0] ** 2 + z[1] ** 2


def raw(z, w):
    x, y = z
    a, b = w
    return x * a - y * b, x * b + y * a


def mul(z, w):
    return scale(raw(z, w), 1, S)


def transform(A, f):
    return [[f(x) for x in row] for row in A]


def combine(A, B, f=add):
    return [[f(x, y) for x, y in zip(row, col)] for row, col in zip(A, B)]


def adj(A):
    return transform(zip(*A), conj)


def eye(n):
    return [[one if i == j else zero for j in range(n)] for i in range(n)]


def mm(A, B, rounded=True):
    cols = list(zip(*B))
    result = []
    for row in A:
        out = []
        for col in cols:
            x = y = 0
            for (a, b), (c, d) in zip(row, col):
                x += a * c - b * d
                y += a * d + b * c
            out.append((div(x, S), div(y, S)) if rounded else (x, y))
        result.append(out)
    return result


def fsq(A):
    return sum(sq(z) for row in A for z in row)


def unit(x):
    # Extra denominator bits also work for nearly vanishing columns.
    d = isqrt(fsq(x) * S * S)
    check(d > 0)
    return transform(x, lambda z: scale(z, S*S, d))


def qr(A):
    # Givens version of the elimination primitive, accumulating W*.
    F = [row[:] for row in A]
    n = len(F)
    U = eye(n)
    for j in range(len(F[0])):
        for i in range(j+1, n):
            if F[i][j] == zero:
                continue
            (a,), (b,) = unit([[F[j][j]], [F[i][j]]])
            for M in (U, F):
                M[j], M[i] = zip(*[
                    (scale(add(raw(conj(a), x), raw(conj(b), y)), 1, S),
                     scale(sub(raw(a, y), raw(b, x)), 1, S))
                    for x, y in zip(M[j], M[i])])
    return adj(U)


def terminal(D):
    n = len(D)
    I = eye(n)
    E = combine(I, transform(mm(adj(D), D), lambda z: scale(z, 1, 128**2)), sub)
    G = I
    for j in range(depth):
        if j == 2 * depth // 3 and 4 * fsq(E) >= S*S:
            v = max(zip(*E), key=lambda v: sum(map(sq, v)))
            x = unit([[z] for z in v])
            nx = fsq(x)
            check(nx > 0 and fsq(mm(D, x, False)) * 4 * H**4 <= S**2 * nx)
            return x, None
        G = mm(G, combine(I, E))
        E = mm(E, E)
    inv = transform(mm(G, adj(D)), lambda z: scale(z, 1, 128**2))
    check(fsq(combine(mm(D, inv, False), transform(I, lambda z: scale(z, S)), sub))
          * H**12 < S**4)
    check(fsq(inv) <= n * S*S * H**8)
    if audit:
        check(4 * fsq(inv) < S*S * H**8)
        residual = combine(mm(D, inv, False), transform(I, lambda z: scale(z, S)), sub)
        check(fsq(residual) * H**128 < S**4)
    return None, inv


def root(w):
    # Stable half angle, choose the root with nonnegative real part.
    a, b = w
    if a >= 0:
        x = isqrt((S + a) * S // 2)
        return x, div(b * S, 2 * x)
    y = isqrt((S - a) * S // 2)
    return div(abs(b) * S, 2 * y), y if b >= 0 else -y


def circle(A, B, c, r):
    stats["circles"] += 1
    n = len(A)
    L = combine(A, transform(B, lambda x: mul(c, x)), sub)
    R = transform(B, lambda x: scale(x, r, S))
    levels = []
    for _ in range(depth):
        W = qr(adj([a + list(map(neg, b)) for a, b in zip(R, L)]))
        P, Q = [row[n:] for row in W[:n]], [row[n:] for row in W[n:]]
        if audit:
            # Check (1) on the literal grid operands.
            G = combine(mm(adj(P), P, False), mm(adj(Q), Q, False))
            err = combine(G, transform(eye(n), lambda z: scale(z, S)), sub)
            cross = combine(mm(R, P, False), mm(L, Q, False), sub)
            check(max(fsq(err), fsq(cross)) * H**120 < S**4)
            stats["audited levels"] += 1
        levels.append((P, Q))
        L, R = mm(L, P), mm(R, Q)
    x, inv = terminal(combine(L, R, sub))
    if x is None:
        stats["counts"] += 1
        T = mm(L, inv)
        a, b = map(sum, zip(*(T[i][i] for i in range(n))))
        count = n - div(a, S)
        check(0 <= count <= n and 8*abs(a-(n-count)*S) < S and 8*abs(b) < S)
        return count
    stats["lifts"] += 1
    w = one
    for P, Q in reversed(levels):
        w = root(w)
        p = mm(P, x)
        q = transform(mm(Q, x), lambda y: mul(w, y))
        u, v = combine(p, q), combine(p, q, sub)
        if fsq(v) > fsq(u):
            w, u = neg(w), v
            stats["minus"] += 1
        check(1000 * fsq(u) >= 999 * S*S)
        x = unit(u)
    lam = add(c, scale(w, r, S))
    # Exact numerator of (A - lam B)x, common denominator S**3.
    err = combine(transform(mm(A, x, False), lambda z: scale(z, S)),
                  transform(mm(B, x, False), lambda z: raw(z, lam)), sub)
    check(fsq(err) * H**4 <= S**4 * fsq(x))
    return x, lam


def search(A, B, pair):
    c, r = zero, 2*S
    if pair:
        for C, D in ((A, B), (B, A)):
            t = circle(C, D, c, r)
            if isinstance(t, tuple):
                return t[0], D
            if t:
                A, B = C, D
                break
        else:
            raise ArithmeticError("no orientation found")
    for _ in range(depth+1):
        r //= 2
        step = r // 2
        for i, j in ((1, 1), (-1, 1), (1, -1), (-1, -1),
                     (3, 1), (-3, 1), (3, -1), (-3, -1),
                     (1, 3), (-1, 3), (1, -3), (-1, -3)):
            center = add(c, (i*step, j*step))
            t = circle(A, B, center, r)
            if isinstance(t, tuple):
                return t[0], B
            if t:
                c = center
                break
        else:
            raise ArithmeticError("disk covering failed")
    raise ArithmeticError("failed to terminate")


def embed(V, j):
    W = eye(j+len(V))
    for i, row in enumerate(V):
        W[i+j][j:] = row
    return W


def decompose(A, B=None):
    n = len(A)
    pair = B is not None
    originals = [A, B] if pair else [A]
    current = originals[:]
    U = V = eye(n)
    for j in range(n-1):
        blocks = [[row[j:] for row in M[j:]] for M in current]
        x, D = search(blocks[0], blocks[1] if pair else eye(n-j), pair)
        Y = embed(qr(x), j)
        if pair:
            y = mm(D, x)
            X = eye(n) if fsq(y)*H**4 <= S*S else embed(qr(unit(y)), j)
        else:
            X = Y
        U, V = mm(U, X), mm(V, Y)
        current = [mm(mm(adj(X), M), Y) for M in current]
        for M in current:
            for i in range(j+1, n):
                M[i][j] = zero
    # Unrounded products of stored numerators certify both residuals.
    errors = []
    for Q in (U, V):
        G = mm(adj(Q), Q, False)
        errors.append(fsq(combine(G, transform(eye(n), lambda z: scale(z, S)), sub))*S**2)
    for M, T in zip(originals, current):
        check(all(T[i][j] == zero for i in range(n) for j in range(i)))
        result = mm(mm(U, T, False), adj(V), False)
        errors.append(fsq(combine(result, transform(M, lambda z: scale(z, S*S)), sub)))
    worst = max(errors)
    check(worst * 2**24 <= S**6)
    return 0.0 if not worst else 2**(0.5*log2(worst)-3*width)


def matrix(n, f):
    return [[f(i, j) for j in range(n)] for i in range(n)]


def run():
    # Literal proof depth for n=2 and epsilon=2^-8, with measured
    # per-run precision instead of the large worst-case guard constant.
    parameters(25, 1800)
    J = [[zero, one], [zero, zero]]
    check(circle(J, eye(2), zero, S) == 2)
    check(circle(J, eye(2), (2*S, 0), S) == 0)
    check(isinstance(circle(J, eye(2), one, S), tuple))
    shifted = [[(S//2, 0), (0, S//2)], [zero, (S//2, 0)]]
    err = decompose(shifted)
    print(f"depth 300, 1800 fractional bits: three Jordan probes and shifted Schur {err:.4g}")
    parameters(10, 320)
    n = 4
    I = eye(n)
    Z = matrix(n, lambda i, j: zero)
    J = matrix(n, lambda i, j: one if j == i+1 else zero)
    W = matrix(n, lambda i, j: scale(one, (-1)**((i & j).bit_count()), 2))
    F = matrix(n, lambda i, j: scale([one, (0, S), neg(one), (0, -S)][i*j % 4], 1, 2))
    dense = mm(mm(F, J), adj(F))
    cluster = matrix(n, lambda i, j: (S//4+i*(S >> 100), S//8) if i == j
                     else scale(J[i][j], 1, 2))
    split = matrix(n, lambda i, j: scale(one, 2*i-3, 4) if i == j else scale(J[i][j], 1, 8))
    # Integer multiplicities for a nonnormal triangular matrix.
    for r, count in [(S//8, 0), (S//2, 2), (S, 4)]:
        check(circle(split, I, zero, r) == count)
    cyclic = [row[:] for row in J]
    cyclic[-1][0] = (0, S >> 140)
    singular = matrix(n, lambda i, j: J[i][j] if j < n-1 else zero)
    boundary = [[(95*S // 100, 25*S // 100), zero],
                [zero, (95*S // 100, 25*S // 100)]]
    cases = [
        ("nilpotent Jordan", J, None),
        ("dense complex nilpotent", dense, None),
        ("2^-100 eigenvalue spacing", mm(mm(W, cluster), adj(W)), None),
        ("tiny cyclic wrap", cyclic, None),
        ("separated triangular", split, None),
        ("zero matrix", Z, None),
        ("boundary cover (0.95+0.25i)", boundary, None),
        ("singular pencil", singular, J),
        ("infinite eigenvalues", I, J),
        ("zero pencil", Z, Z),
        ("complex pair", dense, W),
    ]
    for name, A, B in cases:
        error = decompose(A, B)
        print(f"{name:28} max Frobenius defect {error:.4g}")
    print("depth 120, 320 fractional bits: all output certificates <= 2^-12")
    print(dict(stats))


if __name__ == "__main__":
    run()
