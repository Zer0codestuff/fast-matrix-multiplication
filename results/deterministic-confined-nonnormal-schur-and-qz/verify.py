"""Finite deterministic checks. No external dependencies or random choices."""
from fractions import Fraction as F
from decimal import Decimal as D, localcontext

if not __debug__:
    raise SystemExit("verify.py requires enabled assertions")


def zero(n, m=None):
    return [[F(0)] * (n if m is None else m) for _ in range(n)]


def eye(n):
    a = zero(n)
    for i in range(n):
        a[i][i] = F(1)
    return a


def tr(a):
    return list(map(list, zip(*a)))


def add(*a):
    return [[sum(c) for c in zip(*row)] for row in zip(*a)]


def scale(a, x):
    return [[v*x for v in row] for row in a]


def sub(a, b):
    return add(a, scale(b, -1))


def mul(a, b, *rest):
    assert len(a[0]) == len(b)
    columns = tr(b)
    r = [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]
    return mul(r, *rest) if rest else r


def diag(v):
    a = zero(len(v))
    for i, x in enumerate(v):
        a[i][i] = x
    return a


def put(a, i, j, b):
    for p, row in enumerate(b):
        for q, x in enumerate(row):
            a[i+p][j+q] += x


def solve(a, b):
    # Independent dense reference, exact rational or high precision Decimal.
    n = len(a)
    w = [r[:] + s[:] for r, s in zip(a, b)]
    det = 1
    for i in range(n):
        p = max(range(i, n), key=lambda j: abs(w[j][i]))
        assert w[p][i]
        if i != p:
            w[i], w[p] = w[p], w[i]
            det = -det
        d = w[i][i]
        det *= d
        w[i] = [v/d for v in w[i]]
        for j in range(n):
            if j != i and (v := w[j][i]):
                w[j] = [x-v*y for x, y in zip(w[j], w[i])]
    return det, [r[n:] for r in w]


def cyclic(a, x, t, m, decimal=False):
    """L = I tensor A - forward shift tensor X. Return determinant and two blocks."""
    n = len(a)
    assert m >= 2 and not m & (m-1)
    I = eye(n)
    if decimal:
        I = [[D(int(v)) for v in r] for r in I]
    J = add(mul(tr(a), a), mul(tr(x), x), scale(I, t*t))
    C = scale(mul(tr(a), x), -1)
    y0 = [r+s for r, s in zip(tr(a), I)]
    y1 = [r+[0]*n for r in scale(tr(x), -1)]
    det = 1 if not decimal else D(0)
    while m > 2:
        d, q = solve(J, I)
        assert d > 0
        if decimal:
            det += d.ln()*(m//2)
        else:
            det *= d**(m//2)
        u, v = mul(C, q), mul(tr(C), q)
        y0, y1 = sub(y0, mul(u, y1)), scale(mul(v, y1), -1)
        J, C = sub(J, add(mul(u, tr(C)), mul(v, C))), scale(mul(u, C), -1)
        m //= 2
    off = add(C, tr(C))
    mat = [r+s for r, s in zip(J, off)] + [r+s for r, s in zip(off, J)]
    d, w = solve(mat, y0+y1)
    assert d > 0
    return (det+d.ln() if decimal else det*d), w[:n]


def check_cycles():
    total = 0
    a = [[F(1), F(2, 3)], [F(1, 5), F(1)]]
    x = [[F(1, 3), F(2, 5)], [F(-1, 2), F(1, 7)]]
    j = [[F(1), F(1)], [F(0), F(1)]]
    for A, X, t in [(a, x, F(0)), (a, x, F(1, 9)), (eye(2), j, F(1, 13)),
                    (diag([F(1), F(0)]), diag([F(0), F(1)]), F(0))]:
        for m in (2, 4, 8, 16):
            n = len(A)
            L = zero(n*m)
            for i in range(m):
                put(L, i*n, i*n, A)
                put(L, i*n, ((i+1) % m)*n, scale(X, -1))
            normal = add(mul(tr(L), L), scale(eye(n*m), t*t))
            rhs = [r[:n]+s[:n] for r, s in zip(tr(L), eye(n*m))]
            d, w = solve(normal, rhs)
            assert cyclic(A, X, t, m) == (d, w[:n])
            total += 1
    print(f"{total} exact cyclic determinant and two-source solves matched dense elimination")


def check_secants():
    # Much shorter schedules than in the theorem. A defective pair of roots
    # sits exactly on one endpoint in several tests.
    with localcontext() as ctx:
        ctx.prec = 130
        m, t, g = 2**46, D(2)**-64, D(2)**-10
        a = [[D(1), D('0.5'), D('0.125')], [D(0), D(1), D('0.25')],
             [D(0), D(0), D('1.5')]]
        I = [[D(int(v)) for v in row] for row in eye(3)]
        b = [[D(1), D(0), D('0.1')], [D(0), D(1), D(0)],
             [D(0), D(0), D(0)]]
        total = 0
        for B, roots in [(I, [D(1), D(1), D('1.5')]), (b, [D(1), D(1)])]:
            def value(r):
                d, _ = cyclic(a, scale(B, r), t, m, True)
                return d/(2*m)

            for r in (D('0.75'), 1-g, D(1), 1+g, D('1.25'), D('1.5'), D('1.75')):
                lo, hi = r-g, r+g
                count = (value(hi)-value(lo))/(hi.ln()-lo.ln())
                expected = sum(max(hi, v).ln()-max(lo, v).ln() for v in roots)/(hi.ln()-lo.ln())
                assert abs(count-expected) < D('1e-7')
                assert sum(v <= lo for v in roots) <= round(count) <= sum(v < hi for v in roots)
                total += 1
        print(f"{total} Decimal buffered secants passed, including a defective boundary and infinity")


def check_projector_and_metric():
    # Oblique projector from a nonorthogonal similarity and finite geometric sum.
    S = [[F(1), F(2)], [F(0), F(1)]]
    inv = solve(S, eye(2))[1]
    X = mul(S, diag([F(1, 2), F(2)]), inv)
    m = 128
    _, answer = cyclic(eye(2), X, F(0), m)
    P = [r[:2] for r in answer]
    assert P == mul(S, diag([1/(1-F(1, 2)**m), 1/(1-F(2)**m)]), inv)
    ideal = mul(S, diag([F(1), F(0)]), inv)
    assert mul(ideal, ideal) == ideal and tr(ideal) != ideal
    assert max(abs(v) for row in sub(P, ideal) for v in row) < F(1, 2**124)

    # Hidden nonnormal shift. Reverse orthogonal ordering is deliberately wrong.
    n = 4
    W = [[F((-1)**((i & j).bit_count()), 2) for j in range(n)] for i in range(n)]
    assert mul(tr(W), W) == eye(n)
    J = zero(n)
    for i, val in enumerate([8, 6, 4]):
        J[i][i+1] = F(val)
    X = mul(W, J, tr(W))
    _, result = cyclic(eye(n), X, F(0), 16)
    G = [r[n:] for r in result]
    assert sub(G, mul(X, G, tr(X))) == eye(n)
    D0 = mul(tr(W), G, W)
    vals = [D0[i][i] for i in range(n)]
    assert diag(vals) == D0 and vals == sorted(vals, reverse=True)
    assert vals[-1] == 1
    Y = mul(tr(W), X, W)
    assert all(abs(Y[i][j]) <= 2 for i in range(n) for j in range(i+1))
    assert max(Y[i][j] for i in range(n) for j in range(n)) > 2
    print("Exact oblique mean and hidden defective Stein metric passed")


def check_pencil():
    # Neither coefficient invertible, nontrivial off-diagonal, one infinite root.
    A = [[F(0), F(1, 3)], [F(0), F(1, 2)]]
    B = [[F(1, 2), F(-1, 5)], [F(0), F(0)]]
    c, delta = F(3, 2), F(1, 32)
    R = sub(A, scale(B, c))
    X = scale(solve(R, B)[1], delta)
    assert scale(mul(R, X), 1/delta) == B
    assert add(R, scale(mul(R, X), c/delta)) == A
    for w in [F(-2), F(1, 8), F(1), F(100)]:
        lhs = solve(sub(scale(eye(2), w), X), eye(2))[1]
        rhs = scale(solve(sub(A, scale(B, c+delta/w)), R)[1], 1/w)
        assert lhs == rhs
    print("Exact two-singular-coefficient chart and inverse identities passed")


def check_menu():
    m, L = 3, 7
    n = m*L
    B = scale(eye(n), F(1, 2))
    E, D0 = [], []
    for k in range(m):
        E.append([[F(((i+1)*(j+2)+k) % 7-3, 512*n) for j in range(n)] for i in range(n)])
        D0.append([[F((i+2*j+3*k) % 5-2, 512*n) for j in range(n)] for i in range(n)])
    A = zero(n)
    for k in range(m):
        for j in range(k*L, (k+1)*L):
            for i in range(n):
                A[i][j] = -E[k][i][j]
                if j % L:
                    A[i][j] += (B[i][j-1]+D0[k][i][j-1])/2
    assert max(sum(map(abs, row)) for row in A+tr(A)) < F(1, 2)
    for k in range(m):
        a, b = add(A, E[k]), add(B, D0[k])
        for z in [F(0), F(1, 4), F(-1, 8), F(1, 128)]:
            v = zero(n, 1)
            for j in range(L):
                v[k*L+j][0] = (2*z)**j
            y = mul(sub(a, scale(b, z)), v)
            assert y == scale([[r[(k+1)*L-1]] for r in b], -z*(2*z)**(L-1))
            assert sum(r[0]**2 for r in y) <= (2**(L-1)*abs(z)**L)**2
    print("Three simultaneous dense menu obstructions and 12 exact chain probes passed")


def check_buffer_search():
    # Exercise extreme admissible responses, including repeated endpoints.
    from itertools import combinations_with_replacement
    g = F(1, 2**18)
    probes = 0
    anchors = [F(i, 8) for i in range(9)] + [F(1, 8)-2*g, F(7, 8)+2*g]
    for roots in combinations_with_replacement(anchors, 4):
        left, right, cap = F(0), F(1), len(roots)
        while cap:
            width = right-left
            candidates = []
            for j in (1, 6):
                lo, hi = left+j*width/8, left+(j+1)*width/8
                # Worst possible upper count under the buffered inequalities.
                up = sum(x < hi+2*g for x in roots) - sum(x <= lo-2*g for x in roots)
                assert up >= sum(lo <= x <= hi for x in roots)
                candidates.append((up, lo, hi))
            assert sum(t[0] for t in candidates) <= cap
            cap, left, right = min(candidates)
        assert min(abs(x-(left+right)/2) for x in roots) > 50*g
        probes += 1
    print(f"{probes} exhaustive four-root buffered searches passed")


def check_low_rank():
    # Two chains, one arbitrary rank-one update. Cancel its linear functional.
    L = 6
    n = 2*L
    J = zero(n)
    for i in range(n-1):
        if i != L-1:
            J[i][i+1] = F(1, 2)
    u = [[F(i+1, 7)] for i in range(n)]
    v = [[F(2*i+1, 9) for i in range(n)]]
    update = mul(u, v)
    for z in (F(0), F(1, 7), F(-1, 5), F(1, 16)):
        X = zero(n, 2)
        for i in range(n):
            X[i][i//L] = (2*z)**(i % L)
        p, q = mul(v, X)[0]
        w = mul(X, [[q], [-p]])
        assert mul(update, w) == zero(n, 1)
        M = add(J, update, scale(eye(n), -z))
        r = mul(M, w)
        sq = sum(x[0]**2 for x in w)
        assert sq and sum(x[0]**2 for x in r) <= sq*(2**(L-1)*abs(z)**L)**2
    print("Four rank-one correction obstructions passed")


def check_wrap():
    # Choose the wrap weight so the analytic similarity is rational.
    for L in range(2, 14):
        beta = F(1, 2)
        e = beta**L/2
        D0 = diag([beta**j for j in range(L)])
        U = zero(L)
        for i in range(L):
            U[i][(i+1) % L] = F(1)
        X = scale(U, F(1, 2))
        X[-1][0] = e
        assert mul(X, D0) == scale(mul(D0, U), beta/2)
        assert mul(U, tr(U)) == eye(L)
        assert 1/D0[-1][-1] <= 1/(2*e)
    print("12 exact cyclic wrap similarities passed")


if __name__ == "__main__":
    check_cycles()
    check_secants()
    check_projector_and_metric()
    check_pencil()
    check_menu()

    check_buffer_search()
    check_low_rank()
    check_wrap()
