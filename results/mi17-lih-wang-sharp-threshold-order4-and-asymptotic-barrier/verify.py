#!/usr/bin/env python3
"""Exact verifier for PROOF.md (MI-17, Lih-Wang permanent inequality).

Pure standard library, exact rational arithmetic only, deterministic output.
s denotes the weight on A, that is s = 1 - t in the notation of MI-17:
    F_A(s) = per((1-s) J_n + s A).
"""
import sys
if sys.flags.optimize:
    sys.stderr.write("verify.py refuses to run under -O or -OO\n")
    sys.exit(2)
import base64
import json
import zlib
from fractions import Fraction as Fr
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial


def check(cond, msg):
    if not cond:
        print("FAILED: " + msg)
        sys.exit(1)


# ---------------------------------------------------------------- polynomials
# A polynomial is a dict {sorted tuple of variable indices: coefficient}.
def padd(a, b, c=1):
    r = dict(a)
    for k, v in b.items():
        w = r.get(k, 0) + c * v
        if w:
            r[k] = w
        else:
            r.pop(k, None)
    return r


def pmul(a, b):
    r = {}
    for k, v in a.items():
        for l, w in b.items():
            m = tuple(sorted(k + l))
            r[m] = r.get(m, 0) + v * w
    return {k: v for k, v in r.items() if v}


def psum(ps):
    r = {}
    for p in ps:
        r = padd(r, p)
    return r


def per_poly(R):
    n = len(R)
    st = {0: {(): Fr(1)}}
    for i in range(n):
        nd = {}
        for s, p in st.items():
            for j in range(n):
                if not s >> j & 1 and R[i][j]:
                    t = s | 1 << j
                    nd[t] = padd(nd.get(t, {}), pmul(p, R[i][j]))
        st = nd
    return st.get((1 << n) - 1, {})


def is_pd(Q):
    """Exact positive definiteness by fraction free (Bareiss) elimination."""
    n = len(Q)
    den = 1
    from math import gcd
    for r in Q:
        for x in r:
            d = Fr(x).denominator
            den = den * d // gcd(den, d)
    M = [[int(x * den) for x in r] for r in Q]
    for i in range(n):
        for j in range(n):
            if M[i][j] != M[j][i]:
                return False
    prev = 1
    for k in range(n):
        if M[k][k] <= 0:       # M[k][k] is the leading principal minor k+1
            return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return True


# ------------------------------------------------------- Part 1: order four
PERMS = list(permutations(range(4)))
CELLS = list(product(range(4), range(4)))
PHI_LO, PHI_HI = Fr(1618, 1000), Fr(16181, 10000)


def canon(E):
    best = None
    for a in (E, frozenset((j, i) for i, j in E)):
        for p in PERMS:
            c = tuple(sorted(tuple(1 if (p[i], j) in a else 0 for i in range(4))
                             for j in range(4)))
            if best is None or c > best:
                best = c
    return best


def reduce_support(E):
    ps = [p for p in PERMS if all((i, p[i]) in E for i in range(4))]
    return frozenset((i, p[i]) for p in ps for i in range(4)), ps


def all_faces():
    seen = {}
    todo = [frozenset(CELLS)]
    while todo:
        E = todo.pop()
        c = canon(E)
        if c in seen:
            continue
        seen[c] = E
        for e in sorted(E):
            F, ps = reduce_support(E - {e})
            if ps:
                todo.append(F)
    return seen


def forms_from_basis(E, piv, ps):
    """Express all entries on span{P_sigma : sigma in ps} in the entries E[piv]."""
    V = [[Fr(int(p[i] == j)) for (i, j) in E] for p in ps]
    M = [r[:] for r in V]
    r = 0
    for c in piv:
        k = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        check(k is not None, "basis entries independent")
        M[r], M[k] = M[k], M[r]
        x = M[r][c]
        M[r] = [a / x for a in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                y = M[i][c]
                M[i] = [a - y * b for a, b in zip(M[i], M[r])]
        r += 1
    check(all(all(x == 0 for x in row) for row in M[r:]), "basis entries span")
    forms = {E[c]: {(a,): M[a][c] for a in range(r) if M[a][c] != 0}
             for c in range(len(E))}
    for p in ps:                        # direct re-check on every vertex
        z = [int(p[E[a][0]] == E[a][1]) for a in piv]
        for e in E:
            check(sum(v * z[m[0]] for m, v in forms[e].items())
                  == int(p[e[0]] == e[1]), "chart reproduces vertices")
    return forms


def H_parts(A, S):
    """a2, a3, a4 as homogeneous quartics; A is a 4x4 array of linear forms."""
    X = [[padd(A[i][j], S, Fr(-1, 4)) for j in range(4)] for i in range(4)]
    sq, cu = {}, {}
    for i in range(4):
        for j in range(4):
            x2 = pmul(X[i][j], X[i][j])
            sq = padd(sq, x2)
            cu = padd(cu, pmul(x2, X[i][j]))
    S2 = pmul(S, S)
    a2 = {k: v / 16 for k, v in pmul(sq, S2).items()}
    a3 = {k: v / 6 for k, v in pmul(cu, S).items()}
    return a2, a3, per_poly(X)


def radial_coeffs(parts):
    """Split by powers of T (variable -1); parts of c_k with binomials removed."""
    out = []
    for p in parts:
        c = [{} for _ in range(5)]
        for m, v in p.items():
            r = tuple(a for a in m if a >= 0)
            c[len(r)][r] = v / comb(4, len(r))
        out.append(c)
    return out


def unpack_sym(L):
    d = len(L)
    return [[Fr(L[max(a, b)][min(a, b)]) for b in range(d)] for a in range(d)]


def verify_gram(k, target, Y, E, piv, cert, den):
    """Certify target > 0 on the face cone. k=2: z'Qz + sum lam Y_e Y_f.
    k=3: sum Y_e z'Q_e z + sum lam Y_e Y_f Y_g.  Residuals are absorbed."""
    d = len(piv)
    Qs = [unpack_sym(L) for L in cert["Q"]]
    check(len(Qs) == (1 if k == 2 else len(E)), "number of Gram blocks")
    pairs = list(combinations_with_replacement(E, k))
    res = dict(target)
    for key, lam in cert["lam"].items():
        check(lam > 0, "multiplier nonnegative")
        p = {(): Fr(lam, den)}
        for e in pairs[int(key)]:
            p = pmul(p, Y[e])
        res = padd(res, p, -1)
    zz = [{(a, b) if a <= b else (b, a): Fr(1)} for a in range(d) for b in range(d)]
    for t, Q in enumerate(Qs):
        check(len(Q) == d, "Gram size")
        q = {}
        for a in range(d):
            for b in range(a, d):
                v = Q[a][b] / den * (1 if a == b else 2)
                if v:
                    q[(a, b)] = v
        res = padd(res, q if k == 2 else pmul(Y[E[t]], q), -1)
    # absorb residual: z_a z_b z_c = Y_{E[piv[a]]} z_b z_c
    for m, v in res.items():
        if k == 2:
            Q, (b, c) = Qs[0], m
        else:
            Q, (b, c) = Qs[piv[m[0]]], m[1:]
        if b == c:
            Q[b][b] += v * den
        else:
            Q[b][c] += v * den / 2
            Q[c][b] += v * den / 2
    for Q in Qs:
        check(is_pd(Q), "corrected Gram matrix positive definite")
    return len(Qs)


def part1():
    # (1a) the expansion per(SJ+X) = 3/32 S^4 + a2 + a3 + a4 on zero margin X
    full = sorted(CELLS)
    basis = [full.index((i, j)) for i in range(3) for j in range(3)] + [full.index((0, 3))]
    Y = forms_from_basis(full, basis, PERMS)
    S = psum([Y[(0, j)] for j in range(4)])
    for i in range(4):
        check(psum([Y[(i, j)] for j in range(4)]) == S, "row margins")
        check(psum([Y[(j, i)] for j in range(4)]) == S, "column margins")
    A = [[Y[(i, j)] for j in range(4)] for i in range(4)]
    a2, a3, a4 = H_parts(A, S)
    S4 = pmul(pmul(S, S), pmul(S, S))
    check(padd(padd(padd(a2, a3), a4), S4, Fr(3, 32)) == per_poly(A), "order four expansion")
    # (1b) Schur: sum x^3 + (S/6) sum x^2 = (1/6) sum_{i<j<k} schur(p_i,p_j,p_k)
    p = [{(i,): Fr(1)} for i in range(4)]
    s = psum(p)
    x = [padd(q, s, Fr(-1, 4)) for q in p]
    lhs = psum([pmul(pmul(y, y), y) for y in x])
    lhs = padd(lhs, pmul(s, psum([pmul(y, y) for y in x])), Fr(1, 6))
    rhs = {}
    for i in range(4):
        for j in range(i + 1, 4):
            for k in range(j + 1, 4):
                for a, b, c in ((i, j, k), (j, i, k), (k, i, j)):
                    rhs = padd(rhs, pmul(p[a], pmul(padd(p[a], p[b], -1), padd(p[a], p[c], -1))), Fr(1, 6))
    check(lhs == rhs, "Schur identity")
    check(PHI_LO ** 2 < PHI_LO + 1 and PHI_HI ** 2 > PHI_HI + 1, "phi enclosure")
    check(Fr(1, 16) - PHI_HI / 36 > 0, "phi < 9/4")
    # (1c) the cycle face
    for t in range(-4, 5):
        v = Fr(t, 7)
        B = [[Fr(0)] * 4 for _ in range(4)]
        for i in range(4):
            B[i][i] = Fr(1, 2) + v
            B[i][(i + 1) % 4] = Fr(1, 2) - v
        q = H_parts([[{(): y} if y else {} for y in r] for r in B], {(): Fr(1)})
        q = [z.get((), Fr(0)) for z in q]
        check(q == [Fr(1, 16) + v * v / 2, v * v, Fr(-1, 32) + 3 * v * v / 2 + 2 * v ** 4], "cycle face")
    # (1d) all other proper faces
    data = json.loads(zlib.decompress(base64.b64decode("".join(DATA.split()))).decode("ascii"))
    den = data["den"]
    certs = {}
    for c in data["faces"]:
        E = [tuple(e) for e in c["E"]]
        key = canon(frozenset(E))
        check(key not in certs, "one certificate per class")
        certs[key] = (E, c)
    faces = all_faces()
    cyc = canon(frozenset([(i, i) for i in range(4)] + [(i, (i + 1) % 4) for i in range(4)]))
    fullkey = canon(frozenset(CELLS))
    check(cyc in faces and fullkey in faces, "special faces enumerated")
    check(set(faces) - {cyc, fullkey} == set(certs), "certificates cover all classes")
    blocks = 0
    for key in sorted(certs, key=lambda k: (-len(faces[k]), k)):
        E, c = certs[key]
        E2, ps = reduce_support(frozenset(E))
        check(E2 == frozenset(E), "support is a union of permutations")
        piv = c["piv"]
        Y = forms_from_basis(E, piv, ps)
        # centre M = weighted mean of the vertices of the face, all weights > 0
        w = [Fr(x) for x in c["w"]]
        check(len(w) == len(ps) and min(w) > 0, "centre weights")
        w = [x / sum(w) for x in w]
        M = {e: sum(x for x, p in zip(w, ps) if p[e[0]] == e[1]) for e in E}
        T = {(-1,): Fr(1)}
        S = psum([Y[(0, j)] for j in range(4) if (0, j) in Y])
        A = [[padd(Y[(i, j)], T, M[(i, j)]) if (i, j) in Y else {} for j in range(4)] for i in range(4)]
        C = radial_coeffs(H_parts(A, padd(S, T)))
        for phi in (PHI_LO, PHI_HI):
            ck = [padd(padd(C[0][k], C[1][k], phi), C[2][k], 2) for k in range(4)]
            check(ck[0].get((), 0) > 0, "c0 > 0")
            for p in ps:
                z = [int(p[E[a][0]] == E[a][1]) for a in piv]
                check(sum(v * z[m[0]] for m, v in ck[1].items()) > 0, "c1 > 0 at vertices")
            if len(ps) == 1:
                continue            # a single point: c0 = H(M) > 0 is enough
            for k in (2, 3):
                blocks += verify_gram(k, ck[k], Y, E, piv, c[str(k)], den)
    print("Part 1: order 4: %d face classes, %d certified by radial coefficients, "
          "%d positive definite Gram matrices" % (len(faces), len(certs), blocks))
    print("        sharp range at order 4: s <= 1/phi (t >= 1/phi^2); equality at the 4-cycle")


# ------------------------------------------- matching sums of sparse matrices
def sigmas(A):
    """All subpermanent sums sigma_0..sigma_n of an explicit matrix, exactly.
    Row by row; a used column is remembered only while a later row needs it."""
    n = len(A)
    L = 1
    from math import gcd
    for r in A:
        for x in r:
            d = x.denominator
            L = L * d // gcd(L, d)
    B = [[(j, int(x * L)) for j, x in enumerate(r) if x] for r in A]
    last = {}
    for i, r in enumerate(B):
        for j, _ in r:
            last[j] = i
    st = {frozenset(): [1]}
    for i, r in enumerate(B):
        nd = {}
        dead = frozenset(j for j in last if last[j] <= i)
        for used, p in st.items():
            opts = [(used, p, 1, 0)] + [(used | {j}, p, x, 1) for j, x in r if j not in used]
            for u, q, x, sh in opts:
                u = u - dead
                t = nd.setdefault(u, [0] * (n + 1))
                for k, v in enumerate(q):
                    if v:
                        t[k + sh] += v * x
        st = nd
    tot = [0] * (n + 1)
    for p in st.values():
        for k, v in enumerate(p):
            tot[k] += v
    return [Fr(v, L ** k) for k, v in enumerate(tot)]


def per_dense(A):
    n = len(A)
    f = [Fr(0)] * (1 << n)
    f[0] = Fr(1)
    for s in range(1, 1 << n):
        i = bin(s).count("1") - 1
        f[s] = sum(f[s ^ (1 << j)] * A[i][j] for j in range(n) if s >> j & 1 and A[i][j])
    return f[-1]


def check_ds(A):
    n = len(A)
    check(all(len(r) == n and min(r) >= 0 and sum(r) == 1 for r in A), "rows")
    check(all(sum(A[i][j] for i in range(n)) == 1 for j in range(n)), "columns")


def theta(alphas, lens):
    """Chains between one source row and one sink column (PROOF.md, section 4)."""
    n = 1 + sum(lens)
    A = [[Fr(0)] * n for _ in range(n)]
    pos = 1                      # row 0 = source, column 0 = sink
    for a, q in zip(alphas, lens):
        A[0][pos] = a
        for k in range(q):
            A[pos + k][pos + k] = 1 - a
            A[pos + k][pos + k + 1 if k + 1 < q else 0] = a
        pos += q
    return A


def pval(p, x):
    r = Fr(0)
    for c in reversed(p):
        r = r * x + c
    return r


def F_poly(sig):
    """Coefficients in s of F_A(s) = sum sigma_k s^k (1-s)^(n-k) (n-k)!/n^(n-k)."""
    n = len(sig) - 1
    out = [Fr(0)] * (n + 1)
    for k, v in enumerate(sig):
        w = v * Fr(factorial(n - k), n ** (n - k))
        for i in range(n - k + 1):
            out[k + i] += w * comb(n - k, i) * (-1) ** i
    return out


def W_poly(sig):
    """(F(s) - (1-s) per J - s per A) / (s(1-s)), exact division."""
    n = len(sig) - 1
    g = F_poly(sig)
    pj = Fr(factorial(n), n ** n)
    g[0] -= pj
    g[1] += pj - sig[n]
    check(g[0] == 0 and sum(g) == 0, "chord endpoints")
    g = g[1:]
    q, run = [], Fr(0)           # g = (1-s) q : partial sums
    for c in g[:-1]:
        run += c
        q.append(run)
    return q


def bernstein_positive(p, lo, hi, depth=12):
    """Prove p > 0 on [lo, hi] by Bernstein coefficients and bisection."""
    n = len(p) - 1
    # p(lo + (hi-lo) x)
    c = list(p)
    for i in range(n + 1):
        for j in range(n - 1, i - 1, -1):
            c[j] += lo * c[j + 1]
    h = Fr(1)
    for i in range(n + 1):
        c[i] *= h
        h *= hi - lo
    b = [sum(Fr(comb(j, i), comb(n, i)) * c[i] for i in range(j + 1)) for j in range(n + 1)]
    if min(b) > 0:
        return True
    if depth == 0 or b[0] <= 0 or b[-1] <= 0:
        return False
    mid = (lo + hi) / 2
    return bernstein_positive(p, lo, mid, depth - 1) and bernstein_positive(p, mid, hi, depth - 1)


def sturm_count(p, lo, hi):
    """Number of distinct real roots of p in (lo, hi]."""
    def trim(a):
        while a and a[-1] == 0:
            a.pop()
        return a

    def rem(a, b):
        a = a[:]
        while len(a) >= len(b):
            f = a[-1] / b[-1]
            for i in range(len(b)):
                a[len(a) - len(b) + i] -= f * b[i]
            a.pop()
            trim(a)
            if not a:
                break
        return a
    p = trim(p[:])
    ch = [p, trim([i * c for i, c in enumerate(p)][1:])]
    while ch[-1]:
        r = rem(ch[-2], ch[-1])
        if not r:
            break
        m = abs(r[-1])
        ch.append([-x / m for x in r])

    def var(x):
        s = [v for v in (pval(q, x) for q in ch if q) if v != 0]
        return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))
    return var(lo) - var(hi)


# ------------------------------------- Part 2: every order n >= 3, s >= 8/9
def family(n):
    if n <= 9:
        a = (n - 1) // 2
        return [Fr(1, 2)] * 2, [n - 1 - a, a]
    if n == 11:
        return [Fr(9, 25), Fr(8, 25), Fr(8, 25)], [4, 3, 3]
    m = 3 if n <= 20 else 4
    k, r = divmod(n - 1, m)
    return [Fr(1, m)] * m, [k + 1] * r + [k] * (m - r)


def part2():
    c0 = Fr(8, 9)
    for n in range(3, 45):
        al, q = family(n)
        A = theta(al, q)
        check(len(A) == n, "order")
        check_ds(A)
        sig = sigmas(A)
        check(sig[0] == 1 and sig[1] == n, "sigma_0, sigma_1")
        if n <= 9:
            s = Fr(9, 10)
            D = per_dense([[(1 - s) / n + s * x for x in r] for r in A])
            check(D == pval(F_poly(sig), s), "dense permanent agrees")
        check(bernstein_positive(W_poly(sig), c0, Fr(1)), "chord fails on [8/9,1) at n=%d" % n)
    print("Part 2: orders 3..44: explicit rational A with the chord inequality violated for all s in [8/9,1)")
    # orders n >= 45: n = 4q+1+r, q >= 11, 0 <= r <= 3, one hole criterion
    for q in range(1, 5):
        A = theta([Fr(1, 4)] * 4, [q] * 4)
        sig = sigmas(A)
        check(sig[-1] == Fr(27, 256) ** q, "per of the four chain matrix")
        check(sig[-2] >= Fr(3, 4) ** (4 * q), "one hole lower bound")
    q = 11
    check(3 ** q > 9 * (4 * q + 4) * Fr(9, 8) ** (4 * q + 3), "base case q = 11")
    # LHS triples; RHS grows by (9/8)^4 (q+2)/(q+1) <= (9/8)^4 * 13/12
    check(Fr(9, 8) ** 4 * Fr(13, 12) < 3, "induction step")
    print("        orders n >= 45: one hole criterion holds, base q = 11 and induction step checked")


# --------------------------------------------- Part 3: the limiting constant
def layered(m, f, q):
    n = m * q + f
    al = Fr(f, m)
    A = [[Fr(0)] * n for _ in range(n)]
    for i in range(f):                     # rows 0..f-1 sources
        for j in range(m):
            A[i][j] = Fr(1, m)
    for l in range(q):
        for i in range(m):
            r = f + l * m + i
            A[r][l * m + i] = 1 - al
            if l + 1 < q:
                for j in range(m):
                    A[r][(l + 1) * m + j] = al / m
            else:
                for j in range(f):
                    A[r][q * m + j] = Fr(1, m)
    return A


def falling(m, f):
    r = 1
    for i in range(f):
        r *= m - i
    return r


def part3():
    for m, f, q in ((3, 1, 1), (3, 1, 3), (4, 1, 3), (5, 2, 1), (5, 2, 2), (5, 2, 3), (6, 2, 2), (7, 3, 2)):
        A = layered(m, f, q)
        check_ds(A)
        sig = sigmas(A)
        n, al = len(A) - 0, Fr(f, m)
        w = lambda g, x: Fr(falling(m, g)) * x ** g      # C(m,g) g! x^g
        p = w(f, Fr(1, m)) * (1 - al) ** ((m - f) * q) * w(f, al / m) ** (q - 1) * factorial(f) * Fr(1, m) ** f
        check(sig[n] == p, "per of the layered matrix")
        check(sig[n - f] >= (1 - al) ** (m * q), "f hole bound")
        g = f - 1
        p1 = (f * w(g, Fr(1, m)) * (1 - al) ** ((m - g) * q) * w(g, al / m) ** (q - 1)
              * f * factorial(g) * Fr(1, m) ** g)
        check(sig[n - 1] >= p1, "one hole bound")
    def rho(m, f):
        return Fr(m - f, f) ** f * Fr(m ** f, falling(m, f))
    # rates C(m,f) = rho^(-1/m): rational upper bounds
    for m, f, c in ((4, 1, Fr(76, 100)), (20, 5, Fr(7396, 10000)), (200, 52, Fr(7347, 10000)),
                    (1000, 259, Fr(7343, 10000))):
        check(rho(m, f) * c ** m > 1, "rate bound")
        check(Fr((m - f) * m, f * (m - f + 1)) > 1, "one hole rate > 1")
    # enclosure of C* = exp(-g(a*)), g(a) = ln(1-a) - a ln a + a, by exact series
    def ln_bounds(x):          # x > 0 rational, atanh series with tail bound
        y = (x - 1) / (x + 1)
        t, s, k = y, Fr(0), 1
        for _ in range(40):
            s += t / k
            t *= y * y
            k += 2
        tail = abs(t) / k / (1 - y * y)
        return 2 * (s - tail), 2 * (s + tail)
    lo, hi = Fr(2592463, 10 ** 7), Fr(2592464, 10 ** 7)
    # g'(a) = -1/(1-a) - ln a is strictly decreasing on (0, 1), sign change in (lo, hi)
    check(-1 / (1 - lo) - ln_bounds(lo)[1] > 0, "g' > 0 at lo")
    check(-1 / (1 - hi) - ln_bounds(hi)[0] < 0, "g' < 0 at hi")
    # at a*, ln a* = -1/(1-a*), so g(a*) = ln(1-a*) + a* + a*/(1-a*)
    glo = ln_bounds(1 - hi)[0] + lo + lo / (1 - lo)
    ghi = ln_bounds(1 - lo)[1] + hi + hi / (1 - hi)
    check(-ln_bounds(Fr(734082, 10 ** 6))[1] < glo and ghi < -ln_bounds(Fr(734081, 10 ** 6))[0], "C* enclosure")
    print("Part 3: layered family formulas checked; rates C(m,f) < 0.76, 0.7396, 0.7347, 0.7343;"
          " 0.734081 < C* < 0.734082")


# --------------------------------------------------- Part 4: cycle thresholds
def part4():
    out = []
    for n in range(3, 13):
        A = [[Fr(int(j == i) + int(j == (i + 1) % n), 2) for j in range(n)] for i in range(n)]
        check_ds(A)
        sig = sigmas(A)
        for k in range(n + 1):
            check(sig[k] == Fr(2 * n * comb(2 * n - k, k), (2 * n - k) * 2 ** k), "cycle sigma formula")
        W = W_poly(sig)
        check(pval(W, Fr(0)) < 0 < pval(W, Fr(1)), "sign change")
        check(sturm_count(W, Fr(0), Fr(1)) == 1, "single root")
        lo, hi = 0, 10 ** 6
        while hi - lo > 1:
            mid = (lo + hi) // 2
            v = pval(W, Fr(mid, 10 ** 6))
            if v < 0:
                lo = mid
            else:
                hi = mid
        if n == 3:
            check(pval(W, Fr(1, 2)) == 0, "n=3 root is 1/2")
        if n == 4:
            check(len(W) == 3 and W[0] == -W[1] == -W[2] and W[1] > 0, "n=4 root solves s^2+s=1")
        out.append("%d:%.6f" % (n, hi / 10 ** 6))
    print("Part 4: (I+C_n)/2 has a single critical s_n in (0,1); rounded up to 6 digits:")
    print("        " + " ".join(out))


def main():
    part1()
    part2()
    part3()
    part4()
    print("ALL CHECKS PASSED")


DATA = """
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
"""

if __name__ == "__main__":
    main()
