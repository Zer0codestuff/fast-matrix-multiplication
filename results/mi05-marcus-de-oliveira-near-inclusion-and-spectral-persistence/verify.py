#!/usr/bin/env python3
"""Deterministic checks for PROOF.md (MI-05). Python 3 standard library only.

[EXACT]   Gaussian-rational arithmetic, no rounding.
[NUMERIC] floating point sanity check; it proves nothing.
The theorems are proved in PROOF.md. The instance checks below guard the
identities, constants and conventions used there; they do not replace proofs.
"""
import sys
if not __debug__:
    sys.stderr.write("verify.py: refusing to run with assertions disabled (-O/-OO)\n")
    sys.exit(2)
import cmath, math, random
from fractions import Fraction as Fr
from itertools import combinations, permutations

COUNT = 0
def check(ok, msg):
    global COUNT
    if not ok:
        print("FAIL:", msg); sys.exit(1)
    COUNT += 1

class G:
    """Gaussian rational."""
    __slots__ = ("x", "y")
    def __init__(s, x=0, y=0): s.x = Fr(x); s.y = Fr(y)
    def __add__(s, o): o = g(o); return G(s.x+o.x, s.y+o.y)
    __radd__ = __add__
    def __neg__(s): return G(-s.x, -s.y)
    def __sub__(s, o): return s + (-g(o))
    def __rsub__(s, o): return g(o) - s
    def __mul__(s, o): o = g(o); return G(s.x*o.x-s.y*o.y, s.x*o.y+s.y*o.x)
    __rmul__ = __mul__
    def conj(s): return G(s.x, -s.y)
    def n2(s): return s.x*s.x+s.y*s.y
    def inv(s): d = s.n2(); return G(s.x/d, -s.y/d)
    def __truediv__(s, o): return s*g(o).inv()
    def __eq__(s, o): o = g(o); return s.x == o.x and s.y == o.y
    __hash__ = None
    def c(s): return complex(float(s.x), float(s.y))
def g(v): return v if isinstance(v, G) else G(v)

def mul(A, B):
    return [[sum((A[i][k]*B[k][j] for k in range(len(B))), G()) for j in range(len(B[0]))] for i in range(len(A))]
def add(A, B): return [[x+y for x, y in zip(r, s)] for r, s in zip(A, B)]
def scal(c, A): return [[c*x for x in r] for r in A]
def star(A): return [[A[i][j].conj() for i in range(len(A))] for j in range(len(A[0]))]
def dg(v): return [[g(v[i]) if i == j else G() for j in range(len(v))] for i in range(len(v))]
def eye(n): return dg([1]*n)
def det(A):
    A = [r[:] for r in A]; n = len(A); d = G(1)
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i].n2() != 0), None)
        if p is None: return G()
        if p != i: A[i], A[p] = A[p], A[i]; d = -d
        d = d*A[i][i]; iv = A[i][i].inv()
        for r in range(i+1, n):
            f = A[r][i]*iv
            if f.n2() != 0: A[r] = [x-f*y for x, y in zip(A[r], A[i])]
    return d
def inverse(A):
    n = len(A); M = [A[i][:]+eye(n)[i] for i in range(n)]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i].n2() != 0)
        M[i], M[p] = M[p], M[i]; iv = M[i][i].inv(); M[i] = [iv*x for x in M[i]]
        for r in range(n):
            if r != i:
                f = M[r][i]; M[r] = [x-f*y for x, y in zip(M[r], M[i])]
    return [r[n:] for r in M]
def same(A, B): return all(x == y for r, s in zip(A, B) for x, y in zip(r, s))
def minor(A, I, J): return det([[A[i][j] for j in J] for i in I]) if I else G(1)

rng = random.Random(20261227)
def rq(m=6, d=4): return Fr(rng.randint(-m, m), rng.randint(1, d))
def rg(m=6, d=4): return G(rq(m, d), rq(m, d))
def skew(n, pairs=None, m=3, d=2):
    K = [[G() for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            if pairs is not None and (i, j) not in pairs: continue
            if i == j: K[i][i] = G(0, rq(m, d))
            else: z = rg(m, d); K[i][j] = z; K[j][i] = -z.conj()
    return K
def cayley(K):
    n = len(K); return mul(add(eye(n), scal(G(-1), K)), inverse(add(eye(n), K)))
def unitary(n, pairs=None): return cayley(skew(n, pairs))
def perms(n): return list(permutations(range(n)))
def Pmat(p): return [[G(1) if p[i] == j else G() for j in range(len(p))] for i in range(len(p))]
def prod(it):
    r = G(1)
    for x in it: r = r*x
    return r
def P(a, b, s): return prod(g(a[s[i]])+g(b[i]) for i in range(len(b)))
def D(V, a, b): return det(add(mul(mul(V, dg(a)), star(V)), dg(b)))
def birkhoff(W):
    """Exact Birkhoff decomposition of a rational doubly stochastic matrix."""
    n = len(W); W = [r[:] for r in W]; out = []
    while any(x for r in W for x in r):
        match = [-1]*n
        def aug(i, seen):
            for j in range(n):
                if W[i][j] > 0 and j not in seen:
                    seen.add(j)
                    if match[j] < 0 or aug(match[j], seen): match[j] = i; return True
            return False
        for i in range(n): check(aug(i, set()), "Birkhoff matching exists")
        s = [0]*n
        for j, i in enumerate(match): s[i] = j
        t = min(W[i][s[i]] for i in range(n)); out.append((t, tuple(s)))
        for i in range(n): W[i][s[i]] -= t
    return out

# ---------------------------------------------------------------- 1
def s1():
    for n in (2, 3, 4, 5):
        for _ in range(3):
            V = unitary(n); a = [rg() for _ in range(n)]; b = [rg() for _ in range(n)]
            check(same(mul(V, star(V)), eye(n)), "V unitary")
            X = [[(a[j]+b[i]) for j in range(n)] for i in range(n)]
            H = [[X[i][j]*V[i][j] for j in range(n)] for i in range(n)]
            check(D(V, a, b)*det(V) == det(H), "det(VAV*+B) det V = det(X o V)")
    V = unitary(4); a = [rg() for _ in range(4)]; b = [rg() for _ in range(4)]; t = G()
    for k in range(5):
        for I in combinations(range(4), k):
            for J in combinations(range(4), k):
                t = t+G(minor(V, I, J).n2())*prod(a[j] for j in J)*prod(b[i] for i in range(4) if i not in I)
    check(t == D(V, a, b), "squared-minor expansion")
    print("[EXACT]   1. Hadamard-product identity and squared-minor expansion")

# ---------------------------------------------------------------- 2
def s2():
    """Rational upper bounds for the constants of Theorem 1."""
    e_hi = Fr(2718281829, 10**9); l_hi = Fr(693147181, 10**9)
    check(sum(Fr(1, math.factorial(k)) for k in range(16))+Fr(2, math.factorial(16)) < e_hi, "e upper bound")
    ln2 = sum(Fr(1, k*2**k) for k in range(1, 41))+Fr(1, 41*2**40)
    check(ln2 < l_hi, "ln 2 upper bound")
    # sum_{k>=2} (e rho/k)^k at rho = ln 2, tail: ratio < 1/2 from k = 8 on
    S = sum((e_hi*l_hi/k)**k for k in range(2, 12))+2*(e_hi*l_hi/12)**12
    check(l_hi+S < Fr(5, 2), "rho+S(rho) < 5/2 at delta = 1/2")
    T = S+(2-1-Fr(693147180, 10**9))
    check(T < Fr(25, 16), "second order constant < 25/4 * (1/2)^2")
    print("[EXACT]   2. constants: (rho+S)/delta <= %.4f < 5, (S+tail)/delta^2 <= %.4f < 25/4 at delta=1/2" % (float(2*(l_hi+S)), float(4*T)))

# ---------------------------------------------------------------- 3
def s3():
    small = tot = 0
    for trial in range(60):
        n = rng.choice((3, 3, 4, 4, 5)); V = unitary(n); ps = perms(n)
        eps = Fr(1, rng.choice((1, 3, 10, 40, 200)))
        if trial % 2:       # normal pair
            a = [G(eps)*rg() for _ in range(n)]; b = [rg()+G(9, 5) for _ in range(n)]
            X = [[a[j]+b[i] for j in range(n)] for i in range(n)]
        else:               # arbitrary X
            r = [rg()+G(9) for _ in range(n)]; c = [rg()+G(0, 8) for _ in range(n)]
            X = [[r[i]*c[j]*(G(1)+G(eps/4)*rg()) for j in range(n)] for i in range(n)]
        PP = {s: prod(X[i][s[i]] for i in range(n)) for s in ps}
        Dv = det([[X[i][j]*V[i][j] for j in range(n)] for i in range(n)])/det(V)
        check(Dv.n2() <= max(z.n2() for z in PP.values()), "modulus bound")
        P0 = PP[tuple(range(n))]; dl2 = max((z-P0).n2() for z in PP.values())
        check((Dv-P0).n2() <= 25*dl2, "Theorem 1(a)"); tot += 1
        if 4*dl2 <= P0.n2():
            small += 1
            W = [[V[i][j].n2() for j in range(n)] for i in range(n)]
            q = G()
            for t, s in birkhoff(W): q = q+G(t)*PP[s]
            check((Dv-q).n2()*P0.n2() <= Fr(625, 16)*dl2*dl2, "Theorem 1(b)")
    check(small >= 15, "enough small-delta instances")
    print("[EXACT]   3. Theorem 1 on %d rational instances (%d with delta <= 1/2, exact Birkhoff weights)" % (tot, small))

def s3b():
    r = random.Random(5); worst = 0.; m = 0
    for _ in range(1500):
        n = r.choice((3, 4, 5)); e = 10**r.uniform(-3, -.3); z = lambda: complex(r.gauss(0, 1), r.gauss(0, 1))
        X = [[cmath.exp(e*z()) for _ in range(n)] for _ in range(n)]
        R = [cmath.exp(3*z()) for _ in range(n)]; C = [cmath.exp(3*z()) for _ in range(n)]
        X = [[R[i]*X[i][j]*C[j] for j in range(n)] for i in range(n)]
        w = {s: math.prod(X[i][s[i]] for i in range(n))/math.prod(X[i][i] for i in range(n)) for s in perms(n)}
        if max(abs(v-1) for v in w.values()) > .5: continue
        m += 1
        Y = [[X[i][j]/X[i][i] for j in range(n)] for i in range(n)]
        Z = [[Y[i][j]*Y[j][0]/Y[i][0] for j in range(n)] for i in range(n)]
        l = [[0j]*n for _ in range(n)]
        for i in range(n):
            for j in range(1, n):
                if i != j: l[i][j] = cmath.log(Z[0][j]) if i == 0 else cmath.log(Z[i][j]*Z[0][i])-cmath.log(Z[0][i])
        for s, v in w.items(): worst = max(worst, abs(sum(l[i][s[i]] for i in range(n))-cmath.log(v)))
    check(m > 300 and worst < 1e-9, "branch lemma"); print("[NUMERIC] 4. branch lemma L_sigma = Log(P_sigma/P_id) on %d samples, max error %.1e" % (m, worst))

# ---------------------------------------------------------------- 5
def s5():
    """Second order is sharp for general X, and inclusion fails there."""
    K = [[G(), G(1), G(1)], [G(-1), G(), G(0, 1)], [G(-1), G(0, 1), G()]]
    V = cayley(K); check(same(mul(V, star(V)), eye(3)), "unitary")
    l = [[Fr(0), Fr(1), Fr(0)], [Fr(0), Fr(0), Fr(2)], [Fr(1), Fr(0), Fr(0)]]
    f1 = sum(l[i][j]*V[i][j].n2() for i in range(3) for j in range(3))
    M = mul([[G(l[i][j])*V[i][j] for j in range(3)] for i in range(3)], star(V))
    M2 = mul([[G(l[i][j]**2)*V[i][j] for j in range(3)] for i in range(3)], star(V))
    tr = lambda A: A[0][0]+A[1][1]+A[2][2]
    check(tr(M) == G(f1), "F'(0) = sum |V|^2 l")
    F2 = tr(M2)+tr(M)*tr(M)-tr(mul(M, M))
    check(F2.y == Fr(-4, 5), "Im F''(0) = -4/5")
    for N in (10, 1000):   # X = 1+l/N entrywise: positive reals
        X = [[G(1+l[i][j]/N) for j in range(3)] for i in range(3)]
        Dv = det([[X[i][j]*V[i][j] for j in range(3)] for i in range(3)])/det(V)
        check(Dv.y != 0, "real hull, nonreal value")
        # X=1+l/N has second derivative F2 - sum l^2|V|^2, with the same imaginary part
        check(abs(Dv.y*N*N-F2.y/2) <= Fr(20, N), "distance is of exact order N^-2")
    print("[EXACT]   5. positive 3x3 X with det(X o V)/det V nonreal: Im F''(0) = %s" % F2.y)

# ---------------------------------------------------------------- 6
class Ser:
    """Gaussian rational power series in s modulo s^3."""
    def __init__(s, c): s.c = (list(c)+[G()]*3)[:3]
    def __add__(s, o): return Ser([x+y for x, y in zip(s.c, o.c)])
    def __sub__(s, o): return Ser([x-y for x, y in zip(s.c, o.c)])
    def __mul__(s, o): return Ser([sum((s.c[i]*o.c[k-i] for i in range(k+1)), G()) for k in range(3)])
def serdet(M):
    if len(M) == 1: return M[0][0]
    t = Ser([])
    for j in range(len(M)):
        x = M[0][j]*serdet([r[:j]+r[j+1:] for r in M[1:]]); t = t+x if j % 2 == 0 else t-x
    return t
def curve(K, V, a, b):
    """D(exp(sK)V; a, b) modulo s^3."""
    S = mul(mul(V, dg(a)), star(V)); c = lambda A, B: add(mul(A, B), scal(G(-1), mul(B, A)))
    S1 = c(K, S); S2 = scal(G(Fr(1, 2)), c(K, S1)); n = len(a)
    return serdet([[Ser([S[i][j]+(b[i] if i == j else G()), S1[i][j], S2[i][j]]) for j in range(n)] for i in range(n)])
def s6():
    for n in (3, 4, 5):
        a = [rg() for _ in range(n)]; b = [rg() for _ in range(n)]
        s = list(range(n)); rng.shuffle(s); W = unitary(n, {(0, 0), (0, 1), (1, 1)})
        V = mul(W, Pmat(s)); gm = W[0][1].n2(); r = s[:]; r[0], r[1] = r[1], r[0]
        check(D(V, a, b) == G(1-gm)*P(a, b, s)+G(gm)*P(a, b, r), "exchange family stays on the edge")
        off = {(i, j) for i in range(n) for j in range(i+1, n)}-{(0, 1)}
        check(curve(skew(n, off), V, a, b).c[1] == 0, "normal derivative vanishes on exchange family")
        K = skew(n); c = curve(K, Pmat(s), a, b); t = G()
        for i, j in combinations(range(n), 2):
            q = s[:]; q[i], q[j] = q[j], q[i]; t = t+G(K[i][j].n2())*(P(a, b, q)-P(a, b, s))
        check(c.c[1] == 0 and c.c[2] == t, "second variation at a permutation matrix")
    print("[EXACT]   6. edge family, vanishing normal derivative, second variation (n=3,4,5)")

# ---------------------------------------------------------------- 7
def s7():
    """First order splitting formula on the critical orbit U(2)_{jk} Pi_p G."""
    for vals, blocks in (((0, 0, 1, 1), ((0, 1), (2, 3))), ((0, 0, 1, 1, 1), ((0, 1), (2, 3, 4))), ((0, 0, 1, 3, 3), ((0, 1), (2,), (3, 4)))):
        n = len(vals); a0 = [G(v, 1) for v in vals]; b = [rg()+G(7) for _ in range(n)]; c = [rg() for _ in range(n)]
        inb = {(i, j) for B in blocks for i in B for j in B if i <= j}
        Gm = unitary(n, inb); check(same(mul(Gm, dg(a0)), mul(dg(a0), Gm)), "centralizer")
        s = list(range(n)); rng.shuffle(s); p = [a0[s[i]] for i in range(n)]
        j, k = next((i, l) for i in range(n) for l in range(i+1, n) if not p[i] == p[l])
        W = unitary(n, {(j, j), (j, k), (k, k)}); gm = W[j][k].n2()
        Q = mul(Pmat(s), Gm); V = mul(W, Q); q = p[:]; q[j], q[k] = q[k], q[j]
        tau = lambda r: [prod(r[l]+b[l] for l in range(n) if l != i) for i in range(n)]
        tp, tq = tau(p), tau(q); sw = list(range(n)); sw[j], sw[k] = k, j
        psi = lambda Z, t: sum((G(Z[i][l].n2())*c[l]*t[i] for i in range(n) for l in range(n)), G())
        SQ = [Q[sw[i]] for i in range(n)]
        # exact t-derivative: tr(adj(S0+B) V D_c V*)
        M = add(mul(mul(V, dg(a0)), star(V)), dg(b)); dM = det(M); check(dM.n2() != 0, "nonsingular sample")
        T = mul(mul(inverse(M), V), mul(dg(c), star(V))); d1 = dM*sum((T[i][i] for i in range(n)), G())
        check(d1 == G(1-gm)*psi(Q, tp)+G(gm)*psi(SQ, tq), "splitting derivative formula")
    # projection lemma: two distinct eigenvalues
    for n, r in ((4, 2), (5, 2), (5, 3)):
        V = unitary(n); b = [rg() for _ in range(n)]; al, be = rg(), rg(); a = [al]*r+[be]*(n-r); t = G(); w = Fr(0)
        for R in combinations(range(n), r):
            pr = minor(V, R, tuple(range(r))).n2(); w += pr
            t = t+G(pr)*prod((al if i in R else be)+b[i] for i in range(n))
        check(w == 1 and t == D(V, a, b), "two-value convex identity")
    print("[EXACT]   7. splitting derivative formula and the two-eigenvalue convex identity")

# ---------------------------------------------------------------- 8
def cross(o, p, q): return (p.x-o.x)*(q.y-o.y)-(p.y-o.y)*(q.x-o.x)
def edges(pts):
    """pts: list of (label, G). Returns oriented hull edges with the labels on each."""
    out = []; seen = set()
    for l1, z1 in pts:
        for l2, z2 in pts:
            if z1 == z2: continue
            cs = [cross(z1, z2, z) for _, z in pts]
            if min(cs) >= 0 and max(cs) > 0:
                on = frozenset(l for (l, _), v in zip(pts, cs) if v == 0)
                if on not in seen: seen.add(on); out.append((l1, l2, on))
    return out
def sampled_excess(a, b, seed, reps):
    """max over sampled V of (violation)/(edge length^2), V near every edge family and random."""
    r = random.Random(seed); n = len(a); ps = perms(n); pt = {s: math.prod(a[s[i]]+b[i] for i in range(n)) for s in ps}
    E = [(s, q) for s, q, _ in edges([(s, G(Fr(z.real), Fr(z.imag))) for s, z in pt.items()])]; worst = -9.
    def fdet(M):
        M = [x[:] for x in M]; d = 1
        for i in range(n):
            p = max(range(i, n), key=lambda k: abs(M[k][i]))
            if M[p][i] == 0: return 0
            if p != i: M[i], M[p] = M[p], M[i]; d = -d
            d *= M[i][i]
            for k in range(i+1, n):
                f = M[k][i]/M[i][i]; M[k] = [x-f*y for x, y in zip(M[k], M[i])]
        return d
    for (s, q) in E:
        mv = [i for i in range(n) if s[i] != q[i]]
        for _ in range(reps):
            V = [[1.+0j if s[i] == j else 0j for j in range(n)] for i in range(n)]
            th = r.uniform(0, math.pi/2) if len(mv) == 2 else 0.
            i, j = mv[0], mv[1]; V[i], V[j] = [math.cos(th)*x-math.sin(th)*y for x, y in zip(V[i], V[j])], [math.sin(th)*x+math.cos(th)*y for x, y in zip(V[i], V[j])]
            sz = 10**r.uniform(-4, .3)
            V = [[x+sz*complex(r.gauss(0, 1), r.gauss(0, 1)) for x in row] for row in V]
            for x in range(n):
                for y in range(x):
                    ip = sum(u*v.conjugate() for u, v in zip(V[x], V[y])); V[x] = [u-ip*v for u, v in zip(V[x], V[y])]
                nm = math.sqrt(sum(abs(u)**2 for u in V[x])); V[x] = [u/nm for u in V[x]]
            d = fdet([[sum(V[x][k]*a[k]*V[y][k].conjugate() for k in range(n))+(b[x] if x == y else 0) for y in range(n)] for x in range(n)])
            for (s2, q2) in E:
                e = pt[q2]-pt[s2]; worst = max(worst, -((d-pt[s2])*e.conjugate()).imag/abs(e)**2)
    return len(E), worst
def concyclic(z):
    p, q, r = z[:3]; f = lambda w: (w-p)*(r-q)/((w-q)*(r-p)); return all(f(w).y == 0 for w in z[3:])
def s8():
    b = [G(3, 1), G(-1, 2), G(1, -3), G(-2, -1)]; n = 4
    for name, a0 in (("simple real", [G(0), G(1), G(3), G(7)]), ("two values", [G(0), G(0), G(1), G(1)])):
        cl = {}
        for s in perms(n): cl.setdefault(tuple(a0[x].x for x in s), P(a0, b, s))
        E = edges(list(cl.items()))
        check(len(E) >= 3 and all(len(on) == 2 for _, _, on in E), "hypothesis (H) for "+name)
        check(all(cl[p].n2() != 0 for p, _, _ in E), "nonzero vertices")
        check(all(not b[i] == b[j] for i in range(n) for j in range(i)), "b simple")
        ex = sum(1 for p, q, _ in E if sum(x != y for x, y in zip(p, q)) == 2)
        c = [G(1, 2), G(-2, 1), G(0, -3), G(2, 1)]; t = Fr(1, 1000); a = [x+G(t)*y for x, y in zip(a0, c)]
        check(not concyclic(a) and not concyclic([-x for x in b]), "perturbed pair not covered by the circle theorem")
        ne, w = sampled_excess([x.c() for x in a], [x.c() for x in b], 11, 150)
        check(w < 1e-9, "no sampled violation")
        print("[EXACT]   8. (H) holds for %s a0 (%d edges, %d exchange); a0+c/1000 is not concyclic" % (name, len(E), ex))
        print("[NUMERIC]    perturbed polygon: %d edges, max sampled outward excess %.1e" % (ne, w))

for f in (s1, s2, s3, s3b, s5, s6, s7, s8): f()
print("ALL %d CHECKS PASSED" % COUNT)
