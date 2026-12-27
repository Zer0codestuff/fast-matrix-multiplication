#!/usr/bin/env python3
"""Checks for PROOF.md. Standard library only, deterministic.

EXACT: rational arithmetic. CERT: interval-style bound with padding.
NUM: floating point tests, evidence only, not part of any proof."""
import sys
if not __debug__:
    sys.stderr.write("refusing to run with -O or -OO: assertions are required\n")
    raise SystemExit(2)
import math, random
from fractions import Fraction as Fr

COUNT = {"EXACT": 0, "CERT": 0, "NUM": 0}
def ck(kind, cond, msg):
    if not cond:
        raise SystemExit("FAIL [%s] %s" % (kind, msg))
    COUNT[kind] += 1

# ---------- small linear algebra ----------
def mul(A, B):
    Bt = list(zip(*B))
    return [[sum(x*y for x, y in zip(r, c)) for c in Bt] for r in A]
def adj(A):
    return [[complex(x).conjugate() for x in c] for c in zip(*A)]
def eigh(H, vectors=False):
    """Hermitian eigenvalues by cyclic complex Jacobi."""
    n = len(H); A = [[complex(x) for x in r] for r in H]
    V = [[complex(i == j) for j in range(n)] for i in range(n)]
    scale = sum(abs(x)**2 for r in A for x in r) or 1.0
    for _ in range(60):
        if sum(abs(A[i][j])**2 for i in range(n) for j in range(n) if i != j) < 1e-30*scale:
            break
        for p in range(n):
            for q in range(p+1, n):
                g = abs(A[p][q])
                if g < 1e-300: continue
                ph = A[p][q]/g
                th = (A[q][q].real-A[p][p].real)/(2*g)
                t = (1 if th >= 0 else -1)/(abs(th)+math.hypot(th, 1))
                c = 1/math.hypot(t, 1); s = t*c
                for M in (A, V):
                    for k in range(n):
                        x, y = M[k][p], M[k][q]
                        M[k][p] = c*x-s*ph.conjugate()*y; M[k][q] = s*ph*x+c*y
                for k in range(n):
                    x, y = A[p][k], A[q][k]
                    A[p][k] = c*x-s*ph*y; A[q][k] = s*ph.conjugate()*x+c*y
    else:
        raise SystemExit("Jacobi did not converge")
    w = [A[i][i].real for i in range(n)]
    return (w, V) if vectors else w
def sv2(X):                       # squared singular values
    G = mul(X, adj(X)) if len(X) <= len(X[0]) else mul(adj(X), X)
    return [max(x, 0.0) for x in eigh(G)]
def nrm(X, p): return sum(x**(p/2) for x in sv2(X) if x > 0)**(1/p)
def ent(X): return -sum(x*math.log(x) for x in sv2(X) if x > 0)
def fun(H, f):
    w, V = eigh(H, True); n = len(w)
    return [[sum(V[i][k]*f(w[k])*V[j][k].conjugate() for k in range(n)) for j in range(n)] for i in range(n)]
def block(T, i, j, d): return [r[j*d:(j+1)*d] for r in T[i*d:(i+1)*d]]
def comp(T, m, n, d, p): return [[nrm(block(T, i, j, d), p) for j in range(n)] for i in range(m)]
rng = random.Random(20240724)
def rand(a, b, sc):
    return [[complex(rng.gauss(0, 1), rng.gauss(0, 1))*math.exp(sc*rng.gauss(0, 1)) for _ in range(b)] for _ in range(a)]

# ---------- 1. Theorem A, exact vertex reduction ----------
def kernel(cols):                 # nonzero rational relation among the columns, or None
    k = len(cols); R = [[c[i] for c in cols] for i in range(len(cols[0]))]; piv = []; r = 0
    for c in range(k):
        q = next((i for i in range(r, len(R)) if R[i][c] != 0), None)
        if q is None: continue
        R[r], R[q] = R[q], R[r]; R[r] = [x/R[r][c] for x in R[r]]
        for i in range(len(R)):
            if i != r: R[i] = [x-R[i][c]*y for x, y in zip(R[i], R[r])]
        piv.append(c); r += 1
    free = [c for c in range(k) if c not in piv]
    if not free: return None
    v = [Fr(0)]*k; v[free[0]] = Fr(1)
    for i, c in enumerate(piv): v[c] = -R[i][free[0]]
    return v
def sym(c): return [c[i]*c[j] for i in range(len(c)) for j in range(i, len(c))]
def reduce_vertex(C, value=None):
    """Move along relations to a vertex. value(lam): choose the end with the larger value."""
    N = len(C); lam = [Fr(1)]*N
    while True:
        S = [j for j in range(N) if lam[j] > 0]
        v = kernel([sym(C[j]) for j in S])
        if v is None: return lam
        ends = []
        for sg in (1, -1):
            step = min(lam[j]/(-sg*x) for j, x in zip(S, v) if sg*x < 0)
            new = lam[:]
            for j, x in zip(S, v): new[j] += sg*step*x
            ends.append(new)
        lam = max(ends, key=value) if value else ends[0]
def testA():
    for m in (2, 3):
        for _ in range(40):
            N = rng.randint(4, 9)
            C = [[Fr(rng.randint(0, 9), rng.randint(1, 5)) for _ in range(m)] for _ in range(N)]
            C = [c if any(c) else [Fr(1)]*m for c in C]
            lam = reduce_vertex(C)
            M0 = [sum(sym(c)[k] for c in C) for k in range(m*(m+1)//2)]
            M1 = [sum(l*sym(c)[k] for l, c in zip(lam, C)) for k in range(m*(m+1)//2)]
            ck("EXACT", min(lam) >= 0 and M0 == M1, "fibre membership")
            ck("EXACT", sum(l > 0 for l in lam) <= m*(m+1)//2, "column count")
    for p in (1.0, 1.4, 1.8, 2.5, 3.3):       # the norm moves the right way at the chosen vertex
        for _ in range(3):
            d, N = 2, 5
            C = [[Fr(rng.randint(1, 9)), Fr(rng.randint(1, 9))] for _ in range(N)]
            cols = []
            for c in C:
                A, B = rand(d, d, .5), rand(d, d, .5); a, b = nrm(A, p), nrm(B, p)
                cols.append([[x*float(c[0])/a for x in r] for r in A]+[[x*float(c[1])/b for x in r] for r in B])
            def val(lam):
                T = [sum(([x*math.sqrt(l) for x in col[i]] for l, col in zip(lam, cols)), []) for i in range(2*d)]
                return nrm(T, p)*(1 if p > 2 else -1)
            base = val([1]*N); lam = reduce_vertex(C, val)
            ck("NUM", val(lam) >= base-1e-9 and sum(l > 0 for l in lam) <= 3, "vertex is extremal")

# ---------- 2. Theorems B, D, E on noncommuting blocks ----------
def testBDE():
    for t0 in range(120):
        m, n, d = rng.randint(2, 3), rng.randint(2, 3), 2
        T = rand(m*d, n*d, (0, .8, 1.6)[t0 % 3])
        ck("NUM", nrm(T, 4) <= nrm(comp(T, m, n, d, 4), 4)*(1+1e-10), "Lemma 1.1, k = 2")
        ck("NUM", abs(nrm(T, 2)/nrm(comp(T, m, n, d, 2), 2)-1) < 1e-10, "Lemma 1.1, k = 1")
        p = rng.uniform(2, 4); t = 2-4/p; C = comp(T, m, n, d, p); lhs = nrm(T, p)
        ck("NUM", lhs <= nrm(C, 2)**(1-t)*nrm(C, 4)**t*(1+1e-10), "(3.2)")
        F = [[x*math.exp(rng.gauss(0, .5)) for x in r] for r in C]
        E = [[(x/f**t)**(1/(1-t)) for x, f in zip(r, s)] for r, s in zip(C, F)]
        ck("NUM", lhs <= nrm(E, 2)**(1-t)*nrm(F, 4)**t*(1+1e-10), "(3.1)")
        p = rng.uniform(4, 6); t = 3-12/p; C = comp(T, m, n, d, p)
        ck("NUM", nrm(T, p) <= nrm(C, 4)**(1-t)*nrm(C, 6)**t*(1+1e-10), "Theorem B on [4,6]")
        p = rng.uniform(4/3, 2); t = 2-4*(p-1)/p; C = comp(T, m, n, d, p)
        Y = [[x*math.exp(rng.gauss(0, .3)) for x in r] for r in C]
        for Z in (C, Y):
            ip = sum(x*y for r, s in zip(Z, C) for x, y in zip(r, s))
            ck("NUM", nrm(T, p) >= ip/(nrm(Z, 2)**(1-t)*nrm(Z, 4)**t)*(1-1e-10), "Theorem D(a)")
        if m == 2:
            p = rng.uniform(2, 4)
            ck("NUM", nrm(T, p) <= 1.01*nrm(comp(T, m, n, d, p), p), "Theorem C, p >= 2")
            p = rng.uniform(4/3, 2)
            ck("NUM", nrm(T, p) >= nrm(comp(T, m, n, d, p), p)/1.06, "Theorem C, p <= 2")
        s = nrm(T, 2); T = [[x/s for x in r] for r in T]; C = comp(T, m, n, d, 2)
        blk = 0.0
        for i in range(m):
            for j in range(n):
                P = C[i][j]**2; blk += ent(block(T, i, j, d))+P*math.log(P)
        ck("NUM", ent(T) >= blk-4*math.log(nrm(C, 4))-1e-9, "(5.3)")
        F = [[x*math.exp(rng.gauss(0, .3)) for x in r] for r in C]
        gain = sum(2*c*c*math.log(f*f/(c*c)) for r, s in zip(C, F) for c, f in zip(r, s))
        ck("NUM", ent(T) >= blk+gain-4*math.log(nrm(F, 4))-1e-9, "(5.2)")
    # Audenaert's scalar matrix: entrywise compression fails with four rows, Theorems B and E survive
    A = [[3, 0, -2, -2], [0, 3, 2, -1], [-2, 2, 4, 0], [-2, -1, 0, 3]]; B = [[abs(x) for x in r] for r in A]
    ck("NUM", abs(nrm(A, 1.5)-9.49929) < 1e-4 and abs(nrm(B, 1.5)-9.63184) < 1e-4, "literature values")
    ck("NUM", nrm(A, 1.5) < nrm(B, 1.5)-.1, "literal m x n extension is false")
    ck("NUM", nrm(A, 1.5) >= nrm(B, 2)**(5/3)/nrm(B, 4)**(2/3), "Theorem D(a) on the same matrix")
    f = nrm(A, 2); A = [[x/f for x in r] for r in A]; B = [[x/f for x in r] for r in B]
    ck("NUM", ent(A) < ent(B)-1e-3, "(5.1) fails with four rows")
    ck("NUM", ent(A) >= -4*math.log(nrm(B, 4)), "(5.3) holds on the same matrix")

# ---------- 3. Theorem C constants ----------
def certify(bound, target):
    st = [(0.0, 1.0, 1.0, 2.0)]; done = 0
    while st:
        a, b, s, u = st.pop()
        if bound(a, b, s, u)+1e-9 <= target: done += 1; continue
        ck_ok = b-a > 1e-7 or u-s > 1e-7
        if not ck_ok or done > 3000000: raise SystemExit("FAIL certificate")
        if b-a >= u-s: c = (a+b)/2; st += [(a, c, s, u), (c, b, s, u)]
        else: c = (s+u)/2; st += [(a, b, s, c), (a, b, c, u)]
    return done
l1 = math.log1p
def bK(a, b, s, u):
    return max(0.0, (2-s)*l1(b)+(u-1)*l1(b*b)-l1(a**u))/(2*s)
def bL(a, b, s, u):
    return (1-1/(2*u))*l1(b**(u/(2*u-1)))-(1.5-1/s)*l1(a)+(.5-1/(2*u))*l1(b*b)
def testC():
    for f, c, name in ((bK, 1.01, "K"), (bL, 1.06, "L")):
        k = certify(f, math.log(c)); ck("CERT", k > 0, name)
        print("  certified %s_p <= %s with %d boxes" % (name, c, k))
    ck("NUM", max(bK(v/400, v/400, 1+s/400, 1+s/400) for v in range(401) for s in range(401)) > math.log(1.009), "K is not smaller than 1.009")

# ---------- 4. Theorem F ingredients ----------
def testF():
    for _ in range(40):
        d = 2; S = mul(*(lambda K: (K, adj(K)))(rand(4, rng.randint(2, 4), .6)))
        r = rng.uniform(1.05, 2); C = comp(S, 2, 2, d, r)
        ck("NUM", nrm(C, r) <= nrm(S, r)*(1+1e-10), "King, 1 <= r <= 2")
        S12 = block(S, 0, 1, d); L = fun(mul(S12, adj(S12)), lambda x: math.sqrt(max(x, 0))); R = fun(mul(adj(S12), S12), lambda x: math.sqrt(max(x, 0)))
        x = math.exp(rng.gauss(0, 1)); y = C[0][1]; D = [[0j]*4 for _ in range(4)]
        for i in range(d):
            for j in range(d):
                D[i][j] = S[i][j]+x*L[i][j]/y; D[i+d][j+d] = S[i+d][j+d]+y*R[i][j]/x
        gap = eigh([[p-q for p, q in zip(a, b)] for a, b in zip(D, S)])
        ck("NUM", min(gap) >= -1e-9*nrm(S, 2), "Corollary 6.1 majorant")
        ck("NUM", nrm(block(D, 0, 0, d), r) <= (C[0][0]+x)*(1+1e-10) and nrm(block(D, 1, 1, d), r) <= (C[1][1]+y*y/x)*(1+1e-10), "Corollary 6.1 norms")
    # Section 7.1: for 2 x 2, ||C||_1^2 = ||C||_2^2 + 2|det C|
    n1 = lambda M: sum(x*x for r in M for x in r)+2*abs(M[0][0]*M[1][1]-M[0][1]*M[1][0])
    ck("EXACT", n1([[1, 1], [0, 1]]) == 5 and n1([[1, 1], [1, 1]]) == 4, "monotonicity fails at p = 1")

if __name__ == "__main__":
    for f in (testA, testBDE, testC, testF): f()
    print("PASS", COUNT, "total", sum(COUNT.values()))
    print("MI-01 with constant 1 is NOT proved by this package.")
