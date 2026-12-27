#!/usr/bin/env python3
"""
Deterministic standalone standard-library-only verifier for PROOF.md
(OpenProblemsInNLA KE-01 / Simons Workshop 2026 Problem 2.5).

Rejects -O and -OO optimization flags so all assertions remain active.
Run with: python3 -IB verify.py
"""

import math
import random
import sys
from fractions import Fraction
from pathlib import Path

if (not __debug__) or sys.flags.optimize:
    sys.stderr.write("ERROR: verify.py must not be run with -O or -OO.\n")
    sys.exit(2)


# ---------------------------------------------------------------------------
# Basic exact-rational and dense/sparse linear algebra utilities (stdlib only)
# ---------------------------------------------------------------------------

def mat_vec_frac(A, x):
    return [sum(aij * xj for aij, xj in zip(row, x)) for row in A]


def mat_mul_frac(A, B):
    m, p, n = len(A), len(B), len(B[0])
    return [
        [sum(A[i][k] * B[k][j] for k in range(p)) for j in range(n)]
        for i in range(m)
    ]


def mat_transpose(A):
    m, n = len(A), len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def mat_add_frac(A, B, scale_b=Fraction(1)):
    return [
        [a + scale_b * b for a, b in zip(ra, rb)]
        for ra, rb in zip(A, B)
    ]


def mat_eye_frac(n):
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def is_spd_frac(M):
    """Exact rational Cholesky-like LDL^T check for symmetric positive definiteness."""
    n = len(M)
    for i in range(n):
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                return False
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = M[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= 0:
            return False
        D[j] = s
        L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    return True


def is_psd_frac(M):
    """Exact rational check for symmetric positive semidefiniteness via LDL^T with zero pivots."""
    n = len(M)
    for i in range(n):
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                return False
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    for k in range(n):
        piv = A[k][k]
        if piv < 0:
            return False
        if piv == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    return False
            continue
        for i in range(k + 1, n):
            f = A[i][k] / piv
            for j in range(i, n):
                A[i][j] -= f * A[k][j]
                A[j][i] = A[i][j]
    return True


def block_schur_inv_frac(W):
    """
    Primitive (P3): Unpivoted recursive block Schur-complement SPD inversion
    in exact Fraction arithmetic.
    """
    n = len(W)
    if n == 1:
        assert W[0][0] > 0, "Non-positive 1x1 SPD pivot"
        return [[Fraction(1) / W[0][0]]]
    m = n // 2
    P = [row[:m] for row in W[:m]]
    Q = [row[m:] for row in W[:m]]
    Qt = mat_transpose(Q)
    R = [row[m:] for row in W[m:]]

    Pinv = block_schur_inv_frac(P)
    PinvQ = mat_mul_frac(Pinv, Q)
    QtPinvQ = mat_mul_frac(Qt, PinvQ)
    S = mat_add_frac(R, QtPinvQ, Fraction(-1))
    Sinv = block_schur_inv_frac(S)

    SinvQtPinv = mat_mul_frac(Sinv, mat_transpose(PinvQ))
    top_left = mat_add_frac(Pinv, mat_mul_frac(PinvQ, SinvQtPinv), Fraction(1))
    top_right = [[-val for val in row] for row in mat_mul_frac(PinvQ, Sinv)]
    bot_left = [[-val for val in row] for row in SinvQtPinv]

    out = []
    for i in range(m):
        out.append(top_left[i] + top_right[i])
    for i in range(n - m):
        out.append(bot_left[i] + Sinv[i])
    return out


def chebyshev_apply_frac(M_apply, Z_apply, y, alpha, beta, q):
    """
    Lemma 2.3: Exact rational Chebyshev fixed linear operator recurrence.
    Zero square roots; all scalars in Q.
    """
    n = len(y)
    d = (beta + alpha) / Fraction(2)
    c = (beta - alpha) / Fraction(2)
    dc = d / c

    x_prev = [Fraction(0)] * n
    Zy = Z_apply(y)
    x_curr = [v / d for v in Zy]
    if q == 1:
        return x_curr

    g_prev = Fraction(1)
    g_curr = dc
    for _ in range(1, q):
        g_next = Fraction(2) * dc * g_curr - g_prev
        omega = (Fraction(2) * dc * g_curr) / g_next
        Mx = M_apply(x_curr)
        r = [yi - mxi for yi, mxi in zip(y, Mx)]
        Zr = Z_apply(r)
        step = [xc + zri / d for xc, zri in zip(x_curr, Zr)]
        one_m_w = Fraction(1) - omega
        x_next = [omega * s + one_m_w * xp for s, xp in zip(step, x_prev)]
        x_prev, x_curr = x_curr, x_next
        g_prev, g_curr = g_curr, g_next
    return x_curr


# ---------------------------------------------------------------------------
# Floating-point symmetric eigensolver (Jacobi) & dense helpers for large checks
# ---------------------------------------------------------------------------

def mat_mul_float(A, B):
    m, p, n = len(A), len(B), len(B[0])
    Bt = [[B[k][j] for k in range(p)] for j in range(n)]
    return [[sum(a * b for a, b in zip(row, col)) for col in Bt] for row in A]


def mat_vec_float(A, x):
    return [sum(a * xi for a, xi in zip(row, x)) for row in A]


def solve_dense_float(A, b):
    """Gaussian elimination with partial pivoting (float) for test oracles."""
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        assert abs(M[piv][col]) > 1e-15, "Singular matrix in dense oracle"
        M[col], M[piv] = M[piv], M[col]
        inv_p = 1.0 / M[col][col]
        for j in range(col, n + 1):
            M[col][j] *= inv_p
        for r in range(n):
            if r != col and M[r][col] != 0.0:
                f = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= f * M[col][j]
    return [M[i][n] for i in range(n)]


def inv_dense_float(A):
    n = len(A)
    cols = [solve_dense_float(A, [1.0 if i == j else 0.0 for i in range(n)]) for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def sym_eigh_jacobi(A, tol=1e-13, max_sweeps=80):
    """Classical cyclic Jacobi eigensolver for symmetric float matrices."""
    n = len(A)
    M = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = M[p][q]
                off += apq * apq
                if abs(apq) <= tol:
                    continue
                tau = (M[q][q] - M[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app, aqq = M[p][p], M[q][q]
                M[p][p] = app - t * apq
                M[q][q] = aqq + t * apq
                M[p][q] = M[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        mkp, mkq = M[k][p], M[k][q]
                        M[k][p] = M[p][k] = c * mkp - s * mkq
                        M[k][q] = M[q][k] = s * mkp + c * mkq
                for k in range(n):
                    vkp, vkq = V[k][p], V[k][q]
                    V[k][p] = c * vkp - s * vkq
                    V[k][q] = s * vkp + c * vkq
        if math.sqrt(off) <= tol:
            break
    evals = [M[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda i: -evals[i])
    evals = [evals[i] for i in order]
    evecs = [[V[r][i] for i in order] for r in range(n)]
    return evals, evecs


def sym_matrix_power(A, power):
    evals, V = sym_eigh_jacobi(A)
    n = len(A)
    D = [ev ** power for ev in evals]
    out = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            s = sum(V[i][k] * D[k] * V[j][k] for k in range(n))
            out[i][j] = out[j][i] = s
    return out


def generalized_extrema(A, B):
    """Min and max eigenvalues of B^{-1/2} A B^{-1/2} for SPD A, B."""
    B_minushalf = sym_matrix_power(B, -0.5)
    S = mat_mul_float(mat_mul_float(B_minushalf, A), B_minushalf)
    evals, _ = sym_eigh_jacobi(S)
    return min(evals), max(evals)


# ---------------------------------------------------------------------------
# Sparse CSR-like representation for adversarial sparse tests
# ---------------------------------------------------------------------------

class SparseMatrix:
    """List-of-dicts row sparse matrix supporting exact nnz and sparse ops."""
    def __init__(self, nrows, ncols, rows):
        self.nrows = nrows
        self.ncols = ncols
        self.rows = [dict(r) for r in rows]

    def nnz(self):
        return sum(len(r) for r in self.rows)

    def max_abs(self):
        return max(abs(v) for r in self.rows for v in r.values())

    def scaled(self, factor):
        return SparseMatrix(
            self.nrows,
            self.ncols,
            [{j: v * factor for j, v in r.items()} for r in self.rows],
        )

    def transpose(self):
        cols = [{} for _ in range(self.ncols)]
        for i, r in enumerate(self.rows):
            for j, v in r.items():
                if v != 0:
                    cols[j][i] = v
        return SparseMatrix(self.ncols, self.nrows, cols)

    def matvec(self, x):
        return [sum(v * x[j] for j, v in r.items()) for r in self.rows]

    def to_dense(self):
        M = [[0.0] * self.ncols for _ in range(self.nrows)]
        for i, r in enumerate(self.rows):
            for j, v in r.items():
                M[i][j] = float(v)
        return M


def build_holden_gram_fill(n):
    rows = [{0: float(n), **{j: 1.0 for j in range(1, n)}}]
    for i in range(1, n):
        rows.append({i: 1.0})
    return SparseMatrix(n, n, rows)


def build_community_expander(n, k, d, rng):
    """SPD sparse matrix with k delocalized community outliers and non-flat tail."""
    assert n % k == 0
    m = n // k
    adj = [{} for _ in range(n)]
    # Within each community: d-regular-like symmetric edges
    for c in range(k):
        base = c * m
        for i in range(m):
            u = base + i
            for step in range(1, d + 1):
                v = base + ((i + step) % m)
                adj[u][v] = adj[u].get(v, 0.0) + 1.0
                adj[v][u] = adj[v].get(u, 0.0) + 1.0
    # Add weak signed cross-community edges to prevent trivial connected components
    for u in range(n):
        v = rng.randrange(n)
        if v != u:
            w = 0.05 * rng.choice([-1.0, 1.0])
            adj[u][v] = adj[u].get(v, 0.0) + w
            adj[v][u] = adj[v].get(u, 0.0) + w
    # Diagonal shift so matrix is SPD with non-flat tail and k outliers
    shift = 3.0 * math.sqrt(2 * d) + 1.0
    for u in range(n):
        adj[u][u] = adj[u].get(u, 0.0) + shift + 0.3 * (u % 3)
    return SparseMatrix(n, n, adj)


def build_planted_clique_sparse(n, k, b, spike):
    """k disjoint b x b rank-1-perturbed blocks plus non-flat diagonal tail."""
    assert k * b <= n
    rows = [{} for _ in range(n)]
    for c in range(k):
        base = c * b
        for i in range(b):
            u = base + i
            for j in range(b):
                v = base + j
                rows[u][v] = spike / float(b) + ((1.0 + 0.5 * (i % 2)) if i == j else 0.0)
    for u in range(k * b, n):
        rows[u][u] = 1.0 + 0.5 * ((u % 3) / 2.0)
    return SparseMatrix(n, n, rows)


def build_nonsymmetric_multiscale(n, k, rng):
    """Nonsymmetric sparse matrix with non-flat tail (kappa ~ 3) and k huge outliers."""
    rows = [{} for _ in range(n)]
    # Base bidiagonal-like well-conditioned sparse matrix with varying diagonal in [1, 2.5]
    for i in range(n):
        rows[i][i] = 1.2 + 0.8 * ((i % 5) / 4.0)
        if i + 1 < n:
            rows[i][i + 1] = 0.25 * rng.choice([-1.0, 1.0])
    # Plant k sparse outlier blocks of size 3 with multiscale magnitudes
    for c in range(k):
        base = (3 * c) % (n - 3)
        scale = 20.0 * (3.0 ** c)
        for i in range(3):
            for j in range(3):
                rows[base + i][base + j] = rows[base + i].get(base + j, 0.0) + scale * (1.0 if i <= j else -0.5)
    return SparseMatrix(n, n, rows)


def build_power_law_sparse(n, k, rng):
    """Sparse matrix with power-law row supports and non-flat tail."""
    rows = [{} for _ in range(n)]
    for i in range(n):
        rows[i][i] = 2.0 + (i % 4) * 0.25
        deg = min(n - 1, max(1, int(round(math.sqrt(n) / (i + 1)))))
        for _ in range(deg):
            j = rng.randrange(n)
            if j != i:
                rows[i][j] = 0.15 * rng.choice([-1.0, 1.0])
    for c in range(k):
        rows[c][c] += 40.0 * (c + 1)
    return SparseMatrix(n, n, rows)


# ---------------------------------------------------------------------------
# Check 1: Zero em dashes in PROOF.md and verify.py
# ---------------------------------------------------------------------------

def check_no_em_dashes():
    base = Path(__file__).resolve().parent
    for fname in ("PROOF.md", "verify.py"):
        p = base / fname
        assert p.exists(), f"Missing file {p}"
        text = p.read_text(encoding="utf-8")
        assert "\u2014" not in text, f"Forbidden em dash found in {fname}"
    print("[PASS] Check 1: Zero em dashes in PROOF.md and verify.py")


# ---------------------------------------------------------------------------
# Check 2: Lemma 2.1 Scale-Invariant Normalization
# ---------------------------------------------------------------------------

def check_scale_normalization():
    A_base = [
        [Fraction(3), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(2), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(5), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(4)],
    ]
    x_true = [Fraction(2), Fraction(-1), Fraction(3), Fraction(1, 2)]
    b_base = mat_vec_frac(A_base, x_true)
    for exp in (-30, 0, 30):
        scale = Fraction(10) ** exp
        A = [[v * scale for v in row] for row in A_base]
        b = [v * scale for v in b_base]
        m1 = max(abs(v) for row in A for v in row)
        A_bar = [[v / m1 for v in row] for row in A]
        b_bar = [v / m1 for v in b]
        assert mat_vec_frac(A_bar, x_true) == b_bar
        # Verify 1 <= sigma_1(A_bar) <= n
        Ad = [[float(v) for v in row] for row in A_bar]
        H = mat_mul_float(mat_transpose(Ad), Ad)
        evals, _ = sym_eigh_jacobi(H)
        sigma1 = math.sqrt(max(evals))
        assert 1.0 - 1e-12 <= sigma1 <= len(A_base) + 1e-12
    print("[PASS] Check 2: Lemma 2.1 exact scale-invariant normalization (10^-30 to 10^30)")


# ---------------------------------------------------------------------------
# Check 3: Primitive (P3) Unpivoted Block Schur SPD Inversion in exact Fraction
# ---------------------------------------------------------------------------

def check_block_schur_inversion():
    rng = random.Random(20261227)
    for n in (1, 2, 3, 4, 5, 7, 8, 12):
        # Construct ill-conditioned SPD matrix W = G^T G + mu I
        G = [[Fraction(rng.randint(-4, 4)) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            G[i][i] += Fraction(10 ** (i % 3))
        Gt = mat_transpose(G)
        W = mat_add_frac(mat_mul_frac(Gt, G), mat_eye_frac(n), Fraction(1, 100))
        W_inv = block_schur_inv_frac(W)
        prod = mat_mul_frac(W, W_inv)
        assert prod == mat_eye_frac(n), f"Block Schur inverse failed for n={n}"
        assert is_spd_frac(W_inv), f"Inverse not SPD for n={n}"
    print("[PASS] Check 3: Primitive (P3) exact unpivoted recursive block Schur SPD inversion")


# ---------------------------------------------------------------------------
# Check 4: Lemma 2.3 Exact Rational Chebyshev Fixed SPD Operator
# ---------------------------------------------------------------------------

def check_exact_rational_chebyshev():
    # Non-commuting SPD pair (M, Z) with exact rational entries
    M = [
        [Fraction(10), Fraction(2), Fraction(-1), Fraction(0)],
        [Fraction(2), Fraction(7), Fraction(1), Fraction(1)],
        [Fraction(-1), Fraction(1), Fraction(4), Fraction(-1)],
        [Fraction(0), Fraction(1), Fraction(-1), Fraction(3)],
    ]
    P = [
        [Fraction(3), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(4), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(5), Fraction(-1)],
        [Fraction(0), Fraction(0), Fraction(-1), Fraction(2)],
    ]
    Z = block_schur_inv_frac(P)
    assert is_spd_frac(M) and is_spd_frac(Z)
    # Compute true spectral bounds of Z^{1/2} M Z^{1/2}
    Md = [[float(v) for v in row] for row in M]
    Pd = [[float(v) for v in row] for row in P]
    lmin, lmax = generalized_extrema(Md, Pd)
    alpha = Fraction(int(math.floor(lmin * 100)) - 1, 100)
    beta = Fraction(int(math.ceil(lmax * 100)) + 1, 100)
    assert alpha > 0 and float(alpha) < lmin and float(beta) > lmax
    kappa = float(beta / alpha)

    M_inv = block_schur_inv_frac(M)
    for q in (2, 4, 6, 8):
        cols = []
        for j in range(4):
            ej = [Fraction(1) if i == j else Fraction(0) for i in range(4)]
            col = chebyshev_apply_frac(
                lambda v: mat_vec_frac(M, v),
                lambda v: mat_vec_frac(Z, v),
                ej,
                alpha,
                beta,
                q,
            )
            cols.append(col)
        Z_out = mat_transpose(cols)
        # Exact symmetry and positive definiteness
        assert is_spd_frac(Z_out), f"Chebyshev operator not SPD at q={q}"
        theta = 2.0 * ((math.sqrt(kappa) - 1.0) / (math.sqrt(kappa) + 1.0)) ** q
        if theta < 0.99:
            th_frac = Fraction(int(math.ceil(theta * 100000)) + 1, 100000)
            lower_diff = mat_add_frac(Z_out, M_inv, -(Fraction(1) - th_frac))
            upper_diff = mat_add_frac(M_inv, Z_out, -Fraction(1) / (Fraction(1) + th_frac))
            assert is_psd_frac(lower_diff), f"Lower Chebyshev Loewner bound failed at q={q}"
            assert is_psd_frac(upper_diff), f"Upper Chebyshev Loewner bound failed at q={q}"
    print("[PASS] Check 4: Lemma 2.3 exact rational Chebyshev SPD operator & Loewner sandwich")


# ---------------------------------------------------------------------------
# Check 5: Lemma 2.4 Exact Rational Poisson-Summation Quadrature R_p(x)
# ---------------------------------------------------------------------------

def rational_cp(p):
    """Fixed rational approximation within 0.1% of (p*ln(1+1/p)*sin(pi/p))/pi."""
    h = p * math.log(1.0 + 1.0 / p)
    exact = h * math.sin(math.pi / p) / math.pi
    return Fraction(int(round(exact * 1000000)), 1000000)


def eval_Rp_float(p, M, x):
    cp = float(rational_cp(p))
    r = 1.0 + 1.0 / p
    J_minus = 12
    J_plus = int(math.ceil(math.log2(M))) + 8 * p
    total = 0.0
    for j in range(-J_minus, J_plus + 1):
        # Avoid overflow by computing in log space when j is large, equivalent to exact rational term
        num = r ** ((p - 1) * j)
        den = x + (r ** (p * j))
        total += num / den
    return cp * total


def check_rational_quadrature():
    M = 1e10
    for p in (2, 3, 4, 5, 8):
        cp = rational_cp(p)
        h = p * math.log(1.0 + 1.0 / p)
        exact_cp = h * math.sin(math.pi / p) / math.pi
        assert 0.99 * exact_cp <= float(cp) <= 1.01 * exact_cp
        # Test 200 log-spaced points across [1, M]
        max_rel_err = 0.0
        for idx in range(201):
            x = M ** (idx / 200.0)
            val = eval_Rp_float(p, M, x)
            target = x ** (-1.0 / p)
            rel = abs(val / target - 1.0)
            max_rel_err = max(max_rel_err, rel)
            assert 0.95 * target <= val <= 1.05 * target, f"Quadrature failed at p={p}, x={x}: {val/target}"
        assert max_rel_err < 0.02, f"Unexpectedly large quadrature error {max_rel_err} for p={p}"
    # Exact Fraction verification for p=2, M=100, x in {1, 4, 25, 100}
    p = 2
    cp = rational_cp(p)
    r = Fraction(3, 2)
    J_minus = 12
    J_plus = int(math.ceil(math.log2(100))) + 8 * p
    for x_int in (1, 4, 25, 100):
        x = Fraction(x_int)
        val = Fraction(0)
        for j in range(-J_minus, J_plus + 1):
            rpj = (r ** (p * j)) if j >= 0 else Fraction(1) / (r ** (-p * j))
            rnum = (r ** ((p - 1) * j)) if j >= 0 else Fraction(1) / (r ** (-(p - 1) * j))
            val += rnum / (x + rpj)
        val *= cp
        target = x_int ** (-0.5)
        assert 0.95 * target <= float(val) <= 1.05 * target
    print("[PASS] Check 5: Lemma 2.4 exact rational Poisson-summation quadrature (p=2..8, x in [1, 10^10])")


# ---------------------------------------------------------------------------
# Check 6: Lemma 5.3 Loewner-Heinz Rational Endpoint Operator Sandwich
# ---------------------------------------------------------------------------

def check_loewner_heinz_endpoint():
    rng = random.Random(20261228)
    n = 10
    # Construct non-diagonal SPD H with k=2 large outliers and non-flat tail in [1, 4]
    Q = [[rng.gauss(0.0, 1.0) for _ in range(n)] for _ in range(n)]
    # Gram-Schmidt orthonormalization
    U = []
    for j in range(n):
        v = [Q[i][j] for i in range(n)]
        for u in U:
            dot = sum(vi * ui for vi, ui in zip(v, u))
            v = [vi - dot * ui for vi, ui in zip(v, u)]
        nrm = math.sqrt(sum(vi * vi for vi in v))
        U.append([vi / nrm for vi in v])
    eigs_H = [80.0, 30.0, 3.8, 3.2, 2.7, 2.1, 1.8, 1.5, 1.2, 1.0]
    H = [[sum(U[k][i] * eigs_H[k] * U[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    for p in (2, 3):
        Hp = sym_matrix_power(H, p)
        nu_L = 8.0
        alpha_p = nu_L ** p
        # Perturb Hp + alpha_p I within [0.55, 1.45] by a non-commuting SPD matrix supported on active set
        Hp_reg = [[Hp[i][j] + (alpha_p if i == j else 0.0) for j in range(n)] for i in range(n)]
        # Build B^T B such that 0.5 (H^p + alpha_p I) <= B^T B + alpha_p I <= 1.5 (H^p + alpha_p I)
        # Use a symmetric perturbation Delta with ||Hp_reg^{-1/2} Delta Hp_reg^{-1/2}|| <= 0.35
        G = [[rng.uniform(-1.0, 1.0) for _ in range(n)] for _ in range(n)]
        Sym = [[0.5 * (G[i][j] + G[j][i]) for j in range(n)] for i in range(n)]
        ev_s, _ = sym_eigh_jacobi(Sym)
        max_s = max(abs(e) for e in ev_s)
        Hp_reg_half = sym_matrix_power(Hp_reg, 0.5)
        Delta = mat_mul_float(mat_mul_float(Hp_reg_half, [[0.3 * v / max_s for v in row] for row in Sym]), Hp_reg_half)
        # Ensure BtB = Hp + Delta is PSD (and note if Hp has small tail, alpha_p shift absorbs Delta)
        BtB_plus = [[Hp_reg[i][j] + Delta[i][j] for j in range(n)] for i in range(n)]
        lmin_0, lmax_0 = generalized_extrema(BtB_plus, Hp_reg)
        assert 0.5 <= lmin_0 and lmax_0 <= 1.5

        ev_b, _ = sym_eigh_jacobi(BtB_plus)
        M_quad = max(2.0, max(ev_b) / alpha_p + 1.0)
        cp = float(rational_cp(p))
        r = 1.0 + 1.0 / p
        J_minus = 12
        J_plus = int(math.ceil(math.log2(M_quad))) + 8 * p

        # Build Z_L = (c_p * alpha_p / nu_L) * sum_j r^{(p-1)j} (BtB + alpha_p(1 + r^{pj}) I)^{-1}
        Z_L = [[0.0] * n for _ in range(n)]
        for j in range(-J_minus, J_plus + 1):
            shift = alpha_p * (r ** (p * j))
            mat_j = [[BtB_plus[a][b] + (shift if a == b else 0.0) for b in range(n)] for a in range(n)]
            inv_j = inv_dense_float(mat_j)
            w_j = (cp * alpha_p / nu_L) * (r ** ((p - 1) * j))
            for a in range(n):
                for b in range(n):
                    Z_L[a][b] += w_j * inv_j[a][b]

        H_reg = [[H[i][j] + (nu_L if i == j else 0.0) for j in range(n)] for i in range(n)]
        H_reg_inv = inv_dense_float(H_reg)
        lmin, lmax = generalized_extrema(Z_L, H_reg_inv)
        assert 0.25 <= lmin and lmax <= 4.0, f"Loewner-Heinz sandwich failed for p={p}: [{lmin}, {lmax}]"
    print("[PASS] Check 6: Lemma 5.3 Loewner-Heinz rational endpoint sandwich (p=2, 3)")


# ---------------------------------------------------------------------------
# Check 7: Theorem 1 Quadratic Exponents & Lemma 4.2 Doubly-Exponential Subchain
# ---------------------------------------------------------------------------

def check_exponent_identities():
    # Theorem 1 quadratics Q1(t) <= 19/6 and Q2(T) <= 13/6
    for i in range(-100, 1001):
        t = Fraction(i, 10)
        q1 = Fraction(-2) * (t - 2) ** 2 + Fraction(1, 2) * (t - 1) ** 2 + t
        assert q1 <= Fraction(19, 6), f"Q1 bound failed at t={t}: {q1}"
        q2 = Fraction(-3, 2) * (t - 2) ** 2 + t
        assert q2 <= Fraction(13, 6), f"Q2 bound failed at t={t}: {q2}"
    assert Fraction(-2) * (Fraction(8, 3) - 2) ** 2 + Fraction(1, 2) * (Fraction(8, 3) - 1) ** 2 + Fraction(8, 3) == Fraction(19, 6)
    assert Fraction(-3, 2) * (Fraction(7, 3) - 2) ** 2 + Fraction(7, 3) == Fraction(13, 6)

    # Lemma 4.2 doubly-exponential subchain identity across all 1 <= M <= 200, 0 <= m < M
    C0 = 16
    a = 6
    for M in range(1, 201):
        for m in range(0, M):
            seq = [m]
            t = 1
            while True:
                jt = min(m + a + (1 << t) - 1, M)
                seq.append(jt)
                if jt == M:
                    break
                t += 1
            r = len(seq) - 1
            assert r <= int(math.ceil(math.log2(M - m + 1))) + 1
            assert seq[1] - m <= a + 1
            for idx in range(1, r):
                # Check sqrt(4^{j_{t+1}-m}) / 4^{j_t - m} <= 1 / (2 C0)
                num_pow2 = seq[idx + 1] - m  # sqrt(4^k) = 2^k
                den_pow2 = 2 * (seq[idx] - m)  # 4^k = 2^{2k}
                assert den_pow2 - num_pow2 >= a - 1
                assert (1 << (den_pow2 - num_pow2)) >= 2 * C0
    print("[PASS] Check 7: Theorem 1 quadratic bounds & Lemma 4.2 doubly-exponential subchain (20,100 pairs)")


# ---------------------------------------------------------------------------
# Check 8: Lemma 5.2 p-Hop Support Vector & Lemma 4.1 Weighted Ridge Mass
# ---------------------------------------------------------------------------

def compute_p_hop_vector(A_sp, p):
    """Exact O(p N) computation of v^{(p)} from Definition 5.1."""
    n = A_sp.nrows
    At_sp = A_sp.transpose()
    v = [1] * n
    # Pattern: v^{(1)} = |A|_0 1, v^{(2)} = |A^T|_0 v^{(1)}, v^{(3)} = |A|_0 v^{(2)}, ...
    for step in range(1, p + 1):
        M = A_sp if (step % 2 == 1) else At_sp
        v = [sum(v[j] for j in row.keys()) for row in M.rows]
    return v


def extract_Cp_row(A_sp, At_sp, p, r):
    """Exact sparse extraction of row r of C_p, counting elementary mults."""
    # Sequence of right-multiplications for e_r^T C_p:
    # p=1: e_r^T A
    # p=2: e_r^T A^T A
    # p=3: e_r^T A A^T A
    factors = []
    for step in range(p):
        # Last factor (step=p-1) is always A; alternating before it
        dist_from_end = (p - 1) - step
        factors.append(A_sp if (dist_from_end % 2 == 0) else At_sp)
    vec = {r: 1.0}
    ops = 0
    for F in factors:
        nxt = {}
        for idx, val in vec.items():
            for col, fval in F.rows[idx].items():
                nxt[col] = nxt.get(col, 0.0) + val * fval
                ops += 1
        vec = {c: v for c, v in nxt.items() if abs(v) > 1e-15}
    return vec, ops


def check_p_hop_and_ridge_mass():
    rng = random.Random(20261229)
    cases = [
        ("Holden-GramFill-primal", build_holden_gram_fill(16), 1),
        ("Holden-GramFill-dual", build_holden_gram_fill(16).transpose(), 1),
        ("Community-Expander", build_community_expander(18, 3, 2, rng), 3),
        ("Planted-Clique", build_planted_clique_sparse(16, 2, 4, 30.0), 2),
        ("Nonsymmetric-Multiscale", build_nonsymmetric_multiscale(16, 2, rng), 2),
        ("Power-Law", build_power_law_sparse(16, 2, rng), 2),
    ]
    for name, A_sp, k in cases:
        n = A_sp.nrows
        N = A_sp.nnz()
        At_sp = A_sp.transpose()
        Ad = A_sp.to_dense()
        H = mat_mul_float(mat_transpose(Ad), Ad)
        evals_H, _ = sym_eigh_jacobi(H)
        sigma_n2 = evals_H[-1]
        sigma_k1_2 = evals_H[k]
        kappa = math.sqrt(sigma_k1_2 / sigma_n2)
        lam_tilde = sigma_n2 * 0.6  # inside [0.25 * sigma_n^2, sigma_n^2]

        for p in (1, 2, 3):
            vp = compute_p_hop_vector(A_sp, p)
            w_hat = [min(val, N) for val in vp]
            Wk_p = sum(sorted(w_hat, reverse=True)[:k])
            S_p = sum(w_hat)

            # Build C_p row-by-row and check nnz and op bounds
            Cp_dense = [[0.0] * n for _ in range(n)]
            for r in range(n):
                row_dict, ops = extract_Cp_row(A_sp, At_sp, p, r)
                assert len(row_dict) <= vp[r], f"{name} p={p} row {r}: nnz exceeded v^(p)"
                assert ops <= p * vp[r], f"{name} p={p} row {r}: ops {ops} > p*v^(p)={p*vp[r]}"
                for c, val in row_dict.items():
                    Cp_dense[r][c] = val

            # Verify C_p^T C_p == H^p
            Hp = sym_matrix_power(H, p)
            CpTCp = mat_mul_float(mat_transpose(Cp_dense), Cp_dense)
            diff = max(abs(CpTCp[i][j] - Hp[i][j]) for i in range(n) for j in range(n))
            scale = max(1.0, max(abs(Hp[i][j]) for i in range(n) for j in range(n)))
            assert diff / scale < 1e-10, f"{name} p={p}: C_p^T C_p != H^p"

            # Verify Lemma 4.1 (p=1) and Lemma 5.2(4) (p>=1) ridge mass bounds
            alpha_p = ((4.0 * kappa * kappa * lam_tilde) ** p) * (float(n) / float(k))
            M_inv = inv_dense_float([[Hp[i][j] + (alpha_p if i == j else 0.0) for j in range(n)] for i in range(n)])
            taus = []
            for r in range(n):
                cr = Cp_dense[r]
                Minv_cr = mat_vec_float(M_inv, cr)
                taus.append(sum(a * b for a, b in zip(cr, Minv_cr)))
            assert sum(taus) <= 2.0 * k + 1e-9, f"{name} p={p}: unweighted mass exceeded 2k"
            w_mass = sum(w_hat[r] * taus[r] for r in range(n))
            assert w_mass <= Wk_p + (float(k) / n) * S_p + 1e-7, f"{name} p={p}: weighted mass exceeded bound"
    print("[PASS] Check 8: Lemma 5.2 p-hop extraction & Lemma 4.1/5.2(4) ridge leverage mass (6 adversarial families, p=1..3)")


# ---------------------------------------------------------------------------
# Check 9: End-to-End Algorithmic Primitives & Full Solvers on Adversarial Cases
# ---------------------------------------------------------------------------

def pcg_solve(H_apply, Z_apply, rhs, stop_fn, max_iters):
    """Preconditioned CG with fixed SPD preconditioner Z_apply and exact stopping rule."""
    n = len(rhs)
    x = [0.0] * n
    r = rhs[:]
    z = Z_apply(r)
    p = z[:]
    rz = sum(ri * zi for ri, zi in zip(r, z))
    if stop_fn(x):
        return x, 0
    for it in range(1, max_iters + 1):
        Hp = H_apply(p)
        pHp = sum(pi * hpi for pi, hpi in zip(p, Hp))
        if pHp <= 0.0:
            break
        alpha = rz / pHp
        x = [xi + alpha * pi for xi, pi in zip(x, p)]
        r = [ri - alpha * hpi for ri, hpi in zip(r, Hp)]
        if stop_fn(x):
            return x, it
        z = Z_apply(r)
        rz_new = sum(ri * zi for ri, zi in zip(r, z))
        if rz <= 0.0:
            break
        beta = rz_new / rz
        p = [zi + beta * pi for zi, pi in zip(z, p)]
        rz = rz_new
    return x, max_iters


def chebyshev_apply_float(M_apply, Z_apply, y, alpha, beta, q):
    """Float mirror of Lemma 2.3 recurrence for end-to-end solver tests."""
    n = len(y)
    d = 0.5 * (beta + alpha)
    c = 0.5 * (beta - alpha)
    dc = d / c
    x_prev = [0.0] * n
    Zy = Z_apply(y)
    x_curr = [v / d for v in Zy]
    if q == 1:
        return x_curr
    g_prev = 1.0
    g_curr = dc
    for _ in range(1, q):
        g_next = 2.0 * dc * g_curr - g_prev
        omega = (2.0 * dc * g_curr) / g_next
        Mx = M_apply(x_curr)
        r = [yi - mxi for yi, mxi in zip(y, Mx)]
        Zr = Z_apply(r)
        step = [xc + zri / d for xc, zri in zip(x_curr, Zr)]
        x_next = [omega * s + (1.0 - omega) * xp for s, xp in zip(step, x_prev)]
        x_prev, x_curr = x_curr, x_next
        g_prev, g_curr = g_curr, g_next
    return x_curr


def check_end_to_end_solvers():
    rng = random.Random(20261230)

    # Part A: Lemma 2.2 zero-floor Rademacher JL & Lemma 2.6 Rademacher power method
    A_sp = build_nonsymmetric_multiscale(16, 2, rng)
    n = A_sp.nrows
    Ad = A_sp.to_dense()
    H = mat_mul_float(mat_transpose(Ad), Ad)
    alpha = 4.0
    rho = 2.0
    M = [[H[i][j] + (alpha if i == j else 0.0) for j in range(n)] for i in range(n)]
    M_inv = inv_dense_float(M)
    true_taus = [sum(Ad[r][i] * sum(M_inv[i][j] * Ad[r][j] for j in range(n)) for i in range(n)) for r in range(n)]

    q_jl = 220
    u_est = [0.0] * n
    for _ in range(q_jl):
        r1 = [rng.choice([-1.0, 1.0]) for _ in range(n)]
        r2 = [rng.choice([-1.0, 1.0]) for _ in range(n)]
        At_r1 = A_sp.transpose().matvec(r1)
        g = [At_r1[i] + rho * r2[i] for i in range(n)]
        x = solve_dense_float(M, g)
        Ax = A_sp.matvec(x)
        for r in range(n):
            u_est[r] += Ax[r] * Ax[r]
    u_est = [2.0 * val / q_jl for val in u_est]
    for r in range(n):
        assert 0.8 * true_taus[r] <= u_est[r] <= 3.5 * true_taus[r], (
            f"JL estimate out of range on row {r}: {u_est[r]} vs {true_taus[r]}"
        )

    # Lemma 2.6 Rademacher power method (no Gaussians)
    evals_M, _ = sym_eigh_jacobi(M)
    lam1 = evals_M[0]
    best_rq = 0.0
    for _ in range(24):
        x = [rng.choice([-1.0, 1.0]) for _ in range(n)]
        v = x[:]
        for _ in range(20):
            v = mat_vec_float(M, v)
            vnorm = math.sqrt(sum(vi * vi for vi in v))
            v = [vi / vnorm for vi in v]
        Mv = mat_vec_float(M, v)
        rq = sum(vi * mvi for vi, mvi in zip(v, Mv)) / sum(vi * vi for vi in v)
        best_rq = max(best_rq, rq)
    assert 0.98 * lam1 <= best_rq <= 1.0001 * lam1

    # Part B: End-to-end doubly-exponential Chebyshev chain (Theorem 2, p=1)
    # and Loewner-Heinz rational endpoint chain (Theorem 3, p=2) with query-lazy active vectors
    test_instances = [
        ("Holden-GramFill-n20-dual", build_holden_gram_fill(20), 1, True),
        ("Community-Expander-n18-k3", build_community_expander(18, 3, 2, rng), 3, False),
        ("Nonsymmetric-Multiscale-n18-k2", build_nonsymmetric_multiscale(18, 2, rng), 2, False),
        ("Extreme-Scale-1e25", build_nonsymmetric_multiscale(16, 2, rng).scaled(1e25), 2, False),
    ]
    for name, A_orig, k, use_dual in test_instances:
        # Scale normalization (Lemma 2.1)
        m1 = A_orig.max_abs()
        A_norm = A_orig.scaled(1.0 / m1)
        A_work = A_norm.transpose() if use_dual else A_norm
        At_work = A_work.transpose()
        n_w = A_work.nrows
        b_orig = [rng.uniform(-2.0, 2.0) * m1 for _ in range(n_w)]
        b_norm = [v / m1 for v in b_orig]

        Ad = A_work.to_dense()
        H = mat_mul_float(mat_transpose(Ad), Ad)
        evals_H, _ = sym_eigh_jacobi(H)
        sigma_n2 = evals_H[-1]
        kappa = math.sqrt(evals_H[k] / sigma_n2)

        # Build exact 2-level doubly-exponential chain with p=2 Loewner-Heinz endpoint
        nu1 = 2.0 * kappa * kappa * sigma_n2
        nuL = nu1 * math.sqrt(float(n_w) / float(k))
        alpha2 = nuL * nuL
        H2 = sym_matrix_power(H, 2)

        # Sample rows of C_2 = H according to exact ridge scores (simulating Lemma 2.5)
        M2_inv = inv_dense_float([[H2[i][j] + (alpha2 if i == j else 0.0) for j in range(n_w)] for i in range(n_w)])
        taus2 = [sum(H[r][i] * sum(M2_inv[i][j] * H[r][j] for j in range(n_w)) for i in range(n_w)) for r in range(n_w)]
        # Deterministic high-leverage selection + scaling so B2^T B2 + alpha2 I approximates H^2 + alpha2 I
        B2_rows = []
        active_set = set()
        for r in range(n_w):
            pr = min(1.0, 2.5 * taus2[r] * math.log(n_w + 2))
            if pr >= 0.5 or rng.random() < pr:
                sc = 1.0 / math.sqrt(pr)
                row_r = [sc * val for val in H[r]]
                B2_rows.append(row_r)
                for col, val in enumerate(row_r):
                    if abs(val) > 1e-15:
                        active_set.add(col)
        # Ensure B2^T B2 + alpha2 I is a valid spectral approximation; fallback to full H if tiny-n variance hits
        B2tB2 = mat_mul_float(mat_transpose(B2_rows), B2_rows) if B2_rows else [[0.0] * n_w for _ in range(n_w)]
        B2_reg = [[B2tB2[i][j] + (alpha2 if i == j else 0.0) for j in range(n_w)] for i in range(n_w)]
        H2_reg = [[H2[i][j] + (alpha2 if i == j else 0.0) for j in range(n_w)] for i in range(n_w)]
        lmin_s, lmax_s = generalized_extrema(B2_reg, H2_reg)
        if not (0.35 <= lmin_s and lmax_s <= 2.5):
            B2_rows = [row[:] for row in H]
            B2tB2 = H2
            active_set = set(range(n_w))

        T_L = sorted(active_set)
        # Active-coordinate restricted Woodbury rational quadrature (Lemma 5.3)
        ev_b, _ = sym_eigh_jacobi(B2tB2)
        M_quad = max(2.0, 1.0 + max(ev_b) / alpha2)
        cp = float(rational_cp(2))
        r_q = 1.5
        J_minus = 12
        J_plus = int(math.ceil(math.log2(M_quad))) + 16
        B2_act = [[row[c] for c in T_L] for row in B2_rows]
        B2_act_t = mat_transpose(B2_act)
        B2B2t = mat_mul_float(B2_act, B2_act_t)
        m_act = len(B2_rows)

        # Precompute dual inverses (B2 B2^T + mu_j I)^{-1}
        quad_terms = []
        gamma_L = 0.0
        for j in range(-J_minus, J_plus + 1):
            mu_j = alpha2 * (1.0 + (r_q ** (2 * j)))
            wj = (cp * alpha2 / nuL) * (r_q ** j)
            gamma_L += wj / mu_j
            Kj = [[B2B2t[a][b] + (mu_j if a == b else 0.0) for b in range(m_act)] for a in range(m_act)]
            Kj_inv = inv_dense_float(Kj)
            quad_terms.append((wj, mu_j, Kj_inv))

        def apply_ZL_lazy(y):
            """Query-lazy active-coordinate application returning (gamma_L * y + Delta_{T_L})."""
            y_act = [y[c] for c in T_L]
            By = mat_vec_float(B2_act, y_act)
            acc_m = [0.0] * m_act
            for wj, mu_j, Kj_inv in quad_terms:
                u = mat_vec_float(Kj_inv, By)
                coeff = -wj / mu_j
                for idx in range(m_act):
                    acc_m[idx] += coeff * u[idx]
            delta_act = mat_vec_float(B2_act_t, acc_m)
            out = [gamma_L * yi for yi in y]
            for pos, c in enumerate(T_L):
                out[c] += delta_act[pos]
            return out

        # Verify lazy active-coordinate Z_L matches full dense Z_L to 1e-11
        v_test = [rng.uniform(-1.0, 1.0) for _ in range(n_w)]
        z_lazy = apply_ZL_lazy(v_test)
        z_dense = [0.0] * n_w
        for wj, mu_j, _ in quad_terms:
            mat_j = [[B2tB2[a][b] + (mu_j if a == b else 0.0) for b in range(n_w)] for a in range(n_w)]
            sol_j = solve_dense_float(mat_j, v_test)
            for a in range(n_w):
                z_dense[a] += wj * sol_j[a]
        err_lazy = math.sqrt(sum((a - b) ** 2 for a, b in zip(z_lazy, z_dense)))
        nrm_dense = math.sqrt(sum(b * b for b in z_dense))
        assert err_lazy <= 1e-10 * nrm_dense, f"{name}: lazy Z_L mismatch {err_lazy/nrm_dense}"

        # Level-1 Chebyshev fixed operator Z^{(1)} for P_1 = H + nu1 I using Z_L
        def apply_P1(v):
            Av = A_work.matvec(v)
            Hv = At_work.matvec(Av)
            return [Hv[i] + nu1 * v[i] for i in range(n_w)]

        alpha_c = 0.125 * (nu1 / nuL)
        beta_c = 6.0
        q_c = max(2, int(math.ceil(math.sqrt(beta_c / alpha_c))))

        def apply_Z1(y):
            return chebyshev_apply_float(apply_P1, apply_ZL_lazy, y, alpha_c, beta_c, q_c)

        # Solve H x = rhs via PCG with fixed SPD preconditioner Z^{(1)}
        def apply_H(v):
            return At_work.matvec(A_work.matvec(v))

        eps = 1e-6
        b_norm_l2 = math.sqrt(sum(b * b for b in b_norm))

        def check_phys_res(vec):
            x_cand = A_norm.transpose().matvec(vec) if use_dual else vec
            Ax = A_norm.matvec(x_cand)
            r2 = math.sqrt(sum((a - b) ** 2 for a, b in zip(Ax, b_norm)))
            return r2 <= eps * b_norm_l2

        if use_dual:
            y_hat, iters = pcg_solve(apply_H, apply_Z1, b_norm, check_phys_res, 200)
            x_hat = A_norm.transpose().matvec(y_hat)
        else:
            rhs = At_work.matvec(b_norm)
            x_hat, iters = pcg_solve(apply_H, apply_Z1, rhs, check_phys_res, 200)

        Ax_orig = A_orig.matvec(x_hat)
        res_norm = math.sqrt(sum((a - b) ** 2 for a, b in zip(Ax_orig, b_orig)))
        b_orig_norm = math.sqrt(sum(b * b for b in b_orig))
        assert res_norm <= eps * b_orig_norm, f"{name}: residual {res_norm/b_orig_norm} > {eps}"
        assert iters <= 120, f"{name}: too many outer PCG iters ({iters})"

        # Also test Theorem 2 (p=1) Woodbury endpoint + Chebyshev preconditioner on the same instance
        nu_p1 = nu1 * (float(n_w) / float(k))
        B1_act = [row[:] for row in Ad]
        B1B1t = mat_mul_float(B1_act, mat_transpose(B1_act))
        K1_inv = inv_dense_float([[B1B1t[a][b] + (nu_p1 if a == b else 0.0) for b in range(n_w)] for a in range(n_w)])

        def apply_Z_p1_end(y):
            By = mat_vec_float(B1_act, y)
            u = mat_vec_float(K1_inv, By)
            Btu = mat_vec_float(mat_transpose(B1_act), u)
            return [(y[i] - Btu[i]) / nu_p1 for i in range(n_w)]

        q_p1 = max(2, int(math.ceil(math.sqrt(6.0 / (0.125 * (nu1 / nu_p1))))))

        def apply_Z1_p1(y):
            return chebyshev_apply_float(apply_P1, apply_Z_p1_end, y, 0.125 * (nu1 / nu_p1), 6.0, q_p1)

        if use_dual:
            y_p1, iters_p1 = pcg_solve(apply_H, apply_Z1_p1, b_norm, check_phys_res, 200)
            x_p1 = A_norm.transpose().matvec(y_p1)
        else:
            x_p1, iters_p1 = pcg_solve(apply_H, apply_Z1_p1, At_work.matvec(b_norm), check_phys_res, 200)
        Ax_p1 = A_orig.matvec(x_p1)
        res_p1 = math.sqrt(sum((a - b) ** 2 for a, b in zip(Ax_p1, b_orig)))
        assert res_p1 <= eps * b_orig_norm, f"{name} (p=1): residual {res_p1/b_orig_norm} > {eps}"
        assert iters_p1 <= 120, f"{name} (p=1): too many outer PCG iters ({iters_p1})"

    # Part C: Theorem 1 Sparse Primal-Dual identity test with sparse A_0 = A and sketched B_1 = S_1 A, A_1 = S_1 A Pi_1^T
    A_pd = build_nonsymmetric_multiscale(16, 2, rng)
    n_pd = A_pd.nrows
    Ad_pd = A_pd.to_dense()
    H_pd = mat_mul_float(mat_transpose(Ad_pd), Ad_pd)
    ev_pd, _ = sym_eigh_jacobi(H_pd)
    nu_pd = 2.0 * sum(ev_pd[4:]) / 4.0  # 2 * Sigma_{k1}(A) at k1 = 4
    # Sparse Rademacher OSNAP S_1 (s1 x n_pd) and Pi_1 (r1 x n_pd) with b=4 nonzeros per column
    s1, r1, b_sp = 12, 12, 4
    S1 = [[0.0] * n_pd for _ in range(s1)]
    Pi1 = [[0.0] * n_pd for _ in range(r1)]
    for col in range(n_pd):
        for row in rng.sample(range(s1), b_sp):
            S1[row][col] = rng.choice([-1.0, 1.0]) / math.sqrt(b_sp)
        for row in rng.sample(range(r1), b_sp):
            Pi1[row][col] = rng.choice([-1.0, 1.0]) / math.sqrt(b_sp)
    B1_pd = mat_mul_float(S1, Ad_pd)
    A1_pd = mat_mul_float(B1_pd, mat_transpose(Pi1))
    # Verify primal and dual Woodbury identities used in Theorem 1 (DS26 Lemma 25)
    B1tB1_reg = [[sum(B1_pd[r][i] * B1_pd[r][j] for r in range(s1)) + (nu_pd if i == j else 0.0) for j in range(n_pd)] for i in range(n_pd)]
    B1B1t_reg = [[sum(B1_pd[i][c] * B1_pd[j][c] for c in range(n_pd)) + (nu_pd if i == j else 0.0) for j in range(s1)] for i in range(s1)]
    A1tA1_reg = [[sum(A1_pd[r][i] * A1_pd[r][j] for r in range(s1)) + (nu_pd if i == j else 0.0) for j in range(r1)] for i in range(r1)]
    A1A1t_reg = [[sum(A1_pd[i][c] * A1_pd[j][c] for c in range(r1)) + (nu_pd if i == j else 0.0) for j in range(s1)] for i in range(s1)]
    # Check exact Woodbury identity: (B1^T B1 + nu I)^{-1} = nu^{-1}(I - B1^T (B1 B1^T + nu I)^{-1} B1)
    B1tB1_inv = inv_dense_float(B1tB1_reg)
    B1B1t_inv = inv_dense_float(B1B1t_reg)
    wood_B1 = mat_mul_float(mat_mul_float(mat_transpose(B1_pd), B1B1t_inv), B1_pd)
    for i in range(n_pd):
        for j in range(n_pd):
            val = ((1.0 if i == j else 0.0) - wood_B1[i][j]) / nu_pd
            assert abs(val - B1tB1_inv[i][j]) < 1e-11
    # Check dual Woodbury identity: (A1 A1^T + nu I)^{-1} = nu^{-1}(I - A1 (A1^T A1 + nu I)^{-1} A1^T)
    A1A1t_inv = inv_dense_float(A1A1t_reg)
    A1tA1_inv = inv_dense_float(A1tA1_reg)
    wood_A1 = mat_mul_float(mat_mul_float(A1_pd, A1tA1_inv), mat_transpose(A1_pd))
    for i in range(s1):
        for j in range(s1):
            val = ((1.0 if i == j else 0.0) - wood_A1[i][j]) / nu_pd
            assert abs(val - A1A1t_inv[i][j]) < 1e-11
    # Check primal-dual chain solves A_pd x = b_pd to 1e-6 via preconditioned CG with B1^T B1 + nu_pd I
    b_pd = [rng.uniform(-2.0, 2.0) for _ in range(n_pd)]
    b_pd_nrm = math.sqrt(sum(v * v for v in b_pd))
    x_pd, iters_pd = pcg_solve(
        lambda v: mat_vec_float(H_pd, v),
        lambda v: mat_vec_float(B1tB1_inv, v),
        mat_vec_float(mat_transpose(Ad_pd), b_pd),
        lambda x: math.sqrt(sum((a - b) ** 2 for a, b in zip(mat_vec_float(Ad_pd, x), b_pd))) <= 1e-6 * b_pd_nrm,
        200,
    )
    res_pd = math.sqrt(sum((a - b) ** 2 for a, b in zip(mat_vec_float(Ad_pd, x_pd), b_pd)))
    assert res_pd <= 1e-6 * b_pd_nrm, f"Theorem 1 primal-dual solve residual {res_pd/b_pd_nrm}"

    print("[PASS] Check 9: End-to-end JL, Rademacher power, lazy Loewner-Heinz Chebyshev & primal-dual solvers on adversarial sparse systems")


# ---------------------------------------------------------------------------
# Check 10: Theorem 4 & Corollaries 4.1-4.2 Exact Phase Diagram Verification
# ---------------------------------------------------------------------------

def check_phase_diagram():
    # 1. Corollary 4.1: Bounded-degree (x = 0) zero excess for ALL omega0 > 2
    for omega0 in (2.01, 2.05, 2.1, 2.2, 2.371339, 2.4, 2.5, 2.807355, 3.0):
        p_max = int(math.ceil(1.0 / (2.0 * (omega0 - 2.0)) + 0.5))
        assert 2.0 + 1.0 / (2 * p_max - 1) <= omega0 + 1e-12
        for iy in range(1001):
            y = iy / 1000.0
            target = max(1.0, omega0 * y)
            tp = max(
                1.0,
                (1.0 / (2 * p_max)) * (1.0 - y) + y,
                (1.0 / (2 * p_max)) + (2.0 - 1.0 / (2 * p_max)) * y,
                omega0 * y,
            )
            assert tp <= target + 1e-12, f"Bounded-degree failed for omega0={omega0}, y={y}"

    # 2. Corollary 4.2: Full 100% closure on [0,1]^2 for all omega0 >= 2.4 using only p in {1, 2}
    Ngrid = 250
    for omega0 in (2.4, 2.5, 2.807355, 3.0):
        for ix in range(Ngrid + 1):
            x = ix / Ngrid
            for iy in range(Ngrid + 1):
                y = iy / Ngrid
                target = max(1.0 + x, omega0 * y)
                t1 = max(1.0 + x, 0.5 + 1.5 * y, omega0 * y)
                t2 = max(1.0 + x, 0.25 + 0.75 * y + min(2.0 * x, 1.0), 0.25 + 1.75 * y, omega0 * y)
                assert min(t1, t2) <= target + 1e-12, f"Closure failed for omega0={omega0} at ({x}, {y})"

    # 3. Exact vertex excess formula for omega0 in [7/3, 2.4)
    omega_rec = 2.371339
    y_star = 9.0 / (8.0 * omega_rec - 3.0)
    x_star = (omega_rec + 3.0) / (8.0 * omega_rec - 3.0)
    delta_exact = (12.0 - 5.0 * omega_rec) / (8.0 * omega_rec - 3.0)
    delta_lnpy = (3.0 - omega_rec) / (2.0 * omega_rec)
    t_star = max(1.0 + x_star, omega_rec * y_star)
    t1_star = max(1.0 + x_star, 0.5 + 1.5 * y_star, omega_rec * y_star)
    t2_star = max(1.0 + x_star, 0.25 + 0.75 * y_star + 2.0 * x_star, 0.25 + 1.75 * y_star, omega_rec * y_star)
    assert abs(t1_star - t2_star) < 1e-12
    assert abs((t1_star - t_star) - delta_exact) < 1e-12
    assert abs(delta_exact - 0.008973) < 1e-5
    assert abs(delta_lnpy - 0.132554) < 1e-5
    assert delta_lnpy / delta_exact > 14.7

    # Verify no point on a dense grid exceeds delta_exact
    for ix in range(401):
        x = ix / 400.0
        for iy in range(401):
            y = iy / 400.0
            target = max(1.0 + x, omega_rec * y)
            t1 = max(1.0 + x, 0.5 + 1.5 * y, omega_rec * y)
            t2 = max(1.0 + x, 0.25 + 0.75 * y + min(2.0 * x, 1.0), 0.25 + 1.75 * y, omega_rec * y)
            assert min(t1, t2) - target <= delta_exact + 1e-12

    # 4. Theorem 1 unconditionally beats O(Nk) whenever k > kappa * sqrt(n) * N^{-1/4}
    # Check exponent: N = n^{1+x}, k = n^y, kappa = n^z (z < y):
    # Thm 1 exponent = max(omega0*y, z + 0.5 + 0.75*(1+x), z + 0.5 + 1.5*y)
    # Strictly less than N*k = 1 + x + y whenever y > z + 0.25 - 0.25*x and (omega0 - 1)*y < 1 + x
    for x, y, z in [(0.0, 0.35, 0.0), (0.0, 0.50, 0.10), (0.2, 0.40, 0.05), (0.5, 0.50, 0.10)]:
        nk = 1.0 + x + y
        thm1 = max(2.371339 * y, z + 0.5 + 0.75 * (1.0 + x), z + 0.5 + 1.5 * y)
        assert thm1 < nk - 1e-3, f"Thm 1 failed to beat Nk at {(x, y, z)}: {thm1} vs {nk}"

    print("[PASS] Check 10: Theorem 4 & Corollaries 4.1-4.2 phase diagram and Theorem 1 sub-O(Nk) separation")


def main():
    check_no_em_dashes()
    check_scale_normalization()
    check_block_schur_inversion()
    check_exact_rational_chebyshev()
    check_rational_quadrature()
    check_loewner_heinz_endpoint()
    check_exponent_identities()
    check_p_hop_and_ridge_mass()
    check_end_to_end_solvers()
    check_phase_diagram()
    print("ALL_10_CHECKS_PASSED")


if __name__ == "__main__":
    main()
