#!/usr/bin/env python3
"""
Standalone deterministic verifier for PROOF.md (OpenProblemsInNLA TR-03 /
Simons Workshop 2026 Problem 4.7).

Uses ONLY the Python 3 standard library. Refuses to run under -O or -OO so
that every assertion is strictly enforced.
"""

import sys

if not __debug__ or sys.flags.optimize != 0:
    sys.exit(
        "ERROR: verify.py refuses to run with -O or -OO because assertions "
        "must remain enabled."
    )

from decimal import Decimal, getcontext
from fractions import Fraction
import itertools
import math
import random

# ---------------------------------------------------------------------------
# Pure-Python linear algebra primitives
# ---------------------------------------------------------------------------


def mat_zeros(rows, cols):
    return [[0.0] * cols for _ in range(rows)]


def mat_eye(n):
    A = mat_zeros(n, n)
    for i in range(n):
        A[i][i] = 1.0
    return A


def mat_T(A):
    r, c = len(A), len(A[0])
    return [[A[i][j] for i in range(r)] for j in range(c)]


def mat_mul(A, B):
    r, k, c = len(A), len(A[0]), len(B[0])
    assert len(B) == k
    BT = mat_T(B)
    out = mat_zeros(r, c)
    for i in range(r):
        Ai = A[i]
        oi = out[i]
        for j in range(c):
            BTj = BT[j]
            s = 0.0
            for t in range(k):
                s += Ai[t] * BTj[t]
            oi[j] = s
    return out


def mat_add(A, B, alpha=1.0, beta=1.0):
    r, c = len(A), len(A[0])
    return [[alpha * A[i][j] + beta * B[i][j] for j in range(c)] for i in range(r)]


def mat_diag(vals):
    n = len(vals)
    A = mat_zeros(n, n)
    for i, v in enumerate(vals):
        A[i][i] = float(v)
    return A


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def mat_frob_sq(A):
    return sum(x * x for row in A for x in row)


def mat_max_abs_diff(A, B):
    return max(
        abs(A[i][j] - B[i][j]) for i in range(len(A)) for j in range(len(A[0]))
    )


def mat_sub_rows(A, rows):
    return [A[i][:] for i in rows]


def mat_sub(A, rows, cols):
    return [[A[i][j] for j in cols] for i in rows]


def mat_det(A):
    """Determinant via Gaussian elimination with partial pivoting."""
    n = len(A)
    M = [row[:] for row in A]
    sign = 1.0
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-15:
            return 0.0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            sign = -sign
        diag = M[col][col]
        for r in range(col + 1, n):
            factor = M[r][col] / diag
            if factor != 0.0:
                Mr = M[r]
                Mc = M[col]
                for c in range(col + 1, n):
                    Mr[c] -= factor * Mc[c]
    prod = sign
    for i in range(n):
        prod *= M[i][i]
    return prod


def mat_inv(A):
    """Inverse of a square matrix via Gauss-Jordan with partial pivoting."""
    n = len(A)
    M = [A[i][:] + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-14:
            raise ValueError("Singular matrix")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        diag = M[col][col]
        inv_diag = 1.0 / diag
        Mc = M[col]
        for c in range(col, 2 * n):
            Mc[c] *= inv_diag
        for r in range(n):
            if r == col:
                continue
            factor = M[r][col]
            if factor != 0.0:
                Mr = M[r]
                for c in range(col, 2 * n):
                    Mr[c] -= factor * Mc[c]
    return [row[n:] for row in M]


def mat_qr_orthonormal(A):
    """Return orthonormal basis for col(A) via two-pass modified Gram-Schmidt."""
    r, c = len(A), len(A[0])
    cols = [[A[i][j] for i in range(r)] for j in range(c)]
    Qcols = []
    for v in cols:
        w = v[:]
        for _ in range(2):
            for q in Qcols:
                dot = sum(w[i] * q[i] for i in range(r))
                for i in range(r):
                    w[i] -= dot * q[i]
        norm = math.sqrt(sum(x * x for x in w))
        assert norm > 1e-12, "Rank-deficient columns in QR"
        Qcols.append([x / norm for x in w])
    return [[Qcols[j][i] for j in range(c)] for i in range(r)]


def rand_orthogonal(n, rng):
    G = [[rng.gauss(0.0, 1.0) for _ in range(n)] for _ in range(n)]
    Q = mat_qr_orthonormal(G)
    assert mat_max_abs_diff(mat_mul(mat_T(Q), Q), mat_eye(n)) < 1e-12
    return Q


def jacobi_eigh(A, tol=1e-14, max_sweeps=80):
    """Symmetric eigendecomposition via classical Jacobi rotations.
    Returns (evals_sorted_desc, V) with A = V diag(evals) V^T.
    """
    n = len(A)
    M = [row[:] for row in A]
    for i in range(n):
        for j in range(i + 1, n):
            avg = 0.5 * (M[i][j] + M[j][i])
            M[i][j] = M[j][i] = avg
    V = mat_eye(n)
    for _ in range(max_sweeps):
        max_off = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(M[i][j])
                if val > max_off:
                    max_off = val
        if max_off < tol:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = M[p][q]
                if abs(apq) < tol * 1e-2:
                    continue
                app = M[p][p]
                aqq = M[q][q]
                tau = (aqq - app) / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.hypot(1.0, tau))
                else:
                    t = -1.0 / (-tau + math.hypot(1.0, tau))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                M[p][p] = app - t * apq
                M[q][q] = aqq + t * apq
                M[p][q] = M[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        mkp = M[k][p]
                        mkq = M[k][q]
                        M[k][p] = M[p][k] = c * mkp - s * mkq
                        M[k][q] = M[q][k] = s * mkp + c * mkq
                for k in range(n):
                    vkp = V[k][p]
                    vkq = V[k][q]
                    V[k][p] = c * vkp - s * vkq
                    V[k][q] = s * vkp + c * vkq
    pairs = sorted([(M[i][i], i) for i in range(n)], reverse=True)
    evals = [p[0] for p in pairs]
    V_sorted = [[V[r][p[1]] for p in pairs] for r in range(n)]
    assert mat_max_abs_diff(mat_mul(mat_T(V_sorted), V_sorted), mat_eye(n)) < 1e-11
    rec = mat_mul(mat_mul(V_sorted, mat_diag(evals)), mat_T(V_sorted))
    assert mat_max_abs_diff(rec, A) < 1e-10
    return evals, V_sorted


def elem_sym_polys(vals, one=1.0, zero=0.0):
    """Return [e_0, e_1, ..., e_n] of vals using exact ring arithmetic."""
    n = len(vals)
    e = [zero] * (n + 1)
    e[0] = one
    for x in vals:
        for j in range(n, 0, -1):
            e[j] = e[j] + x * e[j - 1]
    return e


def equal_diagonal_conjugation(H):
    """Construct W in O(r) such that diag(W H W^T) is constant = tr(H)/r
    (constructive proof of Lemma 2.1).
    """
    r = len(H)
    if r == 1:
        return [[1.0]]
    mu = mat_trace(H) / r
    H0 = mat_add(H, mat_eye(r), 1.0, -mu)
    evals, V = jacobi_eigh(H0)
    # Build orthonormal columns recursively in the eigenbasis of H0.
    # At each step, find unit u with u^T A u = 0 by mixing a positive and
    # negative eigenvector of the remaining trace-zero compression.
    basis = []
    cur_A = mat_diag(evals)
    cur_U = mat_eye(r)  # columns span remaining subspace in eigenbasis
    for step in range(r - 1):
        d = r - step
        ev, EV = jacobi_eigh(cur_A)
        # ev[0] >= 0 >= ev[-1] because tr(cur_A) = 0
        pos_val = max(ev[0], 0.0)
        neg_val = min(ev[-1], 0.0)
        if abs(pos_val) < 1e-14 or abs(neg_val) < 1e-14:
            # First basis vector already has zero quadratic form
            idx0 = min(range(d), key=lambda idx: abs(ev[idx]))
            z = [EV[i][idx0] for i in range(d)]
        else:
            alpha = math.sqrt(-neg_val / (pos_val - neg_val))
            beta = math.sqrt(pos_val / (pos_val - neg_val))
            z = [alpha * EV[i][0] + beta * EV[i][-1] for i in range(d)]
        # Extend z to an orthonormal basis [z, Z_rest] of R^d
        ext = [z]
        for e_idx in range(d):
            e_vec = [1.0 if i == e_idx else 0.0 for i in range(d)]
            for b in ext:
                dot = sum(e_vec[i] * b[i] for i in range(d))
                e_vec = [e_vec[i] - dot * b[i] for i in range(d)]
            nrm = math.sqrt(sum(x * x for x in e_vec))
            if nrm > 1e-7:
                ext.append([x / nrm for x in e_vec])
            if len(ext) == d:
                break
        assert len(ext) == d
        Z_mat = [[ext[j][i] for j in range(d)] for i in range(d)]
        # Record first vector in full eigenbasis coordinates
        u_full = [
            sum(cur_U[i][j] * z[j] for j in range(d)) for i in range(r)
        ]
        basis.append(u_full)
        Z_rest = [[Z_mat[i][j] for j in range(1, d)] for i in range(d)]
        cur_U = mat_mul(cur_U, Z_rest)
        cur_A = mat_mul(mat_mul(mat_T(Z_rest), cur_A), Z_rest)
    # Last remaining vector
    basis.append([cur_U[i][0] for i in range(r)])
    # Rows of W_eig are basis vectors; W = W_eig @ V^T
    W_eig = basis
    W = mat_mul(W_eig, mat_T(V))
    assert mat_max_abs_diff(mat_mul(W, mat_T(W)), mat_eye(r)) < 1e-10
    WHWt = mat_mul(mat_mul(W, H), mat_T(W))
    for i in range(r):
        assert abs(WHWt[i][i] - mu) < 1e-9
    return W


# ---------------------------------------------------------------------------
# Suite 1: Section 2 algebraic identities and deterministic certificates
# ---------------------------------------------------------------------------


def verify_section2():
    rng = random.Random(202601)

    # 1a. Eq (2.1), bordered-minor identity, Cauchy-Binet expectation y_k(lambda)
    for n, k, lam in [
        (5, 2, [10.0, 4.0, 1.5, 0.7, 0.2]),
        (6, 3, [25.0, 9.0, 3.0, 1.2, 0.4, 0.1]),
        (6, 2, [12.0, 5.0, 2.0, 1.0, 0.5, 0.25]),
    ]:
        V = rand_orthogonal(n, rng)
        K = mat_mul(mat_mul(mat_T(V), mat_diag(lam)), V)
        Kinv = mat_mul(mat_mul(mat_T(V), mat_diag([1.0 / x for x in lam])), V)
        e = elem_sym_polys(lam)
        yk = (k + 1) * e[k + 1] / e[k]
        weighted_sum = 0.0
        det_sum = 0.0
        all_idx = list(range(n))
        for I in itertools.combinations(all_idx, k):
            I_list = list(I)
            J_list = [i for i in all_idx if i not in I]
            K_II = mat_sub(K, I_list, I_list)
            K_nI = mat_sub(K, all_idx, I_list)
            K_In = mat_sub(K, I_list, all_idx)
            S = mat_add(K, mat_mul(mat_mul(K_nI, mat_inv(K_II)), K_In), 1.0, -1.0)
            err_direct = mat_trace(S)
            err_prec = mat_trace(mat_inv(mat_sub(Kinv, J_list, J_list)))
            assert abs(err_direct - err_prec) < 1e-10
            det_II = mat_det(K_II)
            border_sum = sum(
                mat_det(mat_sub(K, I_list + [a], I_list + [a])) for a in J_list
            )
            assert abs(det_II * err_direct - border_sum) < 1e-9 * max(1.0, border_sum)
            weighted_sum += det_II * err_direct
            det_sum += det_II
        assert abs(det_sum - e[k]) < 1e-9 * e[k]
        assert abs(weighted_sum / det_sum - yk) < 1e-9 * yk

    # 1b. Complementary compression identity tr((Q_J Q_J^T)^{-1}) - m = tr((U_I^T U_I)^{-1}) - k
    for n, k in [(5, 2), (6, 2), (6, 3), (7, 3)]:
        m = n - k
        O = rand_orthogonal(n, rng)
        U = [[O[i][j] for j in range(k)] for i in range(n)]
        Q = [[O[i][j] for j in range(k, n)] for i in range(n)]
        all_idx = list(range(n))
        for I in itertools.combinations(all_idx, k):
            I_list = list(I)
            J_list = [i for i in all_idx if i not in I]
            UI = mat_sub_rows(U, I_list)
            QJ = mat_sub_rows(Q, J_list)
            gQ = mat_trace(mat_inv(mat_mul(QJ, mat_T(QJ))))
            gU = mat_trace(mat_inv(mat_mul(mat_T(UI), UI)))
            assert abs((gQ - m) - (gU - k)) < 1e-9 * max(1.0, abs(gQ - m))

    # 1c. Lemma 2.1 + Lemma 2.2 (Harmonic-Block Certificate) checked over all C(n,k) subsets
    for n, k, lam in [
        (6, 2, [20.0, 8.0, 3.0, 1.5, 0.8, 0.2]),
        (7, 3, [50.0, 12.0, 4.0, 2.0, 1.0, 0.5, 0.1]),
    ]:
        all_idx = list(range(n))
        for r in range(k, n + 1):
            Hr = sum(1.0 / lam[i] for i in range(r))
            taur = sum(lam[i] for i in range(r, n))
            D_prec = mat_diag([1.0 / lam[i] for i in range(r)])
            W = equal_diagonal_conjugation(D_prec)
            B = mat_mul(mat_mul(W, D_prec), mat_T(W))
            Kinv = mat_zeros(n, n)
            for i in range(r):
                for j in range(r):
                    Kinv[i][j] = B[i][j]
            for i in range(r, n):
                Kinv[i][i] = 1.0 / lam[i]
            cert = taur + r * (r - k) / Hr
            min_err = min(
                mat_trace(mat_inv(mat_sub(Kinv, list(J), list(J))))
                for J in itertools.combinations(all_idx, n - k)
            )
            assert min_err >= cert - 1e-9

    # 1d. Eq (2.3) exact rational check: (n - k) e_k >= H_{k+1} e_{k+1}
    for k, lam_q in [
        (2, [Fraction(10), Fraction(5), Fraction(2), Fraction(1), Fraction(1, 3)]),
        (3, [Fraction(7), Fraction(7), Fraction(3), Fraction(2), Fraction(1, 2), Fraction(1, 5)]),
        (4, [Fraction(100), Fraction(20), Fraction(5), Fraction(3), Fraction(1), Fraction(1, 10)]),
    ]:
        n = len(lam_q)
        eq = elem_sym_polys(lam_q, one=Fraction(1), zero=Fraction(0))
        Hk1 = sum(Fraction(1) / lam_q[i] for i in range(k + 1))
        assert (n - k) * eq[k] >= Hk1 * eq[k + 1]

    # 1e. Lemma 2.3(2) finite-to-infinite comparison
    n, k, q = 6, 3, 1
    m, j, d = n - k, k - q, n - (k - q)
    lam = [50.0, 12.0, 5.0, 2.0, 1.0, 0.4]
    a_val = 10.0  # <= lam[j-1] = 12.0
    sigma = lam[j:]
    S_inv = mat_diag([1.0 / x for x in sigma])
    O = rand_orthogonal(n, rng)
    Q = [[O[i][c] for c in range(d)] for i in range(n)]
    U = [[O[i][c] for c in range(d, n)] for i in range(n)]
    K_prec = mat_add(
        mat_mul(mat_mul(U, mat_diag([1.0 / lam[0], 1.0 / lam[1]])), mat_T(U)),
        mat_mul(mat_mul(Q, S_inv), mat_T(Q)),
    )
    all_idx = list(range(n))
    min_lim = min(
        mat_trace(
            mat_inv(mat_mul(mat_mul(mat_sub_rows(Q, list(J)), S_inv), mat_T(mat_sub_rows(Q, list(J)))))
        )
        for J in itertools.combinations(all_idx, m)
    )
    min_fin = min(
        mat_trace(mat_inv(mat_sub(K_prec, list(J), list(J))))
        for J in itertools.combinations(all_idx, m)
    )
    assert min_fin >= a_val * min_lim / (a_val + min_lim) - 1e-10

    # 1f. Lemma 2.4 non-commuting regularized trace-inverse comparison (incl. singular D)
    for m_dim, d_eigs in [
        (4, [3.0, 1.2, 0.4, 0.0]),
        (5, [5.0, 2.0, 0.0, 0.0, 0.0]),
        (6, [4.0, 2.5, 1.1, 0.7, 0.2, 0.05]),
    ]:
        OD = rand_orthogonal(m_dim, rng)
        OC = rand_orthogonal(m_dim, rng)
        D = mat_mul(mat_mul(OD, mat_diag(d_eigs)), mat_T(OD))
        c_eigs = [0.2 + 1.3 * rng.random() for _ in range(m_dim)]
        c_cap = max(c_eigs) * 1.15
        C = mat_mul(mat_mul(OC, mat_diag(c_eigs)), mat_T(OC))
        C_inv = mat_mul(mat_mul(OC, mat_diag([1.0 / x for x in c_eigs])), mat_T(OC))
        D2 = mat_mul(D, D)
        for alpha in [0.05, 0.5, 3.0]:
            lhs = mat_trace(
                mat_inv(mat_add(mat_mul(mat_mul(D, C_inv), D), mat_eye(m_dim), 1.0, alpha))
            )
            mid = mat_trace(mat_mul(C, mat_inv(mat_add(D2, C, 1.0, alpha))))
            rhs = mat_trace(
                mat_mul(C, mat_inv(mat_add(D2, mat_eye(m_dim), 1.0, alpha * c_cap)))
            )
            assert abs(lhs - mid) < 1e-10 * max(1.0, lhs)
            assert mid >= rhs - 1e-10

    print("[PASS] Suite 1: Section 2 identities, harmonic-block, and Lemma 2.4")


# ---------------------------------------------------------------------------
# Suite 2: High-precision Decimal audit of ALL constants and union bounds
# ---------------------------------------------------------------------------


def verify_constants_and_margins():
    getcontext().prec = 60

    def exp_d(x):
        return Decimal(x).exp()

    def ln_d(x):
        return Decimal(x).ln()

    delta = exp_d(-35)
    a = delta / Decimal(36)
    eps = exp_d(-24)
    d0 = 256

    A1 = Decimal(120) / a
    A1_exact = Decimal(4320) * exp_d(35)
    assert abs(A1 - A1_exact) / A1_exact < Decimal("1e-50")
    c2 = delta * a / Decimal(4)
    A2 = Decimal(128) / c2
    c_star = eps * delta * a / Decimal(32)
    C = Decimal(672) / (eps * delta * a)
    C_exact = Decimal(24192) * exp_d(94)
    assert abs(C - C_exact) / C_exact < Decimal("1e-50")
    assert C < Decimal("1.62e45")
    assert C > Decimal("1.61e45")

    # Small-s cutoff: s < 1024 => s + 1 <= (1025/32) sqrt(s) < 33 sqrt(s) < C sqrt(s)
    for s in range(1, 1024):
        ratio = Decimal(s + 1) / Decimal(s).sqrt()
        assert ratio <= Decimal(1025) / Decimal(32) < Decimal(33) < C

    # Lemma 3.1 margins
    norm_exp = (ln_d(7) + ln_d(25) - Decimal(24)) / Decimal(2)
    assert norm_exp < Decimal("-9.4") < Decimal("-9")
    smin_exp = (ln_d(64) + Decimal(1) - Decimal("17.5")) / Decimal(2)
    assert smin_exp < Decimal("-6.17") < Decimal("-6")

    # Lemma 3.2 margins for d >= d0 = 256 and 0 <= q <= d/3
    for d in [256, 257, 300, 512, 1024, 2048]:
        sqrt_d = math.sqrt(d)
        p = math.ceil(5.0 * sqrt_d)
        for q in [0, 1, 2, d // 6, d // 3]:
            v = max(q, 1)
            R = d + v
            assert p + v <= 6.0 * (q + sqrt_d) + 1e-12
            assert 2 * (p + v) <= R
            assert p * (p + v) >= 25 * d
            # Threshold ratio: delta * R / (2 * a * d) * (q + sqrt(d)) / (p + v) >= 3
            thresh = (
                (delta * Decimal(R))
                / (Decimal(2) * a * Decimal(d))
                * (Decimal(q) + Decimal(d).sqrt())
                / Decimal(p + v)
            )
            assert thresh >= Decimal(3)
    chi2_exp = Decimal(25) * (Decimal(2) - ln_d(3)) / Decimal(2)
    assert chi2_exp > Decimal("11.2") > Decimal("6")

    # Lemma 3.3 rank-reduction margins over all integer pairs and real boundary pairs
    for m in range(16, 65):
        for P0 in range(16, m + 1):
            for Q0 in range(16, P0 + 1):
                P = min(P0, m - 1)
                Q = min(Q0, P // 2)
                assert P >= 15
                assert P - Q >= P / 2
                assert m - P + 1 >= 2
                # Worst-case real (u, v) with floor(u)=P0, floor(v)=Q0, u,v <= m
                u_max = min(float(m), P0 + 1.0 - 1e-12)
                v_max = min(float(m), Q0 + 1.0 - 1e-12)
                assert P * Q > (u_max * v_max) / 3.0
    haar_exp = Decimal(1) - (Decimal(24) + ln_d(2)) / Decimal(12)
    assert haar_exp < Decimal("-1.057") < Decimal("-1")

    # Proposition 4.3 (Regime I) margins
    assert Decimal(8) / Decimal(3) * ln_d(2) < Decimal("1.85")
    m_min = Decimal(1024)
    p_fail_Q0 = Decimal(2) * exp_d(-12 * m_min) + Decimal(6) * exp_d(
        (Decimal("1.85") - Decimal("5.5")) * m_min
    )
    assert p_fail_Q0 < Decimal("1e-1000")
    assert abs(a * A1 / Decimal(6) - Decimal(20)) < Decimal("1e-50")
    assert exp_d((Decimal("1.85") - Decimal(20)) * m_min) < Decimal("1e-1000")
    assert Decimal(1) / A1 > eps * delta * a / Decimal(9)
    # alpha * c_cap = 5 / (A1 * m) < 3 / (8 * m) < 1 / (2 * d) < 1 / (2 * delta * d) = eta
    assert Decimal(5) / A1 < Decimal(3) / Decimal(8)
    assert Decimal(39) / Decimal(8) > Decimal(4)
    assert Decimal(31) / Decimal(39) > Decimal(2) / Decimal(3)
    assert Decimal(31) / Decimal(52) > Decimal("0.5")

    # Lemma 4.5 & Proposition 4.6 margins
    assert Decimal(16) / Decimal(3) * ln_d(2) - Decimal("5.5") < Decimal("-1.8")
    p_fail_case2 = Decimal(2) * exp_d(-6 * 2048) + Decimal(6) * exp_d(
        Decimal("-1.8") * 768
    )
    assert p_fail_case2 < Decimal("1e-500")
    assert Decimal(4) * ln_d(2) - Decimal(127) < Decimal(-124)
    assert c2 * (A2 - Decimal(1)) > Decimal(127)
    assert Decimal(1) / A2 > eps * delta * a / Decimal(8) > c_star
    # Long tails Subcase 2: 4 ln(3) - 5.5 < -1.10
    assert Decimal(4) * ln_d(3) - Decimal("5.5") < Decimal("-1.10")
    p_fail_long = Decimal(6) * exp_d(Decimal("-1.10") * 513) + Decimal(2) * exp_d(
        -12 * 1024
    )
    assert p_fail_long < Decimal("1e-200")

    # Section 4.3 completion margins
    for k in [1024, 1025, 2048, 10000]:
        b = Decimal(k + 1) / Decimal(k).sqrt()
        assert b * (b + Decimal(1)) < Decimal(4 * k)
    assert Decimal(12).sqrt() < Decimal("3.5")
    assert Decimal(6) * Decimal("3.5") == Decimal(21)
    assert Decimal(32) * Decimal(21) == Decimal(672)
    assert Decimal(672) * Decimal(36) == Decimal(24192)

    # Compare against Holden's 2^34 e^2560
    holden_log10 = (Decimal(34) * ln_d(2) + Decimal(2560)) / ln_d(10)
    our_log10 = (ln_d(24192) + Decimal(94)) / ln_d(10)
    assert holden_log10 - our_log10 > Decimal("1076")

    print(
        f"[PASS] Suite 2: 60-digit Decimal constant/margin audit "
        f"(C = {C:.4e}, improvement = {holden_log10 - our_log10:.1f} orders of magnitude)"
    )


# ---------------------------------------------------------------------------
# Suite 3: Section 4.1 Regime I structural lemmas and explicit assembly
# ---------------------------------------------------------------------------


def real_dft_zero_mean_block(h, alphas):
    """Construct C in Lemma 4.2 with spectrum (alphas..., 0) and C 1_h = 0."""
    assert h >= 2 and len(alphas) == h - 1
    basis = []
    # 1 <= ell < h/2
    ell = 1
    while 2 * ell < h:
        scale = math.sqrt(2.0 / h)
        c_vec = [scale * math.cos(2.0 * math.pi * ell * i / h) for i in range(h)]
        s_vec = [scale * math.sin(2.0 * math.pi * ell * i / h) for i in range(h)]
        basis.append(c_vec)
        basis.append(s_vec)
        ell += 1
    if h % 2 == 0:
        scale = 1.0 / math.sqrt(h)
        basis.append([scale * (1.0 if i % 2 == 0 else -1.0) for i in range(h)])
    assert len(basis) == h - 1
    C = mat_zeros(h, h)
    for r, alpha in enumerate(alphas):
        v = basis[r]
        for i in range(h):
            for j in range(h):
                C[i][j] += alpha * v[i] * v[j]
    return C


def verify_section4_regime1():
    # 3a. Lemma 4.1 exact rational check on 12 diverse normalized spectra
    # Normalize any rational spectrum lam by scaling lam -> lam / t where t = e_{k+1}/e_k
    test_cases = [
        (5, [Fraction(100), Fraction(50), Fraction(20), Fraction(10), Fraction(5), Fraction(1), Fraction(1, 2)]),
        (6, [Fraction(1000), Fraction(1000), Fraction(100), Fraction(50), Fraction(2), Fraction(1), Fraction(1), Fraction(1, 10)]),
        (8, [Fraction(500), Fraction(200), Fraction(100), Fraction(50), Fraction(20), Fraction(10), Fraction(5), Fraction(2), Fraction(1, 5), Fraction(1, 20)]),
        (4, [Fraction(3), Fraction(3), Fraction(3), Fraction(3), Fraction(3), Fraction(3)]),
        (6, [Fraction(2000), Fraction(1000), Fraction(500), Fraction(250), Fraction(125), Fraction(60), Fraction(1, 100), Fraction(1, 200), Fraction(1, 400)]),
        (7, [Fraction(10), Fraction(9), Fraction(8), Fraction(7), Fraction(6), Fraction(5), Fraction(4), Fraction(3), Fraction(2), Fraction(1)]),
        (5, [Fraction(10000), Fraction(500), Fraction(100), Fraction(2), Fraction(1), Fraction(1, 2), Fraction(1, 10), Fraction(1, 50)]),
        (9, [Fraction(1 << (11 - i)) for i in range(12)]),
        (10, [Fraction(1000)] * 10 + [Fraction(1, 50), Fraction(1, 100)]),
        (10, [Fraction(1000)] * 8 + [Fraction(2), Fraction(1), Fraction(1, 2), Fraction(1, 1000)]),
        (6, [Fraction(50), Fraction(50), Fraction(50), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 3), Fraction(1, 4)]),
        (12, [Fraction(500)] * 12 + [Fraction(1), Fraction(1, 5), Fraction(1, 25)]),
    ]
    for k, raw in test_cases:
        n = len(raw)
        m = n - k
        e_raw = elem_sym_polys(raw, one=Fraction(1), zero=Fraction(0))
        t = e_raw[k + 1] / e_raw[k]
        lam = [x / t for x in raw]
        # Verify exact normalization e_{k+1} == e_k
        e = elem_sym_polys(lam, one=Fraction(1), zero=Fraction(0))
        assert e[k + 1] == e[k]
        lam_tilde = lam[:k] + [min(x, Fraction(1)) for x in lam[k:]]
        # Verify monotonicity
        for i in range(n - 1):
            assert lam_tilde[i] >= lam_tilde[i + 1] > 0
        tau_tilde = sum(lam_tilde[k:])
        Hk = sum(Fraction(1) / lam[i] for i in range(k))
        count_sum = sum(Fraction(1) / (lam[i] + 1) for i in range(k))
        assert Fraction(1) <= tau_tilde <= Fraction(m)
        assert Hk < Fraction(m)
        assert count_sum <= tau_tilde

        # Check Harmonic-block clipping inequality: a_* > tau_tilde / (2m)
        a_star = max(
            Fraction(r) / (Hk + sum(Fraction(1) / lam_tilde[k + idx] for idx in range(r)))
            for r in range(1, m + 1)
        )
        assert a_star > tau_tilde / Fraction(2 * m)

        # Check tail-cap loss bound against any threshold b_star >= 1
        b_star = Fraction(math.isqrt(m))
        if b_star < 1:
            b_star = Fraction(1)
        q_star = sum(1 for i in range(k) if lam[i] < b_star)
        assert q_star <= tau_tilde * (b_star + 1)
        H_head = sum(Fraction(1) / lam[i] for i in range(k - q_star))
        assert H_head <= 2 * tau_tilde
        discarded = sum(max(Fraction(0), lam_tilde[i] - a_star) for i in range(k, n))
        assert discarded <= a_star * (2 * tau_tilde + q_star)

    # 3b. Lemma 4.2 Real-DFT zero-mean precision block for h = 2..15
    rng = random.Random(202602)
    for h in range(2, 16):
        alphas = sorted([0.1 + 3.0 * rng.random() for _ in range(h - 1)], reverse=True)
        s = sum(alphas)
        C = real_dft_zero_mean_block(h, alphas)
        # Check C 1_h = 0
        for i in range(h):
            assert abs(sum(C[i])) < 1e-12
        # Check diagonal bound C_{ii} <= 2 s / h
        for i in range(h):
            assert C[i][i] <= 2.0 * s / h + 1e-12
        # Check exact spectrum (alphas..., 0)
        ev, _ = jacobi_eigh(C)
        expected = alphas + [0.0]
        for a_got, a_exp in zip(ev, expected):
            assert abs(a_got - a_exp) < 1e-10

    # 3c. Explicit full Regime I precision-group assembly on a concrete unbalanced instance
    # m = 2, q_* = 0, d = 2, 2d = 4, h = 4, r0 = 1 => n = 17, k = 15, j = 15
    m, d, h, r0 = 2, 2, 4, 1
    n = r0 + 2 * d * h  # 17
    j = n - d  # 15
    # Nondecreasing head precisions mu_1 <= ... <= mu_j and tail precisions (sigma')^{-1}
    mus = [0.001 * (1 + i) for i in range(j)]  # max mu_j = 0.015
    sigmas_inv = [40.0, 60.0]  # (sigma')^{-1}
    # Partition [0..16]: G_0 = [0], G_g = [1 + (g-1)*h .. g*h] for g = 1..4
    T = mat_zeros(n, 2 * d)
    for g in range(2 * d):
        for idx in range(r0 + g * h, r0 + (g + 1) * h):
            T[idx][g] = 1.0 / math.sqrt(h)
    assert mat_max_abs_diff(mat_mul(mat_T(T), T), mat_eye(2 * d)) < 1e-13

    Q_full = rand_orthogonal(2 * d, rng)
    Q0 = [[Q_full[i][c] for c in range(d)] for i in range(2 * d)]
    Q0_perp = [[Q_full[i][c] for c in range(d, 2 * d)] for i in range(2 * d)]
    O2 = rand_orthogonal(d, rng)

    # Round-robin distribution of remaining 2d(h-1) = 12 head precisions in decreasing order
    rem = sorted(mus[r0 + d :], reverse=True)
    assert len(rem) == 2 * d * (h - 1)
    groups_alphas = [[] for _ in range(2 * d)]
    for idx, val in enumerate(rem):
        groups_alphas[idx % (2 * d)].append(val)
    sums_g = [sum(g_vals) for g_vals in groups_alphas]
    assert max(sums_g) - min(sums_g) <= mus[-1] + 1e-14

    # Assemble K_V^{-1} from the 4 orthogonal blocks
    Kinv = mat_zeros(n, n)
    # Block 1: T Q0 O2 (S')^{-1} O2^T Q0^T T^T
    TQ0O2 = mat_mul(mat_mul(T, Q0), O2)
    B1 = mat_mul(mat_mul(TQ0O2, mat_diag(sigmas_inv)), mat_T(TQ0O2))
    # Block 2: diag(mu_1..mu_{r0}) on G_0
    B2 = mat_zeros(n, n)
    for i in range(r0):
        B2[i][i] = mus[i]
    # Block 3: T Q0_perp diag(mu_{r0+1}..mu_{r0+d}) (T Q0_perp)^T
    TQ0p = mat_mul(T, Q0_perp)
    B3 = mat_mul(mat_mul(TQ0p, mat_diag(mus[r0 : r0 + d])), mat_T(TQ0p))
    # Block 4: direct sum of C_g on G_g
    B4 = mat_zeros(n, n)
    for g in range(2 * d):
        Cg = real_dft_zero_mean_block(h, groups_alphas[g])
        off = r0 + g * h
        for a_i in range(h):
            for b_i in range(h):
                B4[off + a_i][off + b_i] = Cg[a_i][b_i]
    Kinv = mat_add(mat_add(B1, B2), mat_add(B3, B4))

    # Verify exact spectrum of K_V^{-1} equals mus + sigmas_inv
    ev, _ = jacobi_eigh(Kinv)
    expected_spec = sorted(mus + sigmas_inv, reverse=True)
    for a_got, a_exp in zip(ev, expected_spec):
        assert abs(a_got - a_exp) < 1e-9

    # Verify Cases A, B, C deterministic bounds over ALL C(17, 2) = 136 subsets J
    c_diag_max = 2.0 * max(sums_g) / h
    alpha_bound = mus[r0 + d - 1] + h * c_diag_max
    for J in itertools.combinations(range(n), m):
        J_list = list(J)
        err = mat_trace(mat_inv(mat_sub(Kinv, J_list, J_list)))
        if any(i < r0 for i in J_list):
            # Case A
            assert err >= 1.0 / mus[r0 - 1] - 1e-9
        else:
            groups_hit = [(i - r0) // h for i in J_list]
            if len(set(groups_hit)) < m:
                # Case B
                assert err >= 1.0 / (2.0 * c_diag_max) - 1e-9
            else:
                # Case C: upper bound (K_V^{-1})_JJ <= (1/h)(Q_{0,B} O2 S'^{-1} O2^T Q_{0,B}^T + alpha_bound I)
                Q0B = mat_sub_rows(Q0, groups_hit)
                Q0BO2 = mat_mul(Q0B, O2)
                dom = mat_add(
                    mat_mul(mat_mul(Q0BO2, mat_diag(sigmas_inv)), mat_T(Q0BO2)),
                    mat_eye(m),
                    1.0 / h,
                    alpha_bound / h,
                )
                assert err >= mat_trace(mat_inv(dom)) - 1e-9

    print("[PASS] Suite 3: Section 4.1 Lemma 4.1, Lemma 4.2, and explicit Regime I assembly")


# ---------------------------------------------------------------------------
# Suite 4: Section 5.1 Theorem 2 (Rank-3 Plucker-Square Bound)
# ---------------------------------------------------------------------------


def johnson_rayleigh(Q):
    """Given Q in St(n, r), compute w_J = det(Q_J)^2, w^T A w / ||w||_2^2, and min g_J."""
    n, r = len(Q), len(Q[0])
    subsets = list(itertools.combinations(range(n), r))
    sub_idx = {s: idx for idx, s in enumerate(subsets)}
    w = []
    for s in subsets:
        d = mat_det(mat_sub_rows(Q, list(s)))
        w.append(d * d)
    assert abs(sum(w) - 1.0) < 1e-10
    Aw = [0.0] * len(subsets)
    for idx, s in enumerate(subsets):
        s_set = set(s)
        comp = [x for x in range(n) if x not in s_set]
        acc = 0.0
        for out_el in s:
            for in_el in comp:
                nb = tuple(sorted((s_set - {out_el}) | {in_el}))
                acc += w[sub_idx[nb]]
        Aw[idx] = acc
    wAw = sum(w[i] * Aw[i] for i in range(len(subsets)))
    w2 = sum(x * x for x in w)
    g_vals = [r + Aw[i] / w[i] for i in range(len(subsets)) if w[i] > 1e-14]
    return w, Aw, wAw / w2, min(g_vals)


def paley_conference_frame_8_4():
    """Construct exact Paley conference St(8, 4) frame from q = 7."""
    q = 7
    # Quadratic residues mod 7: 1, 2, 4
    qr = {(x * x) % q for x in range(1, q)}

    def chi(x):
        x %= q
        if x == 0:
            return 0.0
        return 1.0 if x in qr else -1.0

    # Symmetric 8x8 conference matrix C (C^2 = 7 I_8, C^T = C)
    # Wait: for q = 7 == 3 mod 4, Paley C is skew-symmetric (C^T = -C, C^2 = -7 I_8)!
    # Use P = (I_8 + C/sqrt(7)) / 2? No, skew C has imaginary eigenvalues; use
    # Hadamard H_8 block [I_4; S] / sqrt(2) or real Paley q = 5 (size 6, rank 3)
    # and Walsh-Hadamard orthogonal blocks for size 8.
    # For q = 5 (q == 1 mod 4), symmetric conference matrix C_6 has C_6^2 = 5 I_6!
    H8 = [
        [1, 1, 1, 1, 1, 1, 1, 1],
        [1, -1, 1, -1, 1, -1, 1, -1],
        [1, 1, -1, -1, 1, 1, -1, -1],
        [1, -1, -1, 1, 1, -1, -1, 1],
        [1, 1, 1, 1, -1, -1, -1, -1],
        [1, -1, 1, -1, -1, 1, -1, 1],
        [1, 1, -1, -1, -1, -1, 1, 1],
        [1, -1, -1, 1, -1, 1, 1, -1],
    ]
    # Pick 4 columns of H8 scaled by 1/sqrt(8)
    s = 1.0 / math.sqrt(8.0)
    return [[H8[i][j] * s for j in [0, 1, 2, 7]] for i in range(8)]


def paley_conference_frame_6_3():
    """Exact symmetric Paley conference projection St(6, 3) for q = 5 == 1 mod 4."""
    q = 5
    qr = {(x * x) % q for x in range(1, q)}  # {1, 4}

    def chi(x):
        x %= q
        if x == 0:
            return 0.0
        return 1.0 if x in qr else -1.0

    C = mat_zeros(6, 6)
    for i in range(1, 6):
        C[0][i] = C[i][0] = 1.0
    for i in range(q):
        for j in range(q):
            C[i + 1][j + 1] = chi(i - j)
    # P = (1/2)(I_6 + C / sqrt(5)) is an orthogonal projection of rank 3
    P = mat_add(mat_eye(6), C, 0.5, 0.5 / math.sqrt(5.0))
    ev, V = jacobi_eigh(P)
    assert all(abs(ev[i] - 1.0) < 1e-11 for i in range(3))
    assert all(abs(ev[i]) < 1e-11 for i in range(3, 6))
    return [[V[i][j] for j in range(3)] for i in range(6)]


def verify_theorem2():
    rng = random.Random(202603)

    # 4a. Lemma 5.1 exact identity W_tilde = u u^T - v1 v1^T - v2 v2^T and bound
    for N in [3, 4, 5, 6, 8, 12]:
        pts = [(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(N)]
        W = mat_zeros(N, N)
        u = [0.0] * N
        v1 = [0.0] * N
        v2 = [0.0] * N
        inv_s2 = 1.0 / math.sqrt(2.0)
        s2 = math.sqrt(2.0)
        for i, (xi, yi) in enumerate(pts):
            u[i] = inv_s2 * (xi * xi + yi * yi)
            v1[i] = inv_s2 * (xi * xi - yi * yi)
            v2[i] = s2 * xi * yi
        for i in range(N):
            for j in range(N):
                det_ij = pts[i][0] * pts[j][1] - pts[i][1] * pts[j][0]
                W[i][j] = det_ij * det_ij
                rhs = u[i] * u[j] - v1[i] * v1[j] - v2[i] * v2[j]
                assert abs(W[i][j] - rhs) < 1e-11
        ev, _ = jacobi_eigh(W)
        assert abs(sum(ev)) < 1e-10
        pos_cnt = sum(1 for x in ev if x > 1e-9)
        neg_cnt = sum(1 for x in ev if x < -1e-9)
        assert pos_cnt <= 1 and neg_cnt <= 2
        row_sums = [sum(W[i]) for i in range(N)]
        W1_sq = sum(x * x for x in row_sums)
        Wf_sq = mat_frob_sq(W)
        # Check exact identity w^T A w = ||W 1||^2 - ||W||_F^2
        wAw_direct = 0.0
        for i in range(N):
            for j in range(i + 1, N):
                wAw_direct += W[i][j] * (row_sums[i] + row_sums[j] - 2.0 * W[i][j])
        assert abs(wAw_direct - (W1_sq - Wf_sq)) < 1e-9 * max(1.0, W1_sq)
        w2 = 0.5 * Wf_sq
        assert wAw_direct <= (4.0 * N / 3.0 - 2.0) * w2 + 1e-9 * w2

    # 4b. Theorem 2 global Johnson-graph Rayleigh bound across (n, r) frames
    frames = [
        ("Paley(6,3)", paley_conference_frame_6_3()),
        ("Hadamard(8,4)", paley_conference_frame_8_4()),
    ]
    for n, r in [(4, 2), (5, 2), (5, 3), (6, 2), (6, 3), (7, 3), (8, 4)]:
        O = rand_orthogonal(n, rng)
        Q = [[O[i][j] for j in range(r)] for i in range(n)]
        frames.append((f"Haar({n},{r})", Q))
    for label, Q in frames:
        n, r = len(Q), len(Q[0])
        _, _, rayleigh, min_g = johnson_rayleigh(Q)
        ray_bound = (2.0 / 3.0) * r * (n - r) + (1.0 / 3.0) * r
        f_bound = (2.0 / 3.0) * r * (n - r) + (4.0 / 3.0) * r
        assert rayleigh <= ray_bound + 1e-10, f"Rayleigh failed on {label}"
        assert min_g <= f_bound + 1e-10, f"min_g failed on {label}"

    # 4c. Exact rational check: duality-combined Theorem 2 strictly beats Holden for all n >= 5
    for n in range(5, 31):
        for k in range(2, n - 1):
            m = n - k
            ours = Fraction(2, 3) * k * m + m + Fraction(1, 3) * min(k, m)
            holden = m + Fraction(5, 6) * k * m
            assert ours < holden
            r_ours = Fraction((k + 1) * m) / ours
            r_holden = Fraction((k + 1) * m) / holden
            assert r_ours > r_holden

    print("[PASS] Suite 4: Theorem 2 Rank-3 Plucker-square & Johnson-graph bounds")


# ---------------------------------------------------------------------------
# Suite 5: Section 5.2 Theorem 3 (Exact m=2, weighted (m+1,m), exact (4,2))
# ---------------------------------------------------------------------------


def caratheodory_reduce_m2(Q):
    """Constructive Caratheodory row reduction in Sym_2(R) from Theorem 3 Part 2."""
    n = len(Q)
    assert len(Q[0]) == 2 and n >= 3
    a_rows = [[math.sqrt(n) * Q[i][0], math.sqrt(n) * Q[i][1]] for i in range(n)]
    active = list(range(n))
    weights = {i: 1.0 / n for i in range(n)}

    while len(active) > 3:
        # Take first 4 active rows and find nontrivial gamma in ker of 3x4 matrix
        # whose columns are [a0^2, a0*a1, a1^2]
        four = active[:4]
        M = [
            [a_rows[idx][0] ** 2 for idx in four],
            [a_rows[idx][0] * a_rows[idx][1] for idx in four],
            [a_rows[idx][1] ** 2 for idx in four],
        ]
        # Find nullvector of 3x4 matrix M using 3x3 cofactor minors (exact even if rank < 3)
        gamma = []
        for skip in range(4):
            cols = [c for c in range(4) if c != skip]
            sub = [[M[r][c] for c in cols] for r in range(3)]
            gamma.append(((-1.0) ** skip) * mat_det(sub))
        if max(abs(x) for x in gamma) < 1e-13:
            # Rank <= 2: pick first 3 columns and find nullvector via 2x3 minors
            M2 = [[M[r][c] for c in range(3)] for r in range(2)]
            g3 = [
                M2[0][1] * M2[1][2] - M2[0][2] * M2[1][1],
                -(M2[0][0] * M2[1][2] - M2[0][2] * M2[1][0]),
                M2[0][0] * M2[1][1] - M2[0][1] * M2[1][0],
            ]
            if max(abs(x) for x in g3) < 1e-13:
                # Two rows collinear
                g3 = [1.0, -1.0, 0.0]
            gamma = g3 + [0.0]
        # Orient gamma so sum(gamma) <= 0 (so adding theta*gamma does not increase sum of weights)
        if sum(gamma) > 0.0:
            gamma = [-x for x in gamma]
        # Ensure at least one negative entry (if all >= 0 and sum <= 0, impossible unless gamma = 0)
        neg = [(weights[four[j]] / (-gamma[j]), four[j]) for j in range(4) if gamma[j] < -1e-14]
        assert neg, "Failed to find negative step direction in Caratheodory"
        theta, drop_idx = min(neg)
        for j in range(4):
            weights[four[j]] += theta * gamma[j]
        active = [idx for idx in active if weights[idx] > 1e-13 and idx != drop_idx]

    # Verify invariants: sum w_r a_r a_r^T = I_2 and sum w_r <= 1
    G = mat_zeros(2, 2)
    W_sum = 0.0
    for idx in active:
        w = weights[idx]
        W_sum += w
        a0, a1 = a_rows[idx]
        G[0][0] += w * a0 * a0
        G[0][1] += w * a0 * a1
        G[1][0] += w * a1 * a0
        G[1][1] += w * a1 * a1
    assert mat_max_abs_diff(G, mat_eye(2)) < 1e-9
    assert W_sum <= 1.0 + 1e-9
    assert 2 <= len(active) <= 3
    best = min(
        mat_trace(mat_inv(mat_mul(mat_sub_rows(Q, list(I)), mat_T(mat_sub_rows(Q, list(I))))))
        for I in itertools.combinations(active, 2)
        if abs(mat_det(mat_sub_rows(Q, list(I)))) > 1e-12
    )
    return active, W_sum, best


def verify_theorem3():
    rng = random.Random(202604)

    # 5a. Exact m = 2 sharpness: h-fold repeated Mercedes-Benz frame achieves 4h = (4/3)n
    mb_base = [
        [math.sqrt(2.0 / 3.0) * math.cos(2.0 * math.pi * r / 3.0),
         math.sqrt(2.0 / 3.0) * math.sin(2.0 * math.pi * r / 3.0)]
        for r in range(3)
    ]
    for h in [1, 2, 3, 4]:
        n = 3 * h
        scale = 1.0 / math.sqrt(h)
        Q = [[x * scale for x in mb_base[r]] for r in range(3) for _ in range(h)]
        assert mat_max_abs_diff(mat_mul(mat_T(Q), Q), mat_eye(2)) < 1e-13
        min_g = float("inf")
        for I in itertools.combinations(range(n), 2):
            QI = mat_sub_rows(Q, list(I))
            if abs(mat_det(QI)) < 1e-12:
                continue
            g = mat_trace(mat_inv(mat_mul(QI, mat_T(QI))))
            if g < min_g:
                min_g = g
        assert abs(min_g - 4.0 * h) < 1e-11

    # 5b. Weighted (m+1, m) bound: min ||A_I^{-1}||_F^2 <= (2m/(m+1)) W
    for m in [2, 3, 4, 5]:
        # Regular simplex equality test: v = (m+1)^{-1/2} 1, equal weights w_i = 1
        O = mat_eye(m + 1)
        # Build orthogonal complement of 1 / sqrt(m+1)
        cols = [[1.0 / math.sqrt(m + 1)] * (m + 1)]
        for k in range(m):
            v = [1.0 if i == k else 0.0 for i in range(m + 1)]
            for b in cols:
                dot = sum(v[i] * b[i] for i in range(m + 1))
                v = [v[i] - dot * b[i] for i in range(m + 1)]
            nrm = math.sqrt(sum(x * x for x in v))
            cols.append([x / nrm for x in v])
        U_simp = [[cols[j + 1][i] for j in range(m)] for i in range(m + 1)]
        W = float(m + 1)
        costs = []
        for skip in range(m + 1):
            I = [i for i in range(m + 1) if i != skip]
            UI = mat_sub_rows(U_simp, I)
            costs.append(mat_trace(mat_inv(mat_mul(UI, mat_T(UI)))))
        assert abs(min(costs) - (2.0 * m / (m + 1.0)) * W) < 1e-11

        # Random weighted instances
        for _ in range(5):
            O_r = rand_orthogonal(m + 1, rng)
            U = [[O_r[i][j] for j in range(m)] for i in range(m + 1)]
            ws = [0.2 + 5.0 * rng.random() for _ in range(m + 1)]
            W_tot = sum(ws)
            best = float("inf")
            for skip in range(m + 1):
                I = [i for i in range(m + 1) if i != skip]
                UI = mat_sub_rows(U, I)
                if abs(mat_det(UI)) < 1e-12:
                    continue
                AI = [[UI[r][c] / math.sqrt(ws[I[r]]) for c in range(m)] for r in range(m)]
                c_val = mat_trace(mat_inv(mat_mul(AI, mat_T(AI))))
                if c_val < best:
                    best = c_val
            assert best <= (2.0 * m / (m + 1.0)) * W_tot + 1e-10

    # 5c. Constructive Caratheodory proof of F(n, 2) <= (4/3) n
    for n in [4, 5, 7, 10, 15]:
        O = rand_orthogonal(n, rng)
        Q = [[O[i][j] for j in range(2)] for i in range(n)]
        _, _, best = caratheodory_reduce_m2(Q)
        assert best <= (4.0 / 3.0) * n + 1e-9

    # 5d. Exact (4, 2) golden-ratio witness and Plucker upper-bound algebra
    s5 = math.sqrt(5.0)
    c = (3.0 - s5) / 4.0
    s0 = (1.0 + s5) / 4.0
    b = 1.0 / (2.0 * s0)
    a0 = (1.0 - c / s0) / 2.0
    Q42 = [
        [math.sqrt(a0), 0.0],
        [math.sqrt(a0), 0.0],
        [math.sqrt(b * c), math.sqrt(b * s0)],
        [math.sqrt(b * c), -math.sqrt(b * s0)],
    ]
    assert mat_max_abs_diff(mat_mul(mat_T(Q42), Q42), mat_eye(2)) < 1e-14
    target = 3.0 + s5
    nonsing_costs = []
    for I in itertools.combinations(range(4), 2):
        QI = mat_sub_rows(Q42, list(I))
        if I == (0, 1):
            assert abs(mat_det(QI)) < 1e-15
        else:
            cost = mat_trace(mat_inv(mat_mul(QI, mat_T(QI))))
            assert abs(cost - target) < 1e-13
            nonsing_costs.append(cost)
    assert len(nonsing_costs) == 5

    # Check Plucker upper bound M <= 3 + sqrt(5) on random St(4, 2) frames
    for _ in range(25):
        O = rand_orthogonal(4, rng)
        Q = [[O[i][j] for j in range(2)] for i in range(4)]
        pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
        signed = [
            (mat_det(mat_sub_rows(Q, list(a))), mat_det(mat_sub_rows(Q, list(b))))
            for a, b in pairs
        ]
        # Exact real Plucker relation: p12 p34 - p13 p24 + p14 p23 = 0
        assert (
            abs(
                signed[0][0] * signed[0][1]
                - signed[1][0] * signed[1][1]
                + signed[2][0] * signed[2][1]
            )
            < 1e-12
        )
        _, _, _, min_g = johnson_rayleigh(Q)
        assert min_g <= target + 1e-10

    print("[PASS] Suite 5: Theorem 3 exact m=2, weighted (m+1,m), Caratheodory, exact (4,2)")


# ---------------------------------------------------------------------------
# Suite 6: Section 5.3 & 5.4 Theorem 4 (Finite-L transfer & shell identity)
# ---------------------------------------------------------------------------


def verify_theorem4():
    rng = random.Random(202605)

    # 6a. Exact Eq (5.3): e_{m+1}(L^{[m]}, 1^{[m]}) >= (sqrt(L)/2) e_m(L^{[m]}, 1^{[m]})
    # Checked in exact Fraction arithmetic via 4 * e_{m+1}^2 >= L * e_m^2 for 1 <= L <= m^2
    for m in range(2, 26):
        L_grid = [
            Fraction(1),
            Fraction(2),
            Fraction(4),
            Fraction(m),
            Fraction(m * m, 4),
            Fraction(m * m),
        ]
        for L in L_grid:
            if L < 1 or L > m * m:
                continue
            e_m = sum(
                Fraction(math.comb(m, r) ** 2) * (L ** (m - r)) for r in range(m + 1)
            )
            e_m1 = sum(
                Fraction(math.comb(m, r - 1) * math.comb(m, r)) * (L ** (m - r + 1))
                for r in range(1, m + 1)
            )
            assert 4 * e_m1 * e_m1 >= L * e_m * e_m

    # 6b. Cauchy-interlacing finite-L transfer inequality
    for m, t in [(4, 1), (4, 2), (5, 1), (5, 2), (6, 2)]:
        n = 2 * m
        O = rand_orthogonal(n, rng)
        Q = [[O[i][j] for j in range(m)] for i in range(n)]
        QQT = mat_mul(Q, mat_T(Q))
        # Pick an (m - t)-subset S0 and extend to an m-subset J
        S0 = list(range(m - t))
        J = list(range(m))
        g_S0 = mat_trace(mat_inv(mat_sub(QQT, S0, S0)))
        for L in [2.0, 5.0, 20.0, 100.0]:
            Kinv_JJ = mat_add(
                mat_eye(m), mat_sub(QQT, J, J), 1.0 / L, 1.0 - 1.0 / L
            )
            err = mat_trace(mat_inv(Kinv_JJ))
            assert err <= (L / (L - 1.0)) * g_S0 + t * L + 1e-9

    # 6c. Section 5.4 exact Hamming-shell identity (generic and singular-minor cases)
    for n, m in [(6, 3), (7, 3), (8, 4)]:
        k = n - m
        O = rand_orthogonal(n, rng)
        Q = [[O[i][j] for j in range(m)] for i in range(n)]
        w, Aw, _, _ = johnson_rayleigh(Q)
        subsets = list(itertools.combinations(range(n), m))
        J0 = tuple(range(m))
        I0 = set(range(m, n))
        QJ0 = mat_sub_rows(Q, list(J0))
        QI0 = mat_sub_rows(Q, list(range(m, n)))
        B = mat_mul(QI0, mat_inv(QJ0))
        BTB = mat_mul(mat_T(B), B)
        sig2, _ = jacobi_eigh(BTB)
        s_min = min(k, m)
        e_sig = elem_sym_polys(sig2[:s_min])
        w0 = mat_det(QJ0) ** 2

        weighted_rhs = 0.0
        for t in range(s_min + 1):
            shell = [idx for idx, s in enumerate(subsets) if len(set(s) & I0) == t]
            sum_w = sum(w[idx] for idx in shell)
            sum_Aw = sum(Aw[idx] for idx in shell)
            e_prev = e_sig[t - 1] if t >= 1 else 0.0
            e_cur = e_sig[t]
            e_next = e_sig[t + 1] if t + 1 <= s_min else 0.0
            rhs_Aw = w0 * (
                (k - t + 1) * (m - t + 1) * e_prev
                + t * (k + m - 2 * t) * e_cur
                + (t + 1) ** 2 * e_next
            )
            assert abs(sum_w - w0 * e_cur) < 1e-10
            assert abs(sum_Aw - rhs_Aw) < 1e-9 * max(1.0, rhs_Aw)
            cond_exp = sum(w[idx] * (m + Aw[idx] / w[idx]) for idx in shell if w[idx] > 1e-14) / sum_w
            formula_t = m + rhs_Aw / (w0 * e_cur)
            assert abs(cond_exp - formula_t) < 1e-9 * formula_t
            weighted_rhs += e_cur * formula_t
        assert abs(weighted_rhs / sum(e_sig) - (k + 1) * m) < 1e-9

    # Zero-minor test: B = diag(2, 3) in St(4, 2) has strict inequality in conditional expectation
    s1, s2 = 2.0, 3.0
    Q_diag = [
        [1.0 / math.sqrt(1.0 + s1 * s1), 0.0],
        [0.0, 1.0 / math.sqrt(1.0 + s2 * s2)],
        [s1 / math.sqrt(1.0 + s1 * s1), 0.0],
        [0.0, s2 / math.sqrt(1.0 + s2 * s2)],
    ]
    assert mat_max_abs_diff(mat_mul(mat_T(Q_diag), Q_diag), mat_eye(2)) < 1e-14
    w, Aw, _, _ = johnson_rayleigh(Q_diag)
    subsets = list(itertools.combinations(range(4), 2))
    I0 = {2, 3}
    shell1 = [idx for idx, s in enumerate(subsets) if len(set(s) & I0) == 1]
    w0 = w[0]
    e0, e1, e2 = 1.0, s1 * s1 + s2 * s2, (s1 * s2) ** 2
    sum_Aw1 = sum(Aw[idx] for idx in shell1)
    rhs_Aw1 = w0 * (4.0 * e0 + 2.0 * e1 + 4.0 * e2)
    assert abs(sum_Aw1 - rhs_Aw1) < 1e-12
    cond_exp1 = sum(w[idx] * (2.0 + Aw[idx] / w[idx]) for idx in shell1 if w[idx] > 1e-14) / (w0 * e1)
    upper_t1 = 2.0 + rhs_Aw1 / (w0 * e1)
    assert cond_exp1 < upper_t1 - 1.0  # strict drop when zero minors occur

    print("[PASS] Suite 6: Theorem 4 exact Eq (5.3), Cauchy interlacing, and shell identity")


def main():
    assert __debug__ and sys.flags.optimize == 0
    verify_section2()
    verify_constants_and_margins()
    verify_section4_regime1()
    verify_theorem2()
    verify_theorem3()
    verify_theorem4()
    print("ALL VERIFICATION SUITES PASSED.")


if __name__ == "__main__":
    main()
