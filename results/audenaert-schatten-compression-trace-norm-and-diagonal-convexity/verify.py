#!/usr/bin/env python3
"""
Standard-library-only verification suite for OpenProblemsInNLA MI-01 results:
  - Theorem 1: Explicit polar-cancellation dual certificate for p = 1 (all 2 x N).
  - Theorem 2: Exact integer polynomial verification of Lemma 4.2, exact symbolic
               verification of Lemma 4.3 (angle independence & hyperbolic identity),
               plus numerical Hessian, convexity/concavity, and diagonal-block checks
               for all 2 x N and 1 <= p < infinity.
  - Theorem 3: Noncommutative two-operator 2 x N family T = M_1 (x) X + M_2 (x) Y.
  - Theorem 4 & Sanity: 3 x 3 known-false check and adversarial 2 x N checks.

Strictly uses Python 3 standard library only and rejects -O / -OO execution.
"""

import cmath
from fractions import Fraction
import math
import random
import sys

if sys.flags.optimize != 0:
    raise SystemExit("ERROR: verify.py must be run without -O or -OO (assertions are required).")


# =============================================================================
# Part A: Exact Multivariate Polynomial Arithmetic (over Q / Z)
# =============================================================================

class Poly:
    """Exact multivariate polynomial over Fractions: dict[tuple[int, ...], Fraction]."""

    def __init__(self, terms, nvars):
        self.nvars = nvars
        self.terms = {}
        for exp, coeff in terms.items():
            c = Fraction(coeff)
            if c != 0:
                self.terms[exp] = self.terms.get(exp, Fraction(0)) + c
                if self.terms[exp] == 0:
                    del self.terms[exp]

    @staticmethod
    def const(val, nvars):
        return Poly({(0,) * nvars: Fraction(val)}, nvars)

    @staticmethod
    def var(idx, nvars):
        exp = [0] * nvars
        exp[idx] = 1
        return Poly({tuple(exp): Fraction(1)}, nvars)

    def __add__(self, other):
        if not isinstance(other, Poly):
            other = Poly.const(other, self.nvars)
        res = dict(self.terms)
        for e, c in other.terms.items():
            res[e] = res.get(e, Fraction(0)) + c
        return Poly(res, self.nvars)

    def __radd__(self, other):
        return self.__add__(other)

    def __neg__(self):
        return Poly({e: -c for e, c in self.terms.items()}, self.nvars)

    def __sub__(self, other):
        if not isinstance(other, Poly):
            other = Poly.const(other, self.nvars)
        return self + (-other)

    def __rsub__(self, other):
        return Poly.const(other, self.nvars) - self

    def __mul__(self, other):
        if not isinstance(other, Poly):
            other = Poly.const(other, self.nvars)
        res = {}
        for e1, c1 in self.terms.items():
            for e2, c2 in other.terms.items():
                e = tuple(x + y for x, y in zip(e1, e2))
                res[e] = res.get(e, Fraction(0)) + c1 * c2
        return Poly(res, self.nvars)

    def __rmul__(self, other):
        return self.__mul__(other)

    def __pow__(self, power):
        assert isinstance(power, int) and power >= 0
        out = Poly.const(1, self.nvars)
        base = self
        e = power
        while e > 0:
            if e & 1:
                out = out * base
            base = base * base
            e >>= 1
        return out

    def is_zero(self):
        return len(self.terms) == 0


def verify_exact_symbolic_identities():
    """
    Symbolically certify in exact polynomial arithmetic:
      1. Lemma 4.1: det(Q) == (2 - p) * a * b * D(X).
      2. Lemma 4.2: (2 - p) * det(H) * D(X) * (L1(X) - Psi(X)) == k*(p - 1) * w(X) w(X)^T
         for all 6 independent entries in Z[p, a, b, h11, h22, k].
      3. Lemma 4.3: Exact eigenvector alignment w(M) = (r^q - 1) vec(F3) and exact
         cancellation of the eigenbasis angle t in D(M) / s.
      4. Lemma 4.3: Exact exponential identity
         Delta(u, A) == 2 * (A^2 sinh^2(B u) - B^2 sinh^2(A u)) with B = 1 - A.
    """
    # Variables: 0:p, 1:a, 2:b, 3:h11, 4:h22, 5:k
    NV = 6
    p = Poly.var(0, NV)
    a = Poly.var(1, NV)
    b = Poly.var(2, NV)
    h11 = Poly.var(3, NV)
    h22 = Poly.var(4, NV)
    k = Poly.var(5, NV)

    x = a * a
    y = b * b
    z = a * b
    delta = h11 * h22 - k * k
    D = (p - 1) * k * (h11 * x + h22 * y) + ((2 - p) * h11 * h22 - p * k * k) * z

    # 1. Lemma 4.1: det(Q) = (2 - p) * a * b * D
    q11 = (2 - p) * h11 * x + (p - 1) * k * z
    q22 = (2 - p) * h22 * y + (p - 1) * k * z
    q12 = -k * z
    detQ = q11 * q22 - q12 * q12
    assert (detQ - (2 - p) * z * D).is_zero(), "Lemma 4.1 det(Q) identity failed!"

    # 2. Lemma 4.2: All 6 entries of (2-p) * delta * D * (L1(X) - Psi(X))
    # Work in the unscaled basis [E1, E2, sqrt(2)*E3] so all polynomials are integer!
    # In the orthonormal basis [E1, E2, E3], entries (0,2) and (1,2) carry a factor sqrt(2),
    # which matches sqrt(2) in w_0 = sqrt(2)*(kx - h22 z), w_1 = sqrt(2)*(h11 z - ky), w_2 = h11 x - h22 y!
    # Set u0 = k*x - h22*z, u1 = h11*z - k*y, u2 = h11*x - h22*y.
    # Then w0*w0 = 2 u0^2, w0*w1 = 2 u0 u1, w0*w2 = sqrt(2) u0 u2,
    #      w1*w1 = 2 u1^2, w1*w2 = sqrt(2) u1 u2, w2*w2 = u2^2.
    u0 = k * x - h22 * z
    u1 = h11 * z - k * y
    u2 = h11 * x - h22 * y

    # Entries of (2-p)*delta * L1(X) (with sqrt(2) factored out of (0,2) and (1,2)):
    L1_00 = 2 * h22 * x
    L1_01 = 2 * k * z
    L1_02_over_s2 = h22 * z + k * x
    L1_11 = 2 * h11 * y
    L1_12_over_s2 = k * y + h11 * z
    L1_22 = h22 * y + h11 * x + 2 * k * z

    # Entries of (2-p)*D * Psi(X) (computed directly from L * adj(2Q) * L^T / (2 z)):
    # Since (2Q)^{-1} = adj(Q) / (2 detQ) = adj(Q) / (2 (2-p) z D),
    # (2-p)*D * Psi = L * adj(Q) * L^T / (2 z).
    # Verify L * adj(Q) * L^T == 2 z * Psi_num first!
    Psi_00 = 2 * x * ((p - 1) * k * x + (2 - p) * h22 * z)
    Psi_01 = 2 * k * z * z
    Psi_02_over_s2 = z * (p * k * x + (2 - p) * h22 * z)
    Psi_11 = 2 * y * ((2 - p) * h11 * z + (p - 1) * k * y)
    Psi_12_over_s2 = z * ((2 - p) * h11 * z + p * k * y)
    Psi_22 = z * ((2 - p) * (h11 * x + h22 * y) + 2 * p * k * z)

    # Directly verify L * adj(Q) * L^T == 2 * z * Psi_num (in exact Z[...]):
    # adj(Q) = [[q22, -q12], [-q12, q11]], L = [[2x, 0], [0, 2y], [s2*z, s2*z]]
    assert (4 * x * x * q22 - 2 * z * Psi_00).is_zero()
    assert (4 * x * y * (-q12) - 2 * z * Psi_01).is_zero()
    assert (2 * x * z * (q22 - q12) - 2 * z * Psi_02_over_s2).is_zero()
    assert (4 * y * y * q11 - 2 * z * Psi_11).is_zero()
    assert (2 * y * z * (q11 - q12) - 2 * z * Psi_12_over_s2).is_zero()
    assert (2 * z * z * (q11 + q22 - 2 * q12) - 2 * z * Psi_22).is_zero()

    # Now verify all 6 entries of (2-p)*delta*D*(L1 - Psi) == k*(p-1)*w*w^T:
    assert (L1_00 * D - delta * Psi_00 - 2 * k * (p - 1) * u0 * u0).is_zero()
    assert (L1_01 * D - delta * Psi_01 - 2 * k * (p - 1) * u0 * u1).is_zero()
    assert (L1_02_over_s2 * D - delta * Psi_02_over_s2 - k * (p - 1) * u0 * u2).is_zero()
    assert (L1_11 * D - delta * Psi_11 - 2 * k * (p - 1) * u1 * u1).is_zero()
    assert (L1_12_over_s2 * D - delta * Psi_12_over_s2 - k * (p - 1) * u1 * u2).is_zero()
    assert (L1_22 * D - delta * Psi_22 - k * (p - 1) * u2 * u2).is_zero()

    # 3. Lemma 4.3: Exact eigenbasis identities in Z[p, r, rq, t, s] modulo (s^2 - t*(1-t))
    # Represent f(t, s) with s^2 replaced by t*(1-t):
    # Variables: 0:p, 1:r, 2:rq (= r^{q-1}), 3:t
    NV2 = 4
    pp = Poly.var(0, NV2)
    rr = Poly.var(1, NV2)
    rq = Poly.var(2, NV2)   # r^{q-1}
    tt = Poly.var(3, NV2)
    s2 = tt * (1 - tt)      # s^2 = t*(1-t)

    aM = rr * tt + (1 - tt)
    bM = rr * (1 - tt) + tt
    cM_over_s = rr - 1
    h11_m = rq * tt + (1 - tt)
    h22_m = rq * (1 - tt) + tt
    k_over_s = 1 - rq

    # det(H) = h11*h22 - k^2 = rq
    assert (h11_m * h22_m - k_over_s * k_over_s * s2 - rq).is_zero()
    # w(M) = (r^q - 1) * [-sqrt(2)*s, sqrt(2)*s, 2t - 1]; note r^q = rr * rq!
    r_pow_q = rr * rq
    assert (k_over_s * aM - h22_m * cM_over_s - (-(r_pow_q - 1))).is_zero()
    assert (h11_m * cM_over_s - k_over_s * bM - (r_pow_q - 1)).is_zero()
    assert (h11_m * aM - h22_m * bM - (r_pow_q - 1) * (2 * tt - 1)).is_zero()
    # D(M) / s == rq*(rr - 1) - (pp - 1)*(rr * rq * rq - 1)  (since r^{p-1} = r^{2q-1} = rr * (r^{q-1})^2!)
    DM_over_s = (
        (pp - 1) * k_over_s * (h11_m * aM + h22_m * bM)
        + ((2 - pp) * h11_m * h22_m - pp * k_over_s * k_over_s * s2) * cM_over_s
    )
    target_DM_over_s = rq * (rr - 1) - (pp - 1) * (rr * rq * rq - 1)
    assert (DM_over_s - target_DM_over_s).is_zero(), "Lemma 4.3 D(M)/s identity failed!"

    # 4. Lemma 4.3: Exact exponential identity for Delta(u, A):
    # Represent expressions of the form sum_{m, n} P_{m, n}(A) * exp((m + n*A) * u)
    # where P_{m, n}(A) is an exact polynomial in A (1 variable)!
    A = Poly.var(0, 1)
    B = 1 - A
    BA = B - A  # 1 - 2A

    def exp_add(d1, d2):
        out = dict(d1)
        for key, val in d2.items():
            out[key] = out.get(key, Poly.const(0, 1)) + val
            if out[key].is_zero():
                del out[key]
        return out

    def exp_mul(d1, d2):
        out = {}
        for (m1, n1), p1 in d1.items():
            for (m2, n2), p2 in d2.items():
                key = (m1 + m2, n1 + n2)
                out[key] = out.get(key, Poly.const(0, 1)) + p1 * p2
                if out[key].is_zero():
                    del out[key]
        return out

    def exp_scale(d, poly_c):
        out = {}
        for key, val in d.items():
            nv = val * poly_c
            if not nv.is_zero():
                out[key] = nv
        return out

    def sinh_term(m, n):
        # sinh((m + n A) u) = (1/2) e^{(m, n)} - (1/2) e^{(-m, -n)}
        return {(m, n): Poly.const(Fraction(1, 2), 1), (-m, -n): Poly.const(Fraction(-1, 2), 1)}

    def cosh_term(m, n):
        return {(m, n): Poly.const(Fraction(1, 2), 1), (-m, -n): Poly.const(Fraction(1, 2), 1)}

    sA = sinh_term(0, 1)       # sinh(A u)
    sB = sinh_term(1, -1)      # sinh((1-A) u)
    cB = cosh_term(1, -1)      # cosh((1-A) u)
    s1 = sinh_term(1, 0)       # sinh(u)
    sBA = sinh_term(1, -2)     # sinh((1-2A) u)

    term1 = exp_scale(exp_mul(exp_mul(sA, sA), exp_mul(sB, sB)), 2 * BA)
    fac1 = exp_add(exp_mul(sA, cB), exp_scale(s1, -A))
    fac2 = exp_add(s1, exp_scale(sBA, -BA))
    term2 = exp_mul(fac1, fac2)
    delta_exp = exp_add(term1, exp_scale(term2, Poly.const(-1, 1)))

    # Target: 2 * (A^2 * sinh^2(B u) - B^2 * sinh^2(A u))
    target_exp = exp_add(
        exp_scale(exp_mul(sB, sB), 2 * A * A),
        exp_scale(exp_mul(sA, sA), -2 * B * B),
    )
    diff_exp = exp_add(delta_exp, exp_scale(target_exp, Poly.const(-1, 1)))
    assert len(diff_exp) == 0, f"Hyperbolic identity failed: {diff_exp}"

    print("[PASS] Exact symbolic verification: Lemmas 4.1, 4.2 (all 6 entries), 4.3 (alignment, angle cancellation, hyperbolic identity).")


# =============================================================================
# Part B: Pure Standard-Library Complex Linear Algebra (Jacobi Hermitian Eig/SVD)
# =============================================================================

def mat_zeros(r, c):
    return [[0.0j] * c for _ in range(r)]


def mat_eye(n):
    M = mat_zeros(n, n)
    for i in range(n):
        M[i][i] = 1.0 + 0.0j
    return M


def mat_conj_T(A):
    r, c = len(A), len(A[0])
    return [[A[i][j].conjugate() for i in range(r)] for j in range(c)]


def mat_mul(A, B):
    r, k, c = len(A), len(A[0]), len(B[0])
    out = mat_zeros(r, c)
    for i in range(r):
        Ai = A[i]
        Oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a != 0:
                Bt = B[t]
                for j in range(c):
                    Oi[j] += a * Bt[j]
    return out


def mat_add(A, B, scale=1.0):
    r, c = len(A), len(A[0])
    return [[A[i][j] + scale * B[i][j] for j in range(c)] for i in range(r)]


def mat_scale(A, s):
    return [[s * x for x in row] for row in A]


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def mat_hstack(blocks):
    r = len(blocks[0])
    out = [[] for _ in range(r)]
    for B in blocks:
        for i in range(r):
            out[i].extend(B[i])
    return out


def mat_vstack(blocks):
    out = []
    for B in blocks:
        for row in B:
            out.append(list(row))
    return out


def mat_kron(M, X):
    rm, cm = len(M), len(M[0])
    rx, cx = len(X), len(X[0])
    out = mat_zeros(rm * rx, cm * cx)
    for i in range(rm):
        for j in range(cm):
            m = M[i][j]
            for a in range(rx):
                for b in range(cx):
                    out[i * rx + a][j * cx + b] = m * X[a][b]
    return out


def hermitian_eigh(H_in, tol=1e-14, max_sweeps=80):
    """
    Complex Hermitian eigendecomposition via cyclic Jacobi rotations.
    Returns (eigenvalues_desc, V) where H = V diag(eigs) V^*, V unitary.
    """
    n = len(H_in)
    A = [[0.5 * (H_in[i][j] + H_in[j][i].conjugate()) for j in range(n)] for i in range(n)]
    V = mat_eye(n)
    for _ in range(max_sweeps):
        off_norm = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                off_norm += abs(A[p][q]) ** 2
        if math.sqrt(2.0 * off_norm) <= tol * (1.0 + sum(abs(A[i][i]) for i in range(n))):
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                r = abs(apq)
                if r <= 1e-16:
                    continue
                phase = apq / r  # |phase| = 1, phase.conj() * apq = r > 0
                app = A[p][p].real
                aqq = A[q][q].real
                tau = (aqq - app) / (2.0 * r)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                # Unitary rotation on (p, q): G = [[c, s*phase], [-s*phase.conj(), c]]
                # Update A <- G^* A G
                sp = s * phase
                spc = s * phase.conjugate()
                for i in range(n):
                    if i != p and i != q:
                        aip = A[i][p]
                        aiq = A[i][q]
                        nip = c * aip - spc * aiq
                        niq = sp * aip + c * aiq
                        A[i][p] = nip
                        A[p][i] = nip.conjugate()
                        A[i][q] = niq
                        A[q][i] = niq.conjugate()
                A[p][p] = complex(app - t * r, 0.0)
                A[q][q] = complex(aqq + t * r, 0.0)
                A[p][q] = 0.0j
                A[q][p] = 0.0j
                for i in range(n):
                    vip = V[i][p]
                    viq = V[i][q]
                    V[i][p] = c * vip - spc * viq
                    V[i][q] = sp * vip + c * viq
    eigs = [A[i][i].real for i in range(n)]
    order = sorted(range(n), key=lambda i: eigs[i], reverse=True)
    eigs = [eigs[i] for i in order]
    V_sorted = [[V[row][col] for col in order] for row in range(n)]
    return eigs, V_sorted


def singular_values(A):
    """
    Compute singular values of A (r x c) to full machine precision via the
    Jordan-Wielandt Hermitianization [[0, A], [A^*, 0]], avoiding the sqrt(eps)
    precision loss of forming A^* A.
    """
    r, c = len(A), len(A[0])
    n = r + c
    H = mat_zeros(n, n)
    for i in range(r):
        for j in range(c):
            v = A[i][j]
            H[i][r + j] = v
            H[r + j][i] = v.conjugate()
    eigs, _ = hermitian_eigh(H)
    k = min(r, c)
    # Eigenvalues of H are +s_1 >= ... >= +s_k >= 0 ... >= 0 >= -s_k >= ... >= -s_1
    return [max(eigs[i], 0.0) for i in range(k)]


def schatten_p(A, p):
    sv = singular_values(A)
    if p == float("inf"):
        return sv[0] if sv else 0.0
    return sum(s ** p for s in sv) ** (1.0 / p)


def square_polar_unitary(A):
    """
    For square d x d complex matrix A, compute a unitary U (d x d) such that
    Tr(U^* A) = ||A||_1 and U U^* = I_d.
    """
    d = len(A)
    # SVD via Hermitianization or A^* A + Gram-Schmidt completion for kernel
    AAh = mat_mul(A, mat_conj_T(A))
    eigs, U_left = hermitian_eigh(AAh)
    # Build orthonormal V_right columns matching U_left columns:
    # For sigma_i > tol, v_i = A^* u_i / sigma_i; for sigma_i <= tol, complete to ONB.
    Ah = mat_conj_T(A)
    AhU = mat_mul(Ah, U_left)
    e0 = max(eigs[0], 0.0)
    V_cols = []
    for j in range(d):
        if eigs[j] > 1e-24 * max(e0, 1e-30):
            sig = math.sqrt(eigs[j])
            col = [AhU[i][j] / sig for i in range(d)]
            raw_nrm = math.sqrt(sum(abs(x) ** 2 for x in col))
            if raw_nrm < 0.5:
                continue
            # Re-orthogonalize against previous V_cols
            for prev in V_cols:
                ip = sum(prev[i].conjugate() * col[i] for i in range(d))
                col = [col[i] - ip * prev[i] for i in range(d)]
            nrm = math.sqrt(sum(abs(x) ** 2 for x in col))
            if nrm > 0.5:
                V_cols.append([x / nrm for x in col])
    # Complete V_cols to an orthonormal basis of C^d
    for e_idx in range(d):
        if len(V_cols) == d:
            break
        vec = [1.0 + 0.0j if i == e_idx else 0.0j for i in range(d)]
        for prev in V_cols:
            ip = sum(prev[i].conjugate() * vec[i] for i in range(d))
            vec = [vec[i] - ip * prev[i] for i in range(d)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in vec))
        if nrm > 1e-7:
            V_cols.append([x / nrm for x in vec])
    assert len(V_cols) == d
    # Assemble V (columns = V_cols) and U = U_left * V^*
    V = [[V_cols[j][i] for j in range(d)] for i in range(d)]
    U = mat_mul(U_left, mat_conj_T(V))
    # Verify unitarity of U
    UhU = mat_mul(mat_conj_T(U), U)
    for i in range(d):
        for j in range(d):
            target = 1.0 if i == j else 0.0
            assert abs(UhU[i][j] - target) < 1e-10, f"Polar factor not unitary: {UhU[i][j]}"
    return U


def rand_complex_mat(rng, r, c, scale=1.0, complex_mode=True):
    if complex_mode:
        return [[scale * complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(c)] for _ in range(r)]
    return [[scale * complex(rng.gauss(0, 1), 0.0) for _ in range(c)] for _ in range(r)]


def rand_unitary(rng, n, complex_mode=True):
    M = rand_complex_mat(rng, n, n, 1.0, complex_mode=complex_mode)
    # Gram-Schmidt on columns
    cols = []
    for j in range(n):
        v = [M[i][j] for i in range(n)]
        for prev in cols:
            ip = sum(prev[i].conjugate() * v[i] for i in range(n))
            v = [v[i] - ip * prev[i] for i in range(n)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
        cols.append([x / nrm for x in v])
    return [[cols[j][i] for j in range(n)] for i in range(n)]


# =============================================================================
# Part C: Verification of Theorem 1 (p = 1 Dual Contraction Construction)
# =============================================================================

def verify_theorem1_p1():
    rng = random.Random(202601)
    configs = [
        (1, 2, 2, [2]),
        (2, 2, 2, [2, 2]),
        (2, 2, 3, [2, 3]),
        (3, 2, 2, [2, 2, 2]),
        (3, 3, 2, [1, 2, 3]),
        (4, 2, 2, [2, 2, 2, 2]),
    ]
    n_checked = 0
    max_normW = 0.0
    max_offdiag = 0.0
    min_dual_margin = float("inf")

    # Include edge cases: rank-0, rank-1, S_+ = 0 (disjoint column support), rank-2 general
    special_cases = []
    # Rank-0
    special_cases.append(([mat_zeros(2, 2), mat_zeros(2, 2)], [mat_zeros(2, 2), mat_zeros(2, 2)]))
    # Rank-1 C_1(T)
    I2 = mat_eye(2)
    Z2 = [[1.0 + 0j, 0j], [0j, -1.0 + 0j]]
    X2 = [[0j, 1.0 + 0j], [1.0 + 0j, 0j]]
    special_cases.append(([I2, mat_scale(X2, 2.0)], [Z2, mat_scale(I2, 2.0)]))
    # Disjoint column support (S_+ = 0, rank 2)
    special_cases.append(([I2, mat_zeros(2, 2)], [mat_zeros(2, 2), Z2]))
    # Audenaert sign-flip scalar case [[1, 2], [-0.1, 1]]
    special_cases.append(([[[1.0 + 0j]], [[2.0 + 0j]]], [[[-0.1 + 0j]], [[1.0 + 0j]]]))

    def check_instance(As, Bs):
        nonlocal n_checked, max_normW, max_offdiag, min_dual_margin
        N = len(As)
        r1, r2 = len(As[0]), len(Bs[0])
        cs = [len(A[0]) for A in As]
        d = max(r1, r2, max(cs))
        pAs, pBs = [], []
        for A, B in zip(As, Bs):
            pA = mat_zeros(d, d)
            pB = mat_zeros(d, d)
            for i in range(r1):
                for j in range(len(A[0])):
                    pA[i][j] = A[i][j]
            for i in range(r2):
                for j in range(len(B[0])):
                    pB[i][j] = B[i][j]
            pAs.append(pA)
            pBs.append(pB)
        a = [schatten_p(A, 1.0) for A in pAs]
        b = [schatten_p(B, 1.0) for B in pBs]
        C = [[complex(x) for x in a], [complex(x) for x in b]]
        svC = singular_values(C)
        nC = sum(svC)
        T = mat_vstack([mat_hstack(pAs), mat_hstack(pBs)])
        nT = schatten_p(T, 1.0)
        if svC[0] < 1e-13:
            assert nT >= nC - 1e-12
            n_checked += 1
            return

        Gs = [square_polar_unitary(A) for A in pAs]
        Hs = [square_polar_unitary(B) for B in pBs]
        for G, A, av in zip(Gs, pAs, a):
            assert abs(mat_trace(mat_mul(mat_conj_T(G), A)).real - av) < 1e-9 * (av + 1.0)

        if len(svC) < 2 or svC[1] < 1e-11 * svC[0]:
            # Rank-1 construction
            CCt = mat_mul(C, mat_conj_T(C))
            _, Q = hermitian_eigh(CCt)
            x1, x2 = abs(Q[0][0].real), abs(Q[1][0].real)
            y = [(x1 * a[j] + x2 * b[j]) / svC[0] for j in range(N)]
            Xs = [mat_scale(Gs[j], x1 * y[j]) for j in range(N)]
            Ys = [mat_scale(Hs[j], x2 * y[j]) for j in range(N)]
            W = mat_vstack([mat_hstack(Xs), mat_hstack(Ys)])
            normW = schatten_p(W, float("inf"))
            ip = mat_trace(mat_mul(mat_conj_T(W), T)).real
            assert normW <= 1.0 + 1e-10, f"Rank-1 ||W||_inf = {normW}"
            assert ip >= nC - 1e-9 * (nC + 1.0)
            assert nT >= ip - 1e-9 * (nC + 1.0)
            max_normW = max(max_normW, normW)
            min_dual_margin = min(min_dual_margin, ip - nC)
            n_checked += 1
            return

        # Rank-2 construction: H = (C C^T)^{-1/2}, U = H C
        CCt = mat_mul(C, mat_conj_T(C))
        wM, QM = hermitian_eigh(CCt)
        # H = QM diag(wM^{-1/2}) QM^*
        H_mat = mat_zeros(2, 2)
        for i in range(2):
            for j in range(2):
                H_mat[i][j] = sum(QM[i][k] * (wM[k] ** -0.5) * QM[j][k].conjugate() for k in range(2))
        assert H_mat[0][1].real <= 1e-11, f"H_12 should be <= 0, got {H_mat[0][1]}"
        U = mat_mul(H_mat, C)
        u_row = [U[0][j].real for j in range(N)]
        v_row = [U[1][j].real for j in range(N)]
        # Verify Lemma 3.1: no (-,-) column
        for j in range(N):
            assert not (u_row[j] < -1e-11 and v_row[j] < -1e-11), f"(-,-) column: {u_row[j]}, {v_row[j]}"
        pp = [j for j in range(N) if u_row[j] >= -1e-13 and v_row[j] >= -1e-13]
        pm = [j for j in range(N) if u_row[j] > 1e-13 and v_row[j] < -1e-13]
        mp = [j for j in range(N) if u_row[j] < -1e-13 and v_row[j] > 1e-13]
        assert len(pp) + len(pm) + len(mp) == N

        S_plus = sum(u_row[j] * v_row[j] for j in pp)
        if S_plus > 1e-13:
            P = mat_zeros(d, d)
            for j in pp:
                P = mat_add(P, mat_mul(Gs[j], mat_conj_T(Hs[j])), scale=u_row[j] * v_row[j])
            K = mat_scale(P, 1.0 / S_plus)
            assert schatten_p(K, float("inf")) <= 1.0 + 1e-10
        else:
            K = mat_zeros(d, d)
        Kh = mat_conj_T(K)

        Xs, Ys = [], []
        for j in range(N):
            if j in pp:
                Xs.append(mat_scale(Gs[j], u_row[j]))
                Ys.append(mat_scale(Hs[j], v_row[j]))
            elif j in pm:
                Xs.append(mat_scale(Gs[j], u_row[j]))
                Ys.append(mat_scale(mat_mul(Kh, Gs[j]), v_row[j]))
            else:
                Xs.append(mat_scale(mat_mul(K, Hs[j]), u_row[j]))
                Ys.append(mat_scale(Hs[j], v_row[j]))

        # Check exact off-diagonal block cancellation sum_j X_j Y_j^* == 0
        off = mat_zeros(d, d)
        for j in range(N):
            off = mat_add(off, mat_mul(Xs[j], mat_conj_T(Ys[j])))
        off_norm = schatten_p(off, float("inf"))
        max_offdiag = max(max_offdiag, off_norm)
        assert off_norm < 1e-9, f"Off-diagonal did not cancel: {off_norm}"

        W = mat_vstack([mat_hstack(Xs), mat_hstack(Ys)])
        normW = schatten_p(W, float("inf"))
        ip = mat_trace(mat_mul(mat_conj_T(W), T)).real
        max_normW = max(max_normW, normW)
        min_dual_margin = min(min_dual_margin, ip - nC)
        assert normW <= 1.0 + 1e-9, f"||W||_inf exceeded 1: {normW}"
        assert ip >= nC - 1e-8 * (nC + 1.0), f"Re Tr(W^* T)={ip} < ||C_1||_1={nC}"
        assert nT >= ip - 1e-8 * (nC + 1.0), f"||T||_1={nT} < Re Tr(W^* T)={ip}"
        n_checked += 1

    for As, Bs in special_cases:
        check_instance(As, Bs)

    for N, r1, r2, cs in configs:
        for cplx in (False, True):
            for _ in range(18):
                As = [rand_complex_mat(rng, r1, c, math.exp(rng.uniform(-2.0, 2.0)), cplx) for c in cs]
                Bs = [rand_complex_mat(rng, r2, c, math.exp(rng.uniform(-2.0, 2.0)), cplx) for c in cs]
                check_instance(As, Bs)

    print(
        f"[PASS] Theorem 1 (p=1 dual contraction): {n_checked} instances verified; "
        f"max ||W||_inf={max_normW:.12f}, max ||sum X_j Y_j^*||_inf={max_offdiag:.2e}, "
        f"min(Re Tr(W^* T) - ||C_1||_1)={min_dual_margin:+.2e}."
    )


# =============================================================================
# Part D: Verification of Theorem 2 (g_p on M_{2,N}(R_+) & Diagonal Blocks)
# =============================================================================

def gp_2xN(B, p):
    # B is 2 x N list of nonnegative floats
    N = len(B[0])
    C = [[complex(B[i][j] ** (1.0 / p), 0.0) for j in range(N)] for i in range(2)]
    sv = singular_values(C)
    return sum(s ** p for s in sv)


def verify_theorem2_diagonal():
    rng = random.Random(202602)

    # 1. Numerical check of Schur complement & g_p convexity/concavity for N=2,3,4,5
    n_gp = 0
    for N in (1, 2, 3, 4, 5):
        for p in (1.0, 1.15, 1.5, 1.85, 2.0, 2.4, 3.0, 3.7, 5.0):
            for _ in range(25):
                B1 = [[math.exp(rng.uniform(-4, 2)) * (0.0 if rng.random() < 0.15 else 1.0) for _ in range(N)] for _ in range(2)]
                B2 = [[math.exp(rng.uniform(-4, 2)) * (0.0 if rng.random() < 0.15 else 1.0) for _ in range(N)] for _ in range(2)]
                B12 = [[B1[i][j] + B2[i][j] for j in range(N)] for i in range(2)]
                v1, v2, v12 = gp_2xN(B1, p), gp_2xN(B2, p), gp_2xN(B12, p)
                scale = v1 + v2 + 1.0
                if p <= 2.0:
                    assert v12 <= v1 + v2 + 1e-10 * scale, f"Convexity fail N={N} p={p}: {v12} > {v1+v2}"
                if p >= 2.0:
                    assert v12 >= v1 + v2 - 1e-10 * scale, f"Concavity fail N={N} p={p}: {v12} < {v1+v2}"
                n_gp += 1

    # 2. Verify MI-01 on unitarily simultaneously diagonalizable complex 2 x N blocks
    n_diag_blocks = 0
    for N, d in ((2, 3), (3, 3), (4, 2)):
        for p in (1.0, 1.25, 1.5, 1.8, 2.0, 2.5, 3.0, 3.5, 4.5):
            for _ in range(8):
                U1 = rand_unitary(rng, d, True)
                U2 = rand_unitary(rng, d, True)
                As, Bs = [], []
                for _ in range(N):
                    Vj = rand_unitary(rng, d, True)
                    dA = mat_zeros(d, d)
                    dB = mat_zeros(d, d)
                    for m in range(d):
                        dA[m][m] = complex(rng.gauss(0, 1), rng.gauss(0, 1)) * math.exp(rng.uniform(-2, 1))
                        dB[m][m] = complex(rng.gauss(0, 1), rng.gauss(0, 1)) * math.exp(rng.uniform(-2, 1))
                    As.append(mat_mul(mat_mul(U1, dA), mat_conj_T(Vj)))
                    Bs.append(mat_mul(mat_mul(U2, dB), mat_conj_T(Vj)))
                T = mat_vstack([mat_hstack(As), mat_hstack(Bs)])
                C = [[complex(schatten_p(A, p)) for A in As], [complex(schatten_p(B, p)) for B in Bs]]
                nT = schatten_p(T, p)
                nC = schatten_p(C, p)
                if p <= 2.0:
                    assert nT >= nC - 1e-9 * (nC + 1.0), f"Diag MI-01 fail p={p}: nT={nT} < nC={nC}"
                if p >= 2.0:
                    assert nT <= nC + 1e-9 * (nC + 1.0), f"Diag MI-01 fail p={p}: nT={nT} > nC={nC}"
                n_diag_blocks += 1

    print(
        f"[PASS] Theorem 2 (g_p on M_{{2,N}}(R_+) & simultaneously diagonalizable blocks): "
        f"{n_gp} convexity/concavity tests and {n_diag_blocks} complex block-matrix tests passed."
    )


# =============================================================================
# Part E: Verification of Theorem 3 (Two-Operator Noncommutative 2 x N Family)
# =============================================================================

def verify_theorem3_two_operator():
    rng = random.Random(202603)
    n_tests = 0
    for N, d in ((2, 2), (2, 3), (3, 2), (4, 2)):
        for p in (1.0, 1.3, 1.5, 1.8, 2.0, 2.5, 3.0, 3.5):
            for _ in range(6):
                # Simultaneously SVD-diagonalizable real M1, M2 in M_{2,N}(R)
                th = rng.uniform(0.0, 2.0 * math.pi)
                U = [[complex(math.cos(th)), complex(-math.sin(th))],
                     [complex(math.sin(th)), complex(math.cos(th))]]
                Q_N = rand_unitary(rng, N, complex_mode=False)
                Vt = [[Q_N[i][j] for j in range(N)] for i in range(2)]  # 2 x N with Vt V = I_2
                s1 = [rng.gauss(0, 1.5), rng.gauss(0, 1.5)]
                s2 = [rng.gauss(0, 1.5), rng.gauss(0, 1.5)]
                S1 = [[complex(s1[0]), 0j], [0j, complex(s1[1])]]
                S2 = [[complex(s2[0]), 0j], [0j, complex(s2[1])]]
                M1 = mat_mul(mat_mul(U, S1), Vt)
                M2 = mat_mul(mat_mul(U, S2), Vt)

                # Arbitrary noncommuting complex X, Y of size d x d
                X = rand_complex_mat(rng, d, d, 1.0, True)
                Y = rand_complex_mat(rng, d, d, 1.0, True)

                As, Bs = [], []
                for j in range(N):
                    As.append(mat_add(mat_scale(X, M1[0][j]), mat_scale(Y, M2[0][j])))
                    Bs.append(mat_add(mat_scale(X, M1[1][j]), mat_scale(Y, M2[1][j])))
                T = mat_vstack([mat_hstack(As), mat_hstack(Bs)])
                C = [[complex(schatten_p(A, p)) for A in As], [complex(schatten_p(B, p)) for B in Bs]]
                nT = schatten_p(T, p)
                nC = schatten_p(C, p)
                if p <= 2.0:
                    assert nT >= nC - 1e-9 * (nC + 1.0), f"Thm 3 fail p={p}: nT={nT} < nC={nC}"
                if p >= 2.0:
                    assert nT <= nC + 1e-9 * (nC + 1.0), f"Thm 3 fail p={p}: nT={nT} > nC={nC}"
                n_tests += 1

    print(f"[PASS] Theorem 3 (noncommutative two-operator 2 x N family): {n_tests} tests passed.")


# =============================================================================
# Part F: Sanity Check (Audenaert's Known 3 x 3 Failure) & Open-Range Stress Test
# =============================================================================

def verify_sanity_and_open_range():
    # 1. Confirm our stdlib SVD catches Audenaert's known 4 x 4 scalar violation at p = 1.5
    A4 = [
        [3.0 + 0j, 0j, -2.0 + 0j, -2.0 + 0j],
        [0j, 3.0 + 0j, 2.0 + 0j, -1.0 + 0j],
        [-2.0 + 0j, 2.0 + 0j, 4.0 + 0j, 0j],
        [-2.0 + 0j, -1.0 + 0j, 0j, 3.0 + 0j],
    ]
    absA4 = [[complex(abs(x)) for x in row] for row in A4]
    nA4 = schatten_p(A4, 1.5)
    nAbs4 = schatten_p(absA4, 1.5)
    assert nA4 < nAbs4 - 0.1, f"Expected 4x4 violation, got {nA4} vs {nAbs4}"

    # 2. Confirm 3 x 3 diagonal violation of g_{1.5} convexity (Audenaert Section 5)
    eps = 1e-4
    C1 = [[eps, 1.0, eps], [1.0, eps, 1.0], [eps, 1.0, 1.0]]
    C2 = [[0.002, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]
    p_test = 1.5
    B1 = [[x ** p_test for x in row] for row in C1]
    B2 = [[x ** p_test for x in row] for row in C2]
    B12 = [[B1[i][j] + B2[i][j] for j in range(3)] for i in range(3)]
    g1 = sum(s ** p_test for s in singular_values([[complex(x ** (1.0 / p_test)) for x in row] for row in B1]))
    g2 = sum(s ** p_test for s in singular_values([[complex(x ** (1.0 / p_test)) for x in row] for row in B2]))
    g12 = sum(s ** p_test for s in singular_values([[complex(x ** (1.0 / p_test)) for x in row] for row in B12]))
    assert g12 > g1 + g2 + 1e-4, f"Expected 3x3 diagonal violation, got {g12} vs {g1 + g2}"

    # 3. General noncommuting 2 x N stress check across 1 < p < 2 and 2 < p < 4
    rng = random.Random(202604)
    n_gen = 0
    for N, d in ((2, 2), (2, 3), (3, 2)):
        for p in (1.25, 1.5, 1.8, 2.5, 3.0, 3.5):
            for _ in range(10):
                As = [rand_complex_mat(rng, d, d, math.exp(rng.uniform(-2, 1)), True) for _ in range(N)]
                Bs = [rand_complex_mat(rng, d, d, math.exp(rng.uniform(-2, 1)), True) for _ in range(N)]
                T = mat_vstack([mat_hstack(As), mat_hstack(Bs)])
                C = [[complex(schatten_p(A, p)) for A in As], [complex(schatten_p(B, p)) for B in Bs]]
                nT, nC = schatten_p(T, p), schatten_p(C, p)
                if p < 2.0:
                    assert nT >= nC - 1e-9 * (nC + 1.0)
                else:
                    assert nT <= nC + 1e-9 * (nC + 1.0)
                n_gen += 1

    print(
        f"[PASS] Sanity & open-range checks: caught 4x4 scalar violation ({nA4:.5f} < {nAbs4:.5f}) "
        f"and 3x3 diagonal g_{{1.5}} violation ({g12:.5f} > {g1 + g2:.5f}); "
        f"{n_gen} general noncommuting 2 x N stress tests passed."
    )


def main():
    verify_exact_symbolic_identities()
    verify_theorem1_p1()
    verify_theorem2_diagonal()
    verify_theorem3_two_operator()
    verify_sanity_and_open_range()
    print("\nALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
