#!/usr/bin/env python3
"""Clean, zero-side-effect core library for exact FMM tensors, hyperoctahedral+transpose symmetries,
Signed-Gram SDP discovery (Accelerate LAPACK), and exact rational/integer PSD certification.
"""
import itertools, math, operator, os, subprocess
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BRANCHES = ROOT.parent
SDP_DIAG = str(ROOT / "tools" / "sdp_diag")
SDP_BAL = str(ROOT / "tools" / "sdp_balance")
ENV = {**os.environ, "VECLIB_MAXIMUM_THREADS": "4", "OMP_NUM_THREADS": "4"}

# ---------------------------------------------------------------------------
# Flagship tensor loaders (all in trace convention: U[i*n+j], V[j*p+k], W[k*m+i])
# ---------------------------------------------------------------------------

def strassen_2x2():
    U = [[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
    V = [[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
    W = [[1,0,0,1],[0,1,0,-1],[0,0,1,1],[1,1,0,0],[-1,0,1,0],[0,0,0,1],[1,0,0,0]]
    return 2, 2, 2, [
        (Q(1),
         {i: x for i, x in enumerate(u) if x},
         {i: x for i, x in enumerate(v) if x},
         {i: x for i, x in enumerate(w) if x})
        for u, v, w in zip(U, V, W)
    ]

def winograd_2x2():
    # Winograd (1971) 2x2:7 (15 additions), trace order C_{i,k} -> k*2+i
    raw = [
        ({0:1},                {0:1},                {0:1, 1:1, 2:1, 3:1}), # M1
        ({1:1},                {2:1},                {0:1}),                # M2
        ({0:1,1:1,2:-1,3:-1},  {3:1},                {2:1}),                # M3
        ({3:1},                {0:1,1:-1,2:-1,3:1},  {1:-1}),               # M4
        ({2:1,3:1},            {0:-1,1:1},           {2:1, 3:1}),           # M5
        ({0:-1,2:1,3:1},       {0:1,1:-1,3:1},       {1:1, 2:1, 3:1}),      # M6
        ({0:1,2:-1},           {1:-1,3:1},           {1:1, 3:1}),           # M7
    ]
    return 2, 2, 2, [(Q(1), u, v, w) for u, v, w in raw]

def laderman_3x3():
    # Laderman (1976) 3x3:23 pure ternary, trace order C_{i,k} -> k*3+i
    def d3(items): return {i*3+j: s for i, j, s in items}
    def cd3(items): return {k*3+i: s for i, k, s in items}
    raw = [
        ([(0,0,1),(0,1,1),(0,2,1),(1,0,-1),(1,1,-1),(2,1,-1),(2,2,-1)], [(1,1,1)], [(0,1,1)]),
        ([(0,0,1),(1,0,-1)], [(0,1,-1),(1,1,1)], [(1,0,1),(1,1,1)]),
        ([(1,1,1)], [(0,0,-1),(0,1,1),(1,0,1),(1,1,-1),(1,2,-1),(2,0,-1),(2,2,1)], [(1,0,1)]),
        ([(0,0,-1),(1,0,1),(1,1,1)], [(0,0,1),(0,1,-1),(1,1,1)], [(0,1,1),(1,0,1),(1,1,1)]),
        ([(1,0,1),(1,1,1)], [(0,0,-1),(0,1,1)], [(0,1,1),(1,1,1)]),
        ([(0,0,1)], [(0,0,1)], [(0,0,1),(0,1,1),(0,2,1),(1,0,1),(1,1,1),(2,0,1),(2,2,1)]),
        ([(0,0,-1),(2,0,1),(2,1,1)], [(0,0,1),(0,2,-1),(1,2,1)], [(0,2,1),(2,0,1),(2,2,1)]),
        ([(0,0,-1),(2,0,1)], [(0,2,1),(1,2,-1)], [(2,0,1),(2,2,1)]),
        ([(2,0,1),(2,1,1)], [(0,0,-1),(0,2,1)], [(0,2,1),(2,2,1)]),
        ([(0,0,1),(0,1,1),(0,2,1),(1,1,-1),(1,2,-1),(2,0,-1),(2,1,-1)], [(1,2,1)], [(0,2,1)]),
        ([(2,1,1)], [(0,0,-1),(0,2,1),(1,0,1),(1,1,-1),(1,2,-1),(2,0,-1),(2,1,1)], [(2,0,1)]),
        ([(0,2,-1),(2,1,1),(2,2,1)], [(1,1,1),(2,0,1),(2,1,-1)], [(0,1,1),(2,0,1),(2,1,1)]),
        ([(0,2,1),(2,2,-1)], [(1,1,1),(2,1,-1)], [(2,0,1),(2,1,1)]),
        ([(0,2,1)], [(2,0,1)], [(0,0,1),(0,1,1),(0,2,1),(1,0,1),(1,2,1),(2,0,1),(2,1,1)]),
        ([(2,1,1),(2,2,1)], [(2,0,-1),(2,1,1)], [(0,1,1),(2,1,1)]),
        ([(0,2,-1),(1,1,1),(1,2,1)], [(1,2,1),(2,0,1),(2,2,-1)], [(0,2,1),(1,0,1),(1,2,1)]),
        ([(0,2,1),(1,2,-1)], [(1,2,1),(2,2,-1)], [(1,0,1),(1,2,1)]),
        ([(1,1,1),(1,2,1)], [(2,0,-1),(2,2,1)], [(0,2,1),(1,2,1)]),
        ([(0,1,1)], [(1,0,1)], [(0,0,1)]),
        ([(1,2,1)], [(2,1,1)], [(1,1,1)]),
        ([(1,0,1)], [(0,2,1)], [(1,2,1)]),
        ([(2,0,1)], [(0,1,1)], [(2,1,1)]),
        ([(2,2,1)], [(2,2,1)], [(2,2,1)]),
    ]
    return 3, 3, 3, [(Q(1), d3(u), d3(v), cd3(w)) for u, v, w in raw]

def load_fmmq1(path):
    lines = [l.strip() for l in Path(path).read_text().splitlines() if l.strip()]
    hdr = lines[0].split()
    assert hdr[0] == "FMMQ1"
    m, n, p, R = map(int, hdr[1:5])
    terms = []
    for line in lines[1:]:
        toks = list(map(int, line.split()))
        num, den = toks[0], toks[1]
        pos = 2
        vecs = []
        for _ in range(3):
            cnt = toks[pos]; pos += 1
            d = {}
            for _ in range(cnt):
                d[toks[pos]] = toks[pos+1]; pos += 2
            vecs.append(d)
        terms.append((Q(num, den), vecs[0], vecs[1], vecs[2]))
    assert len(terms) == R
    return m, n, p, terms

def verify_brent(m, n, p, terms):
    """Exact verification of all (mn)(np)(pm) Brent equations in trace convention."""
    T = {}
    for wt, u, v, w in terms:
        for a, ua in u.items():
            for b, vb in v.items():
                ab = wt * ua * vb
                for c, wc in w.items():
                    k = (a, b, c)
                    T[k] = T.get(k, Q(0)) + ab * wc
    nz = {k: val for k, val in T.items() if val != 0}
    E = {(i*n+j, j*p+k, k*m+i): Q(1) for i in range(m) for j in range(n) for k in range(p)}
    assert nz == E, f"Brent failed: nz={len(nz)} vs {len(E)}"
    return m*n * n*p * p*m

def apply_sym_square(terms, N, p_row, p_in, p_col, s_row, s_in, s_col, tr=0):
    """Zero-arithmetic signed permutation (B_N^3) + optional transpose (tr in {0,1})."""
    out = []
    for wt, u, v, w in terms:
        nu = {}
        for idx, val in u.items():
            i, j = divmod(idx, N)
            nu[p_row[i]*N + p_in[j]] = val * s_row[i] * s_in[j]
        nv = {}
        for idx, val in v.items():
            j, k = divmod(idx, N)
            nv[p_in[j]*N + p_col[k]] = val * s_in[j] * s_col[k]
        nw = {}
        for idx, val in w.items():
            k, i = divmod(idx, N)
            nw[p_col[k]*N + p_row[i]] = val * s_col[k] * s_row[i]
        if tr:
            nu_t = {(idx%N)*N + (idx//N): val for idx, val in nv.items()}
            nv_t = {(idx%N)*N + (idx//N): val for idx, val in nu.items()}
            nw_t = {(idx%N)*N + (idx//N): val for idx, val in nw.items()}
            nu, nv, nw = nu_t, nv_t, nw_t
        out.append((wt, nu, nv, nw))
    return out

# ---------------------------------------------------------------------------
# Exact rational / integer PSD verification (ZERO floating-point reliance!)
# ---------------------------------------------------------------------------

def pd_bareiss_int(A):
    """Exact fraction-free Bareiss Sylvester criterion: returns True iff symmetric integer matrix A is SPD."""
    n = len(A)
    M = [list(row) for row in A]
    prev = 1
    for k in range(n):
        piv = M[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = M[i][j] * piv - M[i][k] * M[k][j]
                assert num % prev == 0
                M[i][j] = num // prev
        prev = piv
    return True

def verify_spd_exact_residual(M_rat, scale_bits=30):
    """Verify symmetric exact rational matrix M_rat is strictly positive definite with ZERO float trust.
    Float Cholesky is ONLY used as an untrusted oracle to propose an integer lower-triangular factor Q.
    Proof: compute exact integer matrix E = L * (S^2 * M_rat - Q Q^T) (where L clears denominators)
    and check strict diagonal dominance: E[i][i] > sum_{j != i} |E[i][j]| for all i.
    By Gershgorin's theorem E is SPD, and Q Q^T is PSD, hence M_rat = Q Q^T / S^2 + E / (L S^2) is SPD!
    """
    n = len(M_rat)
    if n <= 24:
        den = math.lcm(*(x.denominator for row in M_rat for x in row))
        A = [[int(x * den) for x in row] for row in M_rat]
        assert pd_bareiss_int(A), "Bareiss SPD check failed!"
        return True
    # Propose Q via floating Cholesky on M_rat - eps*I
    Mf = [[float(x) for x in row] for row in M_rat]
    min_diag = min(Mf[i][i] for i in range(n))
    eps = max(1e-7, min_diag * 1e-6)
    # Try progressively smaller eps if needed
    for shift in (eps, eps*0.1, eps*0.01, 0.0):
        L = [[0.0]*n for _ in range(n)]
        ok = True
        for i in range(n):
            for j in range(i + 1):
                s = Mf[i][j] - (shift if i == j else 0.0)
                for k in range(j):
                    s -= L[i][k] * L[j][k]
                if i == j:
                    if s <= 0.0:
                        ok = False; break
                    L[i][i] = math.sqrt(s)
                else:
                    L[i][j] = s / L[j][j]
            if not ok: break
        if ok: break
    assert ok, "Float Cholesky proposal failed (matrix may not be SPD)!"
    S = 1 << scale_bits
    Qi = [[round(L[i][j] * S) for j in range(i + 1)] for i in range(n)]
    den = math.lcm(*(x.denominator for row in M_rat for x in row))
    S2 = S * S
    # Check exact strict diagonal dominance of E = den * (S^2 * M_rat - Qi @ Qi^T)
    row_off = [0] * n
    diag_e = [0] * n
    mul = operator.mul
    for i in range(n):
        qi = Qi[i]
        row_m = M_rat[i]
        dot = sum(map(mul, qi, qi))
        diag_e[i] = int(row_m[i] * den) * S2 - den * dot
        for j in range(i):
            qj = Qi[j]
            dot = sum(map(mul, qi, qj))
            eij = abs(int(row_m[j] * den) * S2 - den * dot)
            row_off[i] += eij
            row_off[j] += eij
    for i in range(n):
        assert diag_e[i] > row_off[i], f"Exact residual dominance failed at row {i}: diag={diag_e[i]} <= off={row_off[i]}"
    return True

def propose_dual_witness(H_rat, d_rat, denom_D=1 << 20):
    """Given exact rational Gram H_rat and tight SPD diagonal d_rat (D - H > 0),
    propose integer dual vectors X[i] of norm <= denom_D (sum_k X[i][k]^2 <= denom_D^2)
    derived from the inverse Cholesky factor of (D - H). Verification uses ONLY integer arithmetic!
    """
    n = len(H_rat)
    M = [[float((d_rat[i] if i == j else Q(0)) - H_rat[i][j]) for j in range(n)] for i in range(n)]
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            t = M[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            L[i][j] = math.sqrt(max(t, 1e-18)) if i == j else t / L[j][j]
    out = []
    for i in range(n):
        u = [0.0] * n
        for j in range(i, n):
            u[j] = ((1.0 if i == j else 0.0) - sum(L[j][k] * u[k] for k in range(i, j))) / L[j][j]
        norm = math.sqrt(sum(v * v for v in u))
        # Scale slightly inside denom_D so integer rounding strictly obeys sum(v^2) <= denom_D^2
        scale = (denom_D - 128) / max(norm, 1e-18)
        v = [round(x * scale) for x in u]
        while sum(x * x for x in v) > denom_D * denom_D:
            scale *= 0.999
            v = [round(x * scale) for x in u]
        out.append(v)
    return out

def verify_dual_block_exact(paths, X_u, X_v, denom_D=1 << 20):
    """Exact integer lower bound on sqrt(tr(D_U) * tr(D_V)) over ALL positive path weights a_r!
    paths: list of (c_rat, u_sparse_idx, v_sparse_idx) where u_sparse_idx uses 0..n_u-1, v uses 0..n_v-1.
    Uses exact integer norm checks and math.isqrt downward rounding: ZERO floats!
    Returns exact Fraction lower bound.
    """
    n_u = len(X_u); n_v = len(X_v)
    D2 = denom_D * denom_D
    assert all(len(r) == n_u and all(type(x) is int for x in r) and sum(x * x for x in r) <= D2 for r in X_u)
    assert all(len(r) == n_v and all(type(x) is int for x in r) and sum(x * x for x in r) <= D2 for r in X_v)
    total = Q(0)
    for c_rat, u_sp, v_sp in paths:
        # Exact rational vectors z_u[k] = sum_i u_i X_u[i][k], here u_i are integers for ternary/int schemes
        # Handle general rational u_i by clearing denominator if needed
        zu_sq = 0
        for k in range(n_u):
            s = sum(val * X_u[i][k] for i, val in u_sp)
            zu_sq += s * s
        zv_sq = 0
        for k in range(n_v):
            s = sum(val * X_v[j][k] for j, val in v_sp)
            zv_sq += s * s
        assert type(zu_sq) is int and type(zv_sq) is int
        total += abs(c_rat) * Q(math.isqrt(zu_sq * zv_sq), D2)
    return total

# ---------------------------------------------------------------------------
# Fast C++ SDP discovery wrappers
# ---------------------------------------------------------------------------

def solve_sdp_batch(mats, return_diags=False, scale=100000):
    if not mats: return []
    lines = [" ".join([str(len(H))] + [f"{x:.12g}" for row in H for x in row]) for H in mats]
    inp = "\n".join(lines) + "\n0\n"
    args = [SDP_DIAG, "--double"] if not return_diags else [SDP_DIAG, f"--scale={scale}"]
    res = subprocess.run(args, input=inp, text=True, capture_output=True, check=True, env=ENV)
    if return_diags:
        return [list(map(int, line.split())) for line in res.stdout.splitlines()]
    return [sum(map(float, line.split())) for line in res.stdout.splitlines()]

def balance_batch(problems, nit=60, mu=0.005):
    if not problems: return []
    lines = []
    for n, m, c_list, U_list, V_list in problems:
        r = len(c_list)
        toks = [str(n), str(m), str(r)] + [f"{x:.12g}" for x in c_list]
        for side in (U_list, V_list):
            for vec in side:
                toks.append(str(len(vec)))
                for idx, val in vec:
                    toks.append(str(idx))
                    toks.append(f"{val:.12g}")
        lines.append(" ".join(toks))
    inp = "\n".join(lines) + "\n0 0 0\n"
    res = subprocess.run([SDP_BAL, str(nit), str(mu)], input=inp, text=True, capture_output=True, check=True, env=ENV)
    out = []
    for line in res.stdout.splitlines():
        vals = list(map(float, line.split()))
        out.append((vals[0], vals[1:]))
    return out
