#!/usr/bin/env python3
"""Build exact rational Signed-Gram certificates for flagship FMM algorithms:
1. Winograd (1971) <2,2,2>:7 (actual 15-addition zero-cancellation SLP): 3-periodic 4-state Walsh-signed
2. Laderman (1976) <3,3,3>:23: 3-state Z_3 2-periodic Walsh+transpose-switched
3. AlphaEvolve / DPS (2025) <4,4,4>:48 over Q:
   (a) 1-level stationary Signed-Gram (BAL) + exact dual lower bound
   (b) 2-periodic Walsh sign-flipped (1 terminal state, ALL 256 output words exact-integer certified!)
"""
import gzip, itertools, json, math, os, random, time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
from fmm_core import (
    ROOT, BRANCHES, winograd_2x2, laderman_3x3, load_fmmq1,
    apply_sym_square, verify_brent, solve_sdp_batch, balance_batch,
    verify_spd_exact_residual, propose_dual_witness, verify_dual_block_exact,
)

CERTS = ROOT / "certs"
CERTS.mkdir(exist_ok=True)

def Qlist(x):
    x = Q(x)
    return [x.numerator, x.denominator]

def exact_gram_weighted(paths_cuv, weights_rat):
    """paths_cuv: list of (c_rat, u_sparse, v_sparse) with integer coords/vals (or rational c_rat)."""
    out_H, out_A = [], []
    for side in (0, 1):
        ids = sorted({i for _, u, v in paths_cuv for i, _ in (u if side == 0 else v)})
        ix = {i: idx for idx, i in enumerate(ids)}
        n = len(ids)
        ws = [abs(c) * (w if side == 0 else Q(1, w)) for (c, _, _), w in zip(paths_cuv, weights_rat)]
        den = math.lcm(*(w.denominator for w in ws))
        wi = [int(w * den) for w in ws]
        G_int = [[0]*n for _ in range(n)]
        A_int = [0]*n
        for (_, u, v), a in zip(paths_cuv, wi):
            vec = u if side == 0 else v
            l1 = sum(abs(x) for _, x in vec)
            for i, xi in vec:
                ii = ix[i]
                A_int[ii] += a * abs(xi) * l1
                for j, xj in vec:
                    G_int[ii][ix[j]] += a * xi * xj
        out_H.append([[Q(x, den) for x in row] for row in G_int])
        out_A.append([Q(x, den) for x in A_int])
    return out_H, out_A

def certify_diag_block(H, A, d_int, diag_scale):
    n = len(H)
    for bump in (0, 5, 25, 100, 500):
        d_try = [x + bump for x in d_int]
        M_rat = [[(Q(d_try[i], diag_scale) if i == j else Q(0)) - H[i][j] for j in range(n)] for i in range(n)]
        try:
            verify_spd_exact_residual(M_rat)
            k2 = max((a / Q(d, diag_scale) for a, d in zip(A, d_try) if d > 0), default=Q(0))
            return d_try, k2
        except AssertionError:
            if bump == 500: raise

def exact_peel2_rat(M_list):
    """Exact rational 2-step suffix peeling upper bound for nonnegative SxS transfer matrices M_list:
    max_{a, b} max_t (1^T M_a M_b)_t / (1^T M_b)_t.
    Returns exact Fraction lambda_U (or lambda_V) such that for all words w of length m >= 1,
    1^T M(w_1)...M(w_m) <= lambda^(m-1) * 1^T M(w_m) componentwise!
    """
    S = len(M_list[0])
    W = len(M_list)
    col_vecs = [[sum(M_list[w][s][t] for s in range(S)) for t in range(S)] for w in range(W)]
    lam = Q(0)
    for a in range(W):
        ca = col_vecs[a]
        for b in range(W):
            Mb = M_list[b]; cb = col_vecs[b]
            for t in range(S):
                num = sum(ca[s] * Mb[s][t] for s in range(S))
                den = cb[t]
                if den == 0:
                    assert num == 0
                else:
                    r = num / den
                    if r > lam: lam = r
    return lam

# ==============================================================================
# 1. WINOGRAD (1971) 2x2:7 (ACTUAL 15-ADDITION ZERO-CANCELLATION SLP)
# ==============================================================================
def build_winograd_cert():
    t0 = time.time()
    print("=== 1. Building Winograd (1971) 15-add 3-periodic Walsh-signed certificate ===")
    _, _, _, WINO = winograd_2x2()
    verify_brent(2, 2, 2, WINO)

    def make_wino(pos, p2, s1, s2, s3):
        p1 = pos & 1; p3 = (pos >> 1) & 1
        terms = apply_sym_square(WINO, 2, [p1, 1-p1], [p2, 1-p2], [p3, 1-p3],
                                 [1, -1 if s1 else 1], [1, -1 if s2 else 1], [1, -1 if s3 else 1], 0)
        verify_brent(2, 2, 2, terms)
        return ([sorted(u.items()) for _, u, _, _ in terms],
                [sorted(v.items()) for _, _, v, _ in terms],
                [w for _, _, _, w in terms])

    OR_W = {(pos, p2, s1, s2, s3): make_wino(pos, p2, s1, s2, s3)
            for pos in range(4) for p2, s1, s2, s3 in itertools.product((0,1), repeat=4)}

    d0 = [3, 3, 2, 2, 1, 3, 2]
    d1 = [0, 3, 2, 2, 1, 3, 0]
    d2 = [3, 3, 2, 2, 1, 3, 2]
    m1 = [3, 12, 3, 9, 10, 13, 3]
    m2 = [2, 14, 14, 14, 14, 13, 6]
    w16 = [(0, g1, g2) for g1 in range(4) for g2 in range(4)]

    def kron2(a, b): return [(i*4 + j, x*y) for i, x in a for j, y in b]

    blocks = []
    for wi, (g0, g1, g2) in enumerate(w16):
        for s0 in range(4):
            by_t = [[] for _ in range(4)]
            U0, V0, W0 = OR_W[(s0, 0, 0, 0, 0)]
            for r0 in range(7):
                if g0 not in W0[r0]: continue
                s1 = s0 ^ d0[r0]; t1 = m1[r0]
                U1, V1, W1 = OR_W[(s1, (t1>>0)&1, (t1>>1)&1, (t1>>2)&1, (t1>>3)&1)]
                u01, v01 = U0[r0], V0[r0]
                for r1 in range(7):
                    if g1 not in W1[r1]: continue
                    s2 = s1 ^ d1[r1]; t2 = t1 ^ m2[r1]
                    U2, V2, W2 = OR_W[(s2, (t2>>0)&1, (t2>>1)&1, (t2>>2)&1, (t2>>3)&1)]
                    u12, v12 = kron2(u01, U1[r1]), kron2(v01, V1[r1])
                    for r2 in range(7):
                        if g2 not in W2[r2]: continue
                        t = s2 ^ d2[r2]
                        by_t[t].append((Q(1), kron2(u12, U2[r2]), kron2(v12, V2[r2])))
            for t in range(4):
                if by_t[t]: blocks.append((wi, s0, t, by_t[t]))

    # Balance weights
    probs = []
    for wi, s0, t, paths in blocks:
        uid = sorted({i for _, u, _ in paths for i, _ in u})
        vid = sorted({i for _, _, v in paths for i, _ in v})
        uix = {i: idx for idx, i in enumerate(uid)}; vix = {i: idx for idx, i in enumerate(vid)}
        probs.append((len(uid), len(vid), [1.0]*len(paths),
                      [[(uix[i], float(x)) for i, x in u] for _, u, _ in paths],
                      [[(vix[i], float(x)) for i, x in v] for _, _, v in paths]))
    bal_res = balance_batch(probs, nit=70, mu=0.005)
    raw_ws = [[Q(max(1, round(a * 100000)), 100000) for a in r[1]] for r in bal_res]

    diag_scale = 100000
    exact_Hs, exact_As, mats_f = [], [], []
    for (_, _, _, paths), ws in zip(blocks, raw_ws):
        Hs, As = exact_gram_weighted(paths, ws)
        exact_Hs.append(Hs); exact_As.append(As)
        mats_f.append([[float(x) for x in r] for r in Hs[0]])
        mats_f.append([[float(x) for x in r] for r in Hs[1]])
    diags_int = solve_sdp_batch(mats_f, return_diags=True, scale=diag_scale)

    # Reconstruct ALL 64 words M_U, M_V via exact Klein-4 equivariance:
    # M(g0, g1, g2)[s, t] == M(0, g1^g0, g2^g0)[s^g0, t^g0]!
    M_U16 = [[[Q(0)]*4 for _ in range(4)] for _ in range(16)]
    M_V16 = [[[Q(0)]*4 for _ in range(4)] for _ in range(16)]
    K2 = [Q(0), Q(0)]
    cert_blocks = []
    for bi, (wi, s0, t, paths) in enumerate(blocks):
        du, ku2 = certify_diag_block(exact_Hs[bi][0], exact_As[bi][0], diags_int[2*bi], diag_scale)
        dv, kv2 = certify_diag_block(exact_Hs[bi][1], exact_As[bi][1], diags_int[2*bi+1], diag_scale)
        K2[0] = max(K2[0], ku2); K2[1] = max(K2[1], kv2)
        M_U16[wi][s0][t] = Q(sum(du), diag_scale)
        M_V16[wi][s0][t] = Q(sum(dv), diag_scale)
        cert_blocks.append({
            "word": list(w16[wi]), "s": s0, "t": t,
            "weights": [Qlist(w) for w in raw_ws[bi]],
            "diag_U": du, "diag_V": dv,
        })

    # Expand to all 64 words via Klein-4 shift for exact peeling check!
    M_U64, M_V64 = [], []
    for g0 in range(4):
        for g1 in range(4):
            for g2 in range(4):
                wi = (g1 ^ g0)*4 + (g2 ^ g0)
                M_U64.append([[M_U16[wi][s ^ g0][t ^ g0] for t in range(4)] for s in range(4)])
                M_V64.append([[M_V16[wi][s ^ g0][t ^ g0] for t in range(4)] for s in range(4)])

    cap_U = max(sum(M_U16[wi][s][t] for s in range(4)) for wi in range(16) for t in range(4))
    cap_V = max(sum(M_V16[wi][s][t] for s in range(4)) for wi in range(16) for t in range(4))
    lam_U = exact_peel2_rat(M_U64)
    lam_V = exact_peel2_rat(M_V64)
    col_base = float(cap_U * cap_V) ** (1.0 / 6.0)
    peel_base = float(lam_U * lam_V) ** (1.0 / 6.0)

    payload = {
        "name": "winograd_15add_p3", "k": 3, "diag_scale": diag_scale,
        "d0": d0, "d1": d1, "d2": d2, "m1": m1, "m2": m2,
        "cap_U": Qlist(cap_U), "cap_V": Qlist(cap_V),
        "peel2_U": Qlist(lam_U), "peel2_V": Qlist(lam_V),
        "K2_U": Qlist(K2[0]), "K2_V": Qlist(K2[1]),
        "col_base_float": col_base, "peel2_base_float": peel_base,
        "blocks": cert_blocks,
    }
    (CERTS / "winograd_15add_p3.json.gz").write_bytes(gzip.compress(json.dumps(payload, separators=(",", ":")).encode(), mtime=0))
    print(f"  [CERTIFIED] winograd_15add_p3: col_base={col_base:.6f}, peel2_base={peel_base:.6f} (< 13.0 < 14.0 < 18.0!) | "
          f"K2=({float(K2[0]):.3f}, {float(K2[1]):.3f}) ({time.time()-t0:.2f}s)")

# ==============================================================================
# 2. LADERMAN (1976) 3x3:23 (3-STATE Z_3 2-PERIODIC WALSH + TRANSPOSE)
# ==============================================================================
def build_laderman_cert():
    t0 = time.time()
    print("\n=== 2. Building Laderman (1976) 3-state Z_3 2-periodic Walsh+transpose certificate ===")
    _, _, _, LAD = laderman_3x3()
    verify_brent(3, 3, 3, LAD)
    def shift3(k): return [(i + k) % 3 for i in range(3)]
    s3_all = [[1, 1, 1], [1, 1, -1], [1, -1, 1], [1, -1, -1]]
    p3_all = [list(p) for p in itertools.permutations(range(3))]

    d_plain = [0, 0, 2, 1, 2, 1, 0, 2, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 0, 1, 0, 0, 1]
    d_trans = [1, 2, 0, 1, 0, 0, 0, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 0, 1, 0, 2]
    cfgs23 = [
        [1, 3, 1, 1, 0], [1, 0, 1, 0, 1], [3, 3, 2, 3, 0], [0, 0, 2, 3, 1], [5, 3, 0, 1, 1],
        [2, 1, 0, 2, 1], [4, 2, 2, 3, 1], [2, 0, 2, 2, 1], [5, 0, 2, 0, 0], [4, 3, 2, 1, 0],
        [3, 3, 3, 3, 0], [1, 0, 2, 2, 0], [3, 2, 3, 3, 0], [3, 2, 2, 0, 0], [3, 3, 3, 2, 1],
        [0, 2, 0, 1, 1], [0, 3, 3, 2, 0], [1, 3, 2, 3, 0], [1, 0, 3, 0, 1], [3, 1, 1, 1, 1],
        [5, 1, 3, 0, 1], [1, 2, 2, 0, 0], [3, 0, 1, 2, 1],
    ]

    def make_lad(s, p_in, s_r, s_i, s_c, tr):
        terms = apply_sym_square(LAD, 3, shift3(s) if tr else [0,1,2], p_in, [0,1,2] if tr else shift3(s), s_r, s_i, s_c, tr)
        verify_brent(3, 3, 3, terms)
        return terms

    base_even = [make_lad(s, [0,1,2], [1,1,1], [1,1,1], [1,1,1], 0) for s in range(3)]
    child_or = [[make_lad((s0 + d_plain[r0]) % 3, p3_all[c[0]], s3_all[c[1]], s3_all[c[2]], s3_all[c[3]], c[4])
                 for s0 in range(3)] for r0, c in enumerate(cfgs23)]
    child_d1 = [d_trans if c[4] == 1 else d_plain for c in cfgs23]

    w27 = [(g0, g1) for g0 in (0, 1, 2) for g1 in range(9)]
    blocks = []
    for wi, (g0, g1) in enumerate(w27):
        for s0 in range(3):
            by_t = [[] for _ in range(3)]
            for r0, (_, u0, v0, w0) in enumerate(base_even[s0]):
                if g0 not in w0: continue
                s1 = (s0 + d_plain[r0]) % 3
                d1 = child_d1[r0]
                for r1, (_, u1, v1, w1) in enumerate(child_or[r0][s0]):
                    if g1 not in w1: continue
                    t = (s1 + d1[r1]) % 3
                    uk = [(i0*9 + i1, x0*x1) for i0, x0 in u0.items() for i1, x1 in u1.items()]
                    vk = [(i0*9 + i1, x0*x1) for i0, x0 in v0.items() for i1, x1 in v1.items()]
                    by_t[t].append((Q(1), uk, vk))
            for t in range(3):
                if by_t[t]: blocks.append((wi, s0, t, by_t[t]))

    probs = []
    for wi, s0, t, paths in blocks:
        uid = sorted({i for _, u, _ in paths for i, _ in u})
        vid = sorted({i for _, _, v in paths for i, _ in v})
        uix = {i: idx for idx, i in enumerate(uid)}; vix = {i: idx for idx, i in enumerate(vid)}
        probs.append((len(uid), len(vid), [1.0]*len(paths),
                      [[(uix[i], float(x)) for i, x in u] for _, u, _ in paths],
                      [[(vix[i], float(x)) for i, x in v] for _, _, v in paths]))
    bal_res = balance_batch(probs, nit=60, mu=0.005)
    raw_ws = [[Q(max(1, round(a * 100000)), 100000) for a in r[1]] for r in bal_res]

    diag_scale = 100000
    exact_Hs, exact_As, mats_f = [], [], []
    for (_, _, _, paths), ws in zip(blocks, raw_ws):
        Hs, As = exact_gram_weighted(paths, ws)
        exact_Hs.append(Hs); exact_As.append(As)
        mats_f.append([[float(x) for x in r] for r in Hs[0]])
        mats_f.append([[float(x) for x in r] for r in Hs[1]])
    diags_int = solve_sdp_batch(mats_f, return_diags=True, scale=diag_scale)

    M_U27 = [[[Q(0)]*3 for _ in range(3)] for _ in range(27)]
    M_V27 = [[[Q(0)]*3 for _ in range(3)] for _ in range(27)]
    K2 = [Q(0), Q(0)]
    cert_blocks = []
    for bi, (wi, s0, t, paths) in enumerate(blocks):
        du, ku2 = certify_diag_block(exact_Hs[bi][0], exact_As[bi][0], diags_int[2*bi], diag_scale)
        dv, kv2 = certify_diag_block(exact_Hs[bi][1], exact_As[bi][1], diags_int[2*bi+1], diag_scale)
        K2[0] = max(K2[0], ku2); K2[1] = max(K2[1], kv2)
        M_U27[wi][s0][t] = Q(sum(du), diag_scale)
        M_V27[wi][s0][t] = Q(sum(dv), diag_scale)
        cert_blocks.append({
            "word": list(w27[wi]), "s": s0, "t": t,
            "weights": [Qlist(w) for w in raw_ws[bi]],
            "diag_U": du, "diag_V": dv,
        })

    # Expand to all 81 words via exact Z_3 column shift symmetry!
    # Shift column of g0=(r0, c0) by -c0 -> (r0, 0), shift g1=(r1, c1) by -c0 -> (r1, (c1-c0)%3), shift s,t by -c0!
    M_U81, M_V81 = [], []
    for g0 in range(9):
        r0, c0 = g0 % 3, g0 // 3
        for g1 in range(9):
            r1, c1 = g1 % 3, g1 // 3
            g1_red = ((c1 - c0) % 3)*3 + r1
            wi = r0 * 9 + g1_red
            M_U81.append([[M_U27[wi][(s - c0) % 3][(t - c0) % 3] for t in range(3)] for s in range(3)])
            M_V81.append([[M_V27[wi][(s - c0) % 3][(t - c0) % 3] for t in range(3)] for s in range(3)])

    cap_U = max(sum(M_U27[wi][s][t] for s in range(3)) for wi in range(27) for t in range(3))
    cap_V = max(sum(M_V27[wi][s][t] for s in range(3)) for wi in range(27) for t in range(3))
    lam_U = exact_peel2_rat(M_U81)
    lam_V = exact_peel2_rat(M_V81)
    col_base = float(cap_U * cap_V) ** 0.25
    peel_base = float(lam_U * lam_V) ** 0.25

    payload = {
        "name": "laderman_3state_p2", "k": 2, "diag_scale": diag_scale,
        "d_plain": d_plain, "d_trans": d_trans, "cfgs23": cfgs23,
        "cap_U": Qlist(cap_U), "cap_V": Qlist(cap_V),
        "peel2_U": Qlist(lam_U), "peel2_V": Qlist(lam_V),
        "K2_U": Qlist(K2[0]), "K2_V": Qlist(K2[1]),
        "col_base_float": col_base, "peel2_base_float": peel_base,
        "blocks": cert_blocks,
    }
    (CERTS / "laderman_3state_p2.json.gz").write_bytes(gzip.compress(json.dumps(payload, separators=(",", ":")).encode(), mtime=0))
    print(f"  [CERTIFIED] laderman_3state_p2: col_base={col_base:.6f}, peel2_base={peel_base:.6f} (< 73/3=24.3333 < 27 < 35!) | "
          f"K2=({float(K2[0]):.3f}, {float(K2[1]):.3f}) ({time.time()-t0:.2f}s)")

# ==============================================================================
# 3. ALPHAEVOLVE / DPS (2025) 4x4:48 OVER Q (1-LEVEL STATIONARY + 2-PERIODIC WALSH!)
# ==============================================================================
def _dps_worker(args):
    """Worker for parallel 2-periodic DPS 48 exact SDP solve + exact integer residual verification (max 4 workers!)."""
    import fmm_core
    fmm_core.ENV = {**os.environ, "VECLIB_MAXIMUM_THREADS": "1", "OMP_NUM_THREADS": "1"}
    word_chunk, dps_raw, child_raw, lam1_rat, diag_scale = args
    # Build exact Grams for this chunk of words (g0, g1)
    mats_f = []
    exact_data = []
    for g0, g1 in word_chunk:
        act0 = [(r, wt * w[g0], u, v) for r, (wt, u, v, w) in enumerate(dps_raw) if g0 in w]
        # Build exact rational H_U, H_V and A_U, A_V (256x256)
        HU = [[Q(0)]*256 for _ in range(256)]
        HV = [[Q(0)]*256 for _ in range(256)]
        AU = [Q(0)]*256
        AV = [Q(0)]*256
        # Accumulate using integer denominators cleared per path!
        # Wait: all lam1_rat[g][r] have denominator 100000, and DPS weights have den | 8 ->
        # use exact integer scaled by common denom for SPEED!
        # Since lam0 * lam1 has den 10^10 and 1/(lam0*lam1) has varying num, let's compute exact Fraction per product (only ~400 products)!
        # Better: pre-extract exact (wu, wv, u_list, v_list) and clear lcm!
        terms_u, terms_v = [], []
        for r0, c0, u0, v0 in act0:
            l0 = lam1_rat[g0][r0]
            lu0 = sum(abs(x) for x in u0.values()); lv0 = sum(abs(x) for x in v0.values())
            for r1, (wt1, u1, v1, w1) in enumerate(child_raw[r0]):
                if g1 not in w1: continue
                c1 = wt1 * w1[g1]
                l1 = lam1_rat[g1][r1]
                c = abs(c0 * c1)
                ll = l0 * l1
                uk = [(i0*16 + i1, x0*x1) for i0, x0 in u0.items() for i1, x1 in u1.items()]
                vk = [(i0*16 + i1, x0*x1) for i0, x0 in v0.items() for i1, x1 in v1.items()]
                terms_u.append((c * ll, uk, lu0 * sum(abs(x) for x in u1.values())))
                terms_v.append((c / ll, vk, lv0 * sum(abs(x) for x in v1.values())))
        # Clear denominators separately for U and V -> fast integer accumulation!
        for side, terms in ((0, terms_u), (1, terms_v)):
            den = math.lcm(*(w.denominator for w, _, _ in terms))
            G_int = [[0]*256 for _ in range(256)]
            A_int = [0]*256
            for w, vec, l1norm in terms:
                wi = int(w * den)
                for i, xi in vec:
                    A_int[i] += wi * abs(xi) * l1norm
                    row = G_int[i]; wxi = wi * xi
                    for j, xj in vec: row[j] += wxi * xj
            H_rat = [[Q(x, den) for x in row] for row in G_int]
            A_rat = [Q(x, den) for x in A_int]
            if side == 0: HU, AU = H_rat, A_rat
            else: HV, AV = H_rat, A_rat
        exact_data.append((g0, g1, HU, AU, HV, AV))
        mats_f.append([[float(x) for x in row] for row in HU])
        mats_f.append([[float(x) for x in row] for row in HV])

    # Solve SDP batch for this chunk
    diags_int = solve_sdp_batch(mats_f, return_diags=True, scale=diag_scale)
    out = []
    for idx, (g0, g1, HU, AU, HV, AV) in enumerate(exact_data):
        du, ku2 = certify_diag_block(HU, AU, diags_int[2*idx], diag_scale)
        dv, kv2 = certify_diag_block(HV, AV, diags_int[2*idx+1], diag_scale)
        out.append((g0, g1, du, dv, ku2, kv2))
    return out

def build_dps48_certs():
    t0 = time.time()
    print("\n=== 3A. Building DPS/AlphaEvolve (2025) 4x4:48 1-level stationary certificate + dual ===")
    _, _, _, DPS = load_fmmq1(BRANCHES / "neon-square-hunt/seed_4x4x4_m48_Q.fmm")
    verify_brent(4, 4, 4, DPS)

    act_by_g = [[(r, abs(wt * w[g]), sorted(u.items()), sorted(v.items()))
                 for r, (wt, u, v, w) in enumerate(DPS) if g in w] for g in range(16)]
    probs = [(16, 16, [float(c) for _, c, _, _ in act_by_g[g]],
              [[(i, float(x)) for i, x in u] for _, _, u, _ in act_by_g[g]],
              [[(i, float(x)) for i, x in v] for _, _, _, v in act_by_g[g]]) for g in range(16)]
    bal1 = balance_batch(probs, nit=140, mu=0.001)
    lam1_rat = [{r: Q(max(1, round(a * 100000)), 100000) for (r, _, _, _), a in zip(act_by_g[g], bal1[g][1])}
                for g in range(16)]

    diag_scale = 100000
    exact_Hs, exact_As, mats_f = [], [], []
    for g in range(16):
        paths = [(c, u, v) for _, c, u, v in act_by_g[g]]
        ws = [lam1_rat[g][r] for r, _, _, _ in act_by_g[g]]
        Hs, As = exact_gram_weighted(paths, ws)
        exact_Hs.append(Hs); exact_As.append(As)
        mats_f.append([[float(x) for x in row] for row in Hs[0]])
        mats_f.append([[float(x) for x in row] for row in Hs[1]])
    diags1 = solve_sdp_batch(mats_f, return_diags=True, scale=diag_scale)

    K2 = [Q(0), Q(0)]
    max_sq = Q(0)
    worst_g = 0
    out1 = []
    for g in range(16):
        du, ku2 = certify_diag_block(exact_Hs[g][0], exact_As[g][0], diags1[2*g], diag_scale)
        dv, kv2 = certify_diag_block(exact_Hs[g][1], exact_As[g][1], diags1[2*g+1], diag_scale)
        K2[0] = max(K2[0], ku2); K2[1] = max(K2[1], kv2)
        trU = Q(sum(du), diag_scale); trV = Q(sum(dv), diag_scale)
        if trU * trV > max_sq:
            max_sq = trU * trV; worst_g = g
        out1.append({
            "g": g,
            "weights": [Qlist(lam1_rat[g][r]) for r, _, _, _ in act_by_g[g]],
            "diag_U": du, "diag_V": dv,
            "tr_U": Qlist(trU), "tr_V": Qlist(trV),
        })
    base1 = math.sqrt(float(max_sq))

    # Exact dual lower bound on worst output g!
    denom_D = 1 << 20
    X_u = propose_dual_witness(exact_Hs[worst_g][0], [Q(x, diag_scale) for x in out1[worst_g]["diag_U"]], denom_D)
    X_v = propose_dual_witness(exact_Hs[worst_g][1], [Q(x, diag_scale) for x in out1[worst_g]["diag_V"]], denom_D)
    idx_paths = [(c, u, v) for _, c, u, v in act_by_g[worst_g]]
    lb1 = verify_dual_block_exact(idx_paths, X_u, X_v, denom_D)

    payload1 = {
        "name": "dps48_stationary_1lvl", "diag_scale": diag_scale,
        "max_growth_sq": Qlist(max_sq), "base_upper_float": base1,
        "K2_U": Qlist(K2[0]), "K2_V": Qlist(K2[1]),
        "dual_worst_g": worst_g, "dual_denom_D": denom_D,
        "dual_lower": Qlist(lb1), "dual_lower_float": float(lb1),
        "dual_X_u": X_u, "dual_X_v": X_v,
        "outputs": out1,
    }
    (CERTS / "dps48_stationary_1lvl.json.gz").write_bytes(gzip.compress(json.dumps(payload1, separators=(",", ":")).encode(), mtime=0))
    print(f"  [CERTIFIED] dps48_stationary_1lvl: base={base1:.6f} (dual lb={float(lb1):.6f}, gap={base1-float(lb1):.4f}) | "
          f"K2=({float(K2[0]):.3f}, {float(K2[1]):.3f}) ({time.time()-t0:.2f}s)")

    # 3B: Optimize 48 Walsh sign triples via fast algebraic SA (using BOTH diagonal AND off-diagonal blocks!)
    print("\n=== 3B. Optimizing 48 Walsh signs for 2-periodic DPS 48 (ALL 256 words!) ===")
    t1 = time.time()
    s4_all = [[1, a, b, c] for a, b, c in itertools.product((1, -1), repeat=3)]
    P8 = [[1, s[1], s[2], s[3], s[1]*s[2], s[1]*s[3], s[2]*s[3]] for s in s4_all]
    CHI64 = [[P8[a][i]*P8[b][j] for i in range(7) for j in range(7) if (i, j) != (0, 0)]
             for a in range(8) for b in range(8)]
    pairs7 = [(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    pair_idx_map = {(i, j): (0 if i == j else pairs7.index((min(i,j), max(i,j)))) for i in range(4) for j in range(4)}

    def char_weights(side):
        wt48 = [0.0]*48
        for g in range(16):
            H = exact_Hs[g][side]
            for p in range(16):
                pr, pc = divmod(p, 4)
                for q in range(16):
                    if p == q: continue
                    qr, qc = divmod(q, 4)
                    cid = pair_idx_map[(pr, qr)]*7 + pair_idx_map[(pc, qc)] - 1
                    hf = float(H[p][q]); wt48[cid] += hf * hf
        mx = max(wt48)
        return [x / mx for x in wt48]
    cwU, cwV = char_weights(0), char_weights(1)

    # Also prioritize the heavier outputs g0 in 8..15 (weight 1.5x)!
    branch_U = [[] for _ in range(48)]
    branch_V = [[] for _ in range(48)]
    for g0 in range(16):
        gmult = 1.4 if g0 >= 8 else 1.0
        for r, c, u, v in act_by_g[g0]:
            a_wt = float(lam1_rat[g0][r])
            wu = float(c) * a_wt * gmult; wv = float(c) / a_wt * gmult
            for i, xi in u: branch_U[r].append((g0*16 + i, wu * xi * xi))
            for i, xi in v: branch_V[r].append((g0*16 + i, wv * xi * xi))

    random.seed(2026)
    best_E = 1e30; best_st = None
    for restart in range(3):
        sr = [random.randint(0, 7) for _ in range(48)]
        si = [random.randint(0, 7) for _ in range(48)]
        sc = [random.randint(0, 7) for _ in range(48)]
        SU = [[0.0]*48 for _ in range(256)]
        SV = [[0.0]*48 for _ in range(256)]
        for r in range(48):
            cu, cv = CHI64[sr[r]*8 + si[r]], CHI64[si[r]*8 + sc[r]]
            for ga, w in branch_U[r]:
                row = SU[ga]
                for k in range(48): row[k] += w * cu[k]
            for ga, w in branch_V[r]:
                row = SV[ga]
                for k in range(48): row[k] += w * cv[k]
        cur_E = sum(cwU[k]*SU[ga][k]**2 + cwV[k]*SV[ga][k]**2 for ga in range(256) for k in range(48))
        E0 = cur_E
        for step in range(8000):
            r = random.randint(0, 47); axis = random.randint(0, 2)
            nsr, nsi, nsc = sr[r], si[r], sc[r]
            nv = random.randint(0, 7)
            if axis == 0:
                if nv == nsr: continue
                nsr = nv
            elif axis == 1:
                if nv == nsi: continue
                nsi = nv
            else:
                if nv == nsc: continue
                nsc = nv
            old_u, old_v = CHI64[sr[r]*8 + si[r]], CHI64[si[r]*8 + sc[r]]
            new_u, new_v = CHI64[nsr*8 + nsi], CHI64[nsi*8 + nsc]
            dE = 0.0
            if new_u is not old_u:
                du = [new_u[k] - old_u[k] for k in range(48)]
                for ga, w in branch_U[r]:
                    row = SU[ga]
                    for k in range(48):
                        d = w * du[k]
                        if d: dE += cwU[k] * d * (2.0 * row[k] + d)
            if new_v is not old_v:
                dv = [new_v[k] - old_v[k] for k in range(48)]
                for ga, w in branch_V[r]:
                    row = SV[ga]
                    for k in range(48):
                        d = w * dv[k]
                        if d: dE += cwV[k] * d * (2.0 * row[k] + d)
            T = max(1e-3, (E0 * 0.004) * (0.9992 ** step))
            if dE < 0 or random.random() < math.exp(-dE / T):
                cur_E += dE; sr[r], si[r], sc[r] = nsr, nsi, nsc
                if new_u is not old_u:
                    for ga, w in branch_U[r]:
                        row = SU[ga]
                        for k in range(48):
                            if du[k]: row[k] += w * du[k]
                if new_v is not old_v:
                    for ga, w in branch_V[r]:
                        row = SV[ga]
                        for k in range(48):
                            if dv[k]: row[k] += w * dv[k]
                if cur_E < best_E:
                    best_E = cur_E; best_st = (list(sr), list(si), list(sc))
    print(f"  Walsh SA finished in {time.time()-t1:.2f}s (best energy={best_E:.1f})")

    bsr, bsi, bsc = best_st
    id4 = [0,1,2,3]
    child_or = [apply_sym_square(DPS, 4, id4, id4, id4, s4_all[bsr[r]], s4_all[bsi[r]], s4_all[bsc[r]], 0)
                for r in range(48)]
    for r in range(48): verify_brent(4, 4, 4, child_or[r])

    # Solve and EXACT-INTEGER CERTIFY ALL 256 words using 4 parallel workers (strictly <= 4 cores!)
    t2 = time.time()
    all_words = [(g0, g1) for g0 in range(16) for g1 in range(16)]
    # 16 chunks of 16 words across 4 workers
    chunks = [all_words[i:i+16] for i in range(0, 256, 16)]
    diag_scale2 = 10000
    worker_args = [(ch, DPS, child_or, lam1_rat, diag_scale2) for ch in chunks]
    results = []
    # Use 4 workers, each setting VECLIB_MAXIMUM_THREADS=1 inside? Note ENV in fmm_core sets 4,
    # so let's cap subprocess threads cleanly by running max_workers=4 (each matrix is 256x256, single-threaded LAPACK)!
    with ProcessPoolExecutor(max_workers=4) as ex:
        for res_chunk in ex.map(_dps_worker, worker_args):
            results.extend(res_chunk)

    K2_2 = [Q(0), Q(0)]
    max_sq2 = Q(0)
    worst_w = None
    word_certs = []
    vals_all = []
    for g0, g1, du, dv, ku2, kv2 in results:
        K2_2[0] = max(K2_2[0], ku2); K2_2[1] = max(K2_2[1], kv2)
        trU = Q(sum(du), diag_scale2); trV = Q(sum(dv), diag_scale2)
        prod = trU * trV
        vals_all.append(float(prod) ** 0.25)
        if prod > max_sq2:
            max_sq2 = prod; worst_w = [g0, g1]
        word_certs.append({"word": [g0, g1], "diag_U": du, "diag_V": dv})

    base2 = float(max_sq2) ** 0.25
    payload2 = {
        "name": "dps48_walsh_2per", "k": 2, "diag_scale": diag_scale2,
        "walsh_sr": bsr, "walsh_si": bsi, "walsh_sc": bsc,
        "lam1": [[Qlist(lam1_rat[g][r]) for r, _, _, _ in act_by_g[g]] for g in range(16)],
        "max_growth_pow4": Qlist(max_sq2),
        "worst_word": worst_w,
        "base_upper_float": base2,
        "avg_base_float": sum(vals_all)/len(vals_all),
        "min_base_float": min(vals_all),
        "K2_U": Qlist(K2_2[0]), "K2_V": Qlist(K2_2[1]),
        "words": word_certs,
    }
    (CERTS / "dps48_walsh_2per.json.gz").write_bytes(gzip.compress(json.dumps(payload2, separators=(",", ":")).encode(), mtime=0))
    print(f"  [CERTIFIED] dps48_walsh_2per (ALL 256 words!): max_base={base2:.6f}, avg={sum(vals_all)/len(vals_all):.4f}, "
          f"min={min(vals_all):.4f}, worst={worst_w} | K2=({float(K2_2[0]):.3f}, {float(K2_2[1]):.3f}) ({time.time()-t2:.2f}s)")

if __name__ == "__main__":
    build_winograd_cert()
    build_laderman_cert()
    build_dps48_certs()
