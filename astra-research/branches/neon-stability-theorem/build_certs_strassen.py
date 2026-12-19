#!/usr/bin/env python3
"""Build exact rational Signed-Gram certificates + exact integer dual lower-bound witnesses for Strassen:
1. Pure 2-state transpose-switched (13, 19) + col+in+T at k=4 (BAL) + dual
2. 8-orientation complement-mask (108, 19, 13, 114) at p=3 (BAL) + dual
3. 8-orientation complement-mask (108, 19, 13, 114) at p=4 (BAL) + dual
4. 8-orientation complement-mask (108, 19, 13, 114) at p=5 (BAL or UNBAL)
Every certificate is saved to certs/*.json.gz with exact rational Fractions (encoded as [num, den]).
"""
import gzip, itertools, json, math, os, time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
from fmm_core import (
    ROOT, strassen_2x2, apply_sym_square, verify_brent,
    solve_sdp_batch, balance_batch, verify_spd_exact_residual,
    propose_dual_witness, verify_dual_block_exact,
)

CERTS = ROOT / "certs"
CERTS.mkdir(exist_ok=True)
_, _, _, STRAS = strassen_2x2()
P0 = [0, 4, 3, 2, 1, 6, 5]
ORB_MAP = [0, 1, 2, 2, 1, 3, 3]

def Qlist(x):
    x = Q(x)
    return [x.numerator, x.denominator]

def make_stras(p1, p2, p3, s1, s2, s3, tr):
    p_r = [p1, 1-p1]; p_i = [p2, 1-p2]; p_c = [p3, 1-p3]
    s_r = [1, -1 if s1 else 1]; s_i = [1, -1 if s2 else 1]; s_c = [1, -1 if s3 else 1]
    terms = apply_sym_square(STRAS, 2, p_r, p_i, p_c, s_r, s_i, s_c, tr)
    verify_brent(2, 2, 2, terms)
    return ([sorted(u.items()) for _, u, _, _ in terms],
            [sorted(v.items()) for _, _, v, _ in terms],
            [w for _, _, _, w in terms])

def kron2(a, b):
    return [(i*4 + j, x*y) for i, x in a for j, y in b]

def build_2state_automaton():
    syms = [(0,0,0, 0,0,0, 0), (0,1,1, 0,0,0, 1)]
    orients = [make_stras(*s) for s in syms]
    trans = [[(13 >> r) & 1 for r in range(7)], [(19 >> r) & 1 for r in range(7)]]
    return syms, orients, trans

def build_8orient_p_automaton(p, ms1_0=108, ms3_0=19):
    # Conjugate masks for parity 1
    def conj_p0(m):
        bits = [(m >> r) & 1 for r in (0, 1, 2, 5)]
        c = [bits[0], bits[2], bits[1], bits[3]]
        return sum(c[ORB_MAP[r]] << r for r in range(7))
    ms1_1 = conj_p0(ms3_0) # 13
    ms3_1 = conj_p0(ms1_0) # 114
    O8_syms = [(0, a, a, (sb>>0)&1, 0, (sb>>1)&1, a) for sb in range(4) for a in range(2)]
    O8_or = [make_stras(*s) for s in O8_syms]
    def nxt(st, r):
        a = st & 1; sb = st >> 1; s1 = sb & 1; s3 = sb >> 1
        na = ((13 if a == 0 else 19) >> r) & 1
        ns1 = s1 ^ (((ms1_0 if a == 0 else ms1_1) >> r) & 1)
        ns3 = s3 ^ (((ms3_0 if a == 0 else ms3_1) >> r) & 1)
        return na | ((ns1 | (ns3 << 1)) << 1)
    syms = [O8_syms[0], O8_syms[1]]
    orients = [O8_or[0], O8_or[1]]
    trans = [[2 + nxt(0, r) for r in range(7)], [2 + nxt(1, r) for r in range(7)]]
    for lvl in range(1, p):
        next_id = 2 + 8*lvl
        for st in range(8):
            syms.append(O8_syms[st])
            orients.append(O8_or[st])
            if lvl < p - 1:
                trans.append([next_id + nxt(st, r) for r in range(7)])
            else:
                m = 13 if (st & 1) == 0 else 19
                trans.append([(m >> r) & 1 for r in range(7)])
    return syms, orients, trans

def exact_gram_from_paths(paths, weights_rat):
    """Build exact rational Gram matrices H_U, H_V and absolute row-sum diagonals A_U, A_V."""
    out_H, out_A = [], []
    for side in (0, 1):
        ids = sorted({i for p in paths for i, _ in p[side]})
        ix = {i: idx for idx, i in enumerate(ids)}
        n = len(ids)
        # Clear denominator of weights_rat on this side
        ws = [w if side == 0 else Q(1, w) for w in weights_rat]
        den = math.lcm(*(w.denominator for w in ws))
        wi = [int(w * den) for w in ws]
        G_int = [[0]*n for _ in range(n)]
        A_int = [0]*n
        for (u, v), a in zip(paths, wi):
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

def build_strassen_cert(name, syms, orients, trans, k, use_bal=True, nit=60, mu=0.005, diag_scale=100000, build_dual=True):
    t0 = time.time()
    words = list(itertools.product(range(2), repeat=k))
    blocks = []
    for wi, word in enumerate(words):
        for s0 in range(2):
            by_t = [[], []]
            def rec(j, s, u, v):
                if j == k: by_t[s].append((u, v)); return
                Us, Vs, Ws = orients[s]; g = word[j]
                for r in range(7):
                    if g in Ws[r]: rec(j+1, trans[s][r], kron2(u, Us[r]), kron2(v, Vs[r]))
            rec(0, s0, [(0, 1)], [(0, 1)])
            for t in range(2): blocks.append((wi, s0, t, by_t[t]))

    # Step 1: get per-path rational weights
    if use_bal:
        probs = []
        for wi, s0, t, paths in blocks:
            uid = sorted({i for u, _ in paths for i, _ in u})
            vid = sorted({i for _, v in paths for i, _ in v})
            uix = {i: idx for idx, i in enumerate(uid)}
            vix = {i: idx for idx, i in enumerate(vid)}
            probs.append((len(uid), len(vid), [1.0]*len(paths),
                          [[(uix[i], float(x)) for i, x in u] for u, _ in paths],
                          [[(vix[i], float(x)) for i, x in v] for _, v in paths]))
        bal_res = balance_batch(probs, nit=nit, mu=mu)
        raw_weights = [[Q(max(1, round(a * 100000)), 100000) for a in res[1]] for res in bal_res]
    else:
        raw_weights = [[Q(len(v), len(u)) for u, v in paths] for _, _, _, paths in blocks]
        # Solve once to rescale each block so tr(D_U) ~ tr(D_V)!
        mats0 = []
        for (_, _, _, paths), ws in zip(blocks, raw_weights):
            Hs, _ = exact_gram_from_paths(paths, ws)
            mats0.extend([[float(x) for x in r] for r in H] for H in Hs)
        tr0 = solve_sdp_batch(mats0)
        for bi in range(len(blocks)):
            scale_a = Q(max(1, round(100000 * math.sqrt(tr0[2*bi+1] / tr0[2*bi]))), 100000)
            raw_weights[bi] = [w * scale_a for w in raw_weights[bi]]

    # Step 2: Build exact rational Grams and get integer diagonals on diag_scale grid
    exact_Hs = []
    exact_As = []
    mats_f = []
    for (_, _, _, paths), ws in zip(blocks, raw_weights):
        Hs, As = exact_gram_from_paths(paths, ws)
        exact_Hs.append(Hs); exact_As.append(As)
        mats_f.append([[float(x) for x in r] for r in Hs[0]])
        mats_f.append([[float(x) for x in r] for r in Hs[1]])

    diags_int = solve_sdp_batch(mats_f, return_diags=True, scale=diag_scale)

    # Step 3: Exact verification of EVERY block + compute exact rational caps, K_U^2, K_V^2
    M_U = [[[Q(0)]*2 for _ in range(2)] for _ in range(len(words))]
    M_V = [[[Q(0)]*2 for _ in range(2)] for _ in range(len(words))]
    K2 = [Q(0), Q(0)]
    cert_blocks = []
    for bi, (wi, s0, t, paths) in enumerate(blocks):
        du_int = diags_int[2*bi]
        dv_int = diags_int[2*bi + 1]
        for side, d_int in ((0, du_int), (1, dv_int)):
            H = exact_Hs[bi][side]
            A = exact_As[bi][side]
            n = len(H)
            # Ensure strict SPD with tiny bump if needed (usually already passes!)
            for bump in (0, 5, 25, 100):
                d_try = [x + bump for x in d_int]
                M_rat = [[(Q(d_try[i], diag_scale) if i == j else Q(0)) - H[i][j] for j in range(n)] for i in range(n)]
                try:
                    verify_spd_exact_residual(M_rat)
                    if side == 0: du_int = d_try
                    else: dv_int = d_try
                    break
                except AssertionError:
                    if bump == 100: raise
            d_final = du_int if side == 0 else dv_int
            for a_val, d_val in zip(A, d_final):
                K2[side] = max(K2[side], a_val / Q(d_val, diag_scale))
        M_U[wi][s0][t] = Q(sum(du_int), diag_scale)
        M_V[wi][s0][t] = Q(sum(dv_int), diag_scale)
        cert_blocks.append({
            "word": list(words[wi]), "s": s0, "t": t,
            "weights": [Qlist(w) for w in raw_weights[bi]],
            "diag_U": du_int, "diag_V": dv_int,
        })

    cap_U = max(max(M_U[wi][0][t] + M_U[wi][1][t] for t in range(2)) for wi in range(len(words)))
    cap_V = max(max(M_V[wi][0][t] + M_V[wi][1][t] for t in range(2)) for wi in range(len(words)))
    base_float = float(cap_U * cap_V) ** (0.5 / k)

    # Check exact rational binary16 (eps = 2^-11) effective exponential base!
    # B_eff(eps) <= B * (1+eps)^2 * [1 + max(K_U, K_V) * ((1+eps)^k - 1)]^(2/k)
    # Using rational upper bound: K_max^2 = max(K2[0], K2[1]), take rational K_hi > sqrt(K_max^2)
    eps16 = Q(1, 2048)
    eta16 = (1 + eps16)**k - 1
    kmax_sq = max(K2[0], K2[1])
    k_hi = Q(math.isqrt(int(kmax_sq * 1000000)) + 1, 1000)
    assert k_hi * k_hi >= kmax_sq
    # (B_eff_hi)^(2k) = (cap_U * cap_V) * (1+eps)^(4k) * (1 + k_hi * eta16)^4
    b16_pow_2k = (cap_U * cap_V) * ((1 + eps16)**(4*k)) * ((1 + k_hi * eta16)**4)
    b16_float = float(b16_pow_2k) ** (0.5 / k)

    payload = {
        "name": name, "k": k, "diag_scale": diag_scale,
        "states": [list(s) for s in syms], "trans": trans,
        "cap_U": Qlist(cap_U), "cap_V": Qlist(cap_V),
        "K2_U": Qlist(K2[0]), "K2_V": Qlist(K2[1]),
        "base_upper_float": base_float,
        "binary16_K_hi": Qlist(k_hi),
        "binary16_eff_pow_2k": Qlist(b16_pow_2k),
        "binary16_eff_float": b16_float,
        "blocks": cert_blocks,
    }
    out_path = CERTS / f"{name}.json.gz"
    out_path.write_bytes(gzip.compress(json.dumps(payload, separators=(",", ":")).encode(), mtime=0))
    print(f"[CERTIFIED] {name}: k={k} cap_U={float(cap_U):.4f} cap_V={float(cap_V):.4f} -> base={base_float:.6f} | "
          f"K2=({float(K2[0]):.3f}, {float(K2[1]):.3f}) | bin16_eff={b16_float:.6f} ({time.time()-t0:.2f}s)")

    # Step 4: Build exact integer dual lower-bound witness on worst (word, t)!
    if build_dual:
        t1 = time.time()
        # Find worst (wi, t)
        best_dual = (Q(0), None, None, None)
        # Test top 4 worst (wi, t) pairs to get tightest dual bound!
        scored = sorted([(M_U[wi][0][t] + M_U[wi][1][t] + M_V[wi][0][t] + M_V[wi][1][t], wi, t)
                         for wi in range(len(words)) for t in range(2)], reverse=True)
        denom_D = 1 << 20
        for _, wi, t in scored[:4]:
            # blocks for (wi, s=0, t) and (wi, s=1, t) are at indices wi*4 + t and wi*4 + 2 + t
            wits = []
            tot_lb = Q(0)
            for s0 in (0, 1):
                bi = wi * 4 + s0 * 2 + t
                paths = blocks[bi][3]
                H_u, H_v = exact_Hs[bi]
                du_rat = [Q(x, diag_scale) for x in cert_blocks[bi]["diag_U"]]
                dv_rat = [Q(x, diag_scale) for x in cert_blocks[bi]["diag_V"]]
                X_u = propose_dual_witness(H_u, du_rat, denom_D)
                X_v = propose_dual_witness(H_v, dv_rat, denom_D)
                uid = sorted({i for u, _ in paths for i, _ in u})
                vid = sorted({i for _, v in paths for i, _ in v})
                uix = {i: idx for idx, i in enumerate(uid)}
                vix = {i: idx for idx, i in enumerate(vid)}
                idx_paths = [(Q(1), [(uix[i], x) for i, x in u], [(vix[j], y) for j, y in v]) for u, v in paths]
                lb_s = verify_dual_block_exact(idx_paths, X_u, X_v, denom_D)
                tot_lb += lb_s
                wits.append({"s": s0, "X_u": X_u, "X_v": X_v})
            if tot_lb > best_dual[0]:
                best_dual = (tot_lb, list(words[wi]), t, wits)
        lb_val, lb_word, lb_t, lb_wits = best_dual
        lb_float = float(lb_val) ** (1.0 / k)
        dual_payload = {
            "name": name + "_dual", "k": k, "denom_D": denom_D,
            "selected_word": lb_word, "terminal": lb_t,
            "lower_group": Qlist(lb_val),
            "lower_base_float": lb_float,
            "witnesses": lb_wits,
        }
        dpath = CERTS / f"{name}_dual.json.gz"
        dpath.write_bytes(gzip.compress(json.dumps(dual_payload, separators=(",", ":")).encode(), mtime=0))
        print(f"  [DUAL CERTIFIED] {name}_dual: word={lb_word} t={lb_t} -> lower_base={lb_float:.6f} "
              f"(gap={base_float - lb_float:.6f}) ({time.time()-t1:.2f}s)")

if __name__ == "__main__":
    # 1. Pure 2-state transpose-switched Strassen at k=4 BAL
    s2, o2, t2 = build_2state_automaton()
    build_strassen_cert("strassen_2state_k4", s2, o2, t2, k=4, use_bal=True, nit=70, mu=0.003, build_dual=True)

    # 2. 8-orientation (108, 19, 13, 114) at p=3 BAL
    s3, o3, t3 = build_8orient_p_automaton(3)
    build_strassen_cert("strassen_8orient_p3", s3, o3, t3, k=3, use_bal=True, nit=80, mu=0.005, build_dual=True)

    # 3. 8-orientation (108, 19, 13, 114) at p=4 BAL
    s4, o4, t4 = build_8orient_p_automaton(4)
    build_strassen_cert("strassen_8orient_p4", s4, o4, t4, k=4, use_bal=True, nit=80, mu=0.005, build_dual=True)

    # 4. 8-orientation (108, 19, 13, 114) at p=5 BAL + dual!
    s5, o5, t5 = build_8orient_p_automaton(5)
    build_strassen_cert("strassen_8orient_p5_bal", s5, o5, t5, k=5, use_bal=True, nit=50, mu=0.005, build_dual=True)
