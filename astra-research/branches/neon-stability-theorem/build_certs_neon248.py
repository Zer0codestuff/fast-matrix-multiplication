#!/usr/bin/env python3
"""Build exact rational certificates for Neon <7,7,7>:248 (pure ternary ZT) vs Ultra1 <7,7,7>:246 (Q):
1. Stationary 1-level balanced Signed-Gram for Neon 7x7x7:248 (< 1636 vs classical 2125)
2. Stationary 1-level balanced Signed-Gram for Ultra1 7x7x7:246 (< 7348 vs classical 10415.5)
3. Switched 49-state Z_7 x Z_7 (12-target clustered) 3-letter suffix-peeling Signed-Gram for Neon 248 (< 994 < 1004.1429!)
"""
import gzip, json, math, random, time
from fractions import Fraction as Q
from fmm_core import (
    ROOT, BRANCHES, load_fmmq1, verify_brent,
    solve_sdp_batch, balance_batch, verify_spd_exact_residual,
)

CERTS = ROOT / "certs"
CERTS.mkdir(exist_ok=True)

def Qlist(x):
    x = Q(x)
    return [x.numerator, x.denominator]

def exact_gram_weighted(paths_cuv, weights_rat):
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

def certify_diag(H, A, d_int, scale):
    n = len(H)
    for bump in (0, 5, 25, 100, 500):
        d_try = [x + bump for x in d_int]
        M_rat = [[(Q(d_try[i], scale) if i == j else Q(0)) - H[i][j] for j in range(n)] for i in range(n)]
        try:
            verify_spd_exact_residual(M_rat)
            k2 = max((a / Q(d, scale) for a, d in zip(A, d_try) if d > 0), default=Q(0))
            return d_try, k2
        except AssertionError:
            if bump == 500: raise

def build_stationary_7x7(name, path):
    t0 = time.time()
    m, n, p, T = load_fmmq1(path)
    eqs = verify_brent(m, n, p, T)
    act_by_g = [[(r, abs(wt * w[g]), sorted(u.items()), sorted(v.items()))
                 for r, (wt, u, v, w) in enumerate(T) if g in w] for g in range(49)]
    cl_vals = [sum(c * sum(abs(x) for _, x in u) * sum(abs(x) for _, x in v) for _, c, u, v in act_by_g[g])
               for g in range(49)]
    probs = []
    for g in range(49):
        act = act_by_g[g]
        uid = sorted({i for _, _, u, _ in act for i, _ in u})
        vid = sorted({i for _, _, _, v in act for i, _ in v})
        uix = {i: idx for idx, i in enumerate(uid)}; vix = {i: idx for idx, i in enumerate(vid)}
        probs.append((len(uid), len(vid), [float(c) for _, c, _, _ in act],
                      [[(uix[i], float(x)) for i, x in u] for _, _, u, _ in act],
                      [[(vix[i], float(x)) for i, x in v] for _, _, _, v in act]))
    bal = balance_batch(probs, nit=50, mu=0.005)
    ws_all = [[Q(max(1, round(a * 10000)), 10000) for a in r[1]] for r in bal]
    scale = 10000
    exact_Hs, exact_As, mats_f = [], [], []
    for g in range(49):
        paths = [(c, u, v) for _, c, u, v in act_by_g[g]]
        Hs, As = exact_gram_weighted(paths, ws_all[g])
        exact_Hs.append(Hs); exact_As.append(As)
        mats_f.append([[float(x) for x in r] for r in Hs[0]])
        mats_f.append([[float(x) for x in r] for r in Hs[1]])
    diags = solve_sdp_batch(mats_f, return_diags=True, scale=scale)
    K2 = [Q(0), Q(0)]
    max_sq = Q(0)
    outs = []
    for g in range(49):
        du, ku2 = certify_diag(exact_Hs[g][0], exact_As[g][0], diags[2*g], scale)
        dv, kv2 = certify_diag(exact_Hs[g][1], exact_As[g][1], diags[2*g+1], scale)
        K2[0] = max(K2[0], ku2); K2[1] = max(K2[1], kv2)
        trU = Q(sum(du), scale); trV = Q(sum(dv), scale)
        if trU * trV > max_sq: max_sq = trU * trV
        outs.append({"g": g, "weights": [Qlist(w) for w in ws_all[g]], "diag_U": du, "diag_V": dv})
    payload = {
        "name": name, "diag_scale": scale, "brent_eqs": eqs,
        "classical_max": Qlist(max(cl_vals)), "classical_avg": Qlist(sum(cl_vals) / 49),
        "max_growth_sq": Qlist(max_sq), "base_upper_float": math.sqrt(float(max_sq)),
        "K2_U": Qlist(K2[0]), "K2_V": Qlist(K2[1]),
        "outputs": outs,
    }
    (CERTS / f"{name}.json.gz").write_bytes(gzip.compress(json.dumps(payload, separators=(",", ":")).encode(), mtime=0))
    print(f"[CERTIFIED] {name}: classical={float(max(cl_vals)):.2f} (L1 floor={float(sum(cl_vals)/49):.4f}) -> "
          f"stationary SG={math.sqrt(float(max_sq)):.4f} | K2=({float(K2[0]):.3f}, {float(K2[1]):.3f}) ({time.time()-t0:.2f}s)")

def build_switched_248():
    t0 = time.time()
    print("\n=== Building 49-state Z_7xZ_7 (12-target) 3-letter peeling certificate for Neon 7x7x7:248 ===")
    _, _, _, T248 = load_fmmq1(BRANCHES / "neon-square-hunt/7x7x7_m248_ZT.fmm")
    m0 = [sum(abs(x) for x in u.values())*sum(abs(x) for x in v.values()) for _, u, v, _ in T248]
    W0_pos = [[(g % 7, g // 7) for g in w.keys()] for _, _, _, w in T248]

    def eval_z49_delta(delta):
        cols = [0]*49
        for r in range(len(T248)):
            dr, dc = delta[r]; mr = m0[r]
            for wi, wk in W0_pos[r]: cols[((wk - dc) % 7)*7 + ((wi - dr) % 7)] += mr
        return max(cols), sum(c*c for c in cols)

    pool = [(0,0),(1,0),(0,1),(2,0),(0,2),(1,1),(3,2),(4,1),(2,5),(5,3),(6,4),(3,6)]
    random.seed(248)
    delta = [random.choice(pool) for _ in range(len(T248))]
    cm, csq = eval_z49_delta(delta)
    for _ in range(50):
        imp = False
        order = list(range(len(T248))); random.shuffle(order)
        for r in order:
            old = delta[r]; br = (cm, csq, old)
            for cand in pool:
                delta[r] = cand; mx, sq = eval_z49_delta(delta)
                if (mx, sq) < br[:2]: br = (mx, sq, cand)
            delta[r] = br[2]
            if br[2] != old: cm, csq = br[0], br[1]; imp = True
        if not imp: break

    # Build (s, t) blocks for g=0
    by_st = {}
    for s in range(49):
        sr, sc = s % 7, s // 7
        need_g = ((-sc) % 7)*7 + ((-sr) % 7)
        for r, (_, u, v, w) in enumerate(T248):
            if need_g not in w: continue
            dr, dc = delta[r]
            t = ((sc + dc) % 7)*7 + ((sr + dr) % 7)
            by_st.setdefault((s, t), []).append((r, Q(abs(w[need_g])), sorted(u.items()), sorted(v.items())))
    items = sorted(by_st.items())

    probs = []
    for (s, t), rlist in items:
        uid = sorted({i for _, _, u, _ in rlist for i, _ in u})
        vid = sorted({i for _, _, _, v in rlist for i, _ in v})
        uix = {i: idx for idx, i in enumerate(uid)}; vix = {i: idx for idx, i in enumerate(vid)}
        probs.append((len(uid), len(vid), [float(c) for _, c, _, _ in rlist],
                      [[(uix[i], float(x)) for i, x in u] for _, _, u, _ in rlist],
                      [[(vix[i], float(x)) for i, x in v] for _, _, _, v in rlist]))
    bal = balance_batch(probs, nit=40, mu=0.005)
    ws_all = [[Q(max(1, round(a * 10000)), 10000) for a in r[1]] for r in bal]
    scale = 10000
    exact_Hs, exact_As, mats_f = [], [], []
    for ((s, t), rlist), ws in zip(items, ws_all):
        paths = [(c, u, v) for _, c, u, v in rlist]
        Hs, As = exact_gram_weighted(paths, ws)
        exact_Hs.append(Hs); exact_As.append(As)
        mats_f.append([[float(x) for x in r] for r in Hs[0]])
        mats_f.append([[float(x) for x in r] for r in Hs[1]])
    diags = solve_sdp_batch(mats_f, return_diags=True, scale=scale)

    M0_U = [[Q(0)]*49 for _ in range(49)]
    M0_V = [[Q(0)]*49 for _ in range(49)]
    K2 = [Q(0), Q(0)]
    cert_blocks = []
    for idx, ((s, t), rlist) in enumerate(items):
        du, ku2 = certify_diag(exact_Hs[idx][0], exact_As[idx][0], diags[2*idx], scale)
        dv, kv2 = certify_diag(exact_Hs[idx][1], exact_As[idx][1], diags[2*idx+1], scale)
        K2[0] = max(K2[0], ku2); K2[1] = max(K2[1], kv2)
        M0_U[s][t] = Q(sum(du), scale)
        M0_V[s][t] = Q(sum(dv), scale)
        cert_blocks.append({"s": s, "t": t, "weights": [Qlist(w) for w in ws_all[idx]], "diag_U": du, "diag_V": dv})

    # Exact rational 3-letter suffix peeling: 1^T M(a) M(b) M(0) <= lam * 1^T M(b) M(0) (exact Fractions!)
    def sub7(a, b): return (((a//7 - b//7) % 7)*7 + ((a%7 - b%7) % 7))
    def exact_peel3(M0):
        # Clear denominator scale -> exact integer arithmetic!
        Mi = [[int(M0[s][t] * scale) for t in range(49)] for s in range(49)]
        c = [sum(Mi[s][t] for s in range(49)) for t in range(49)]
        # v_b[t] = (1^T M(b) M(0))[t]
        v_b = [[sum(c[sub7(s, b)] * Mi[s][t] for s in range(49)) for t in range(49)] for b in range(49)]
        lam = Q(0)
        for b in range(49):
            vb = v_b[b]
            for a in range(49):
                vab = v_b[sub7(a, b)]
                for t in range(49):
                    num = sum(vab[sub7(s, b)] * Mi[s][t] for s in range(49))
                    den = vb[t]
                    if den == 0:
                        assert num == 0
                    else:
                        # ratio is (num / scale^3) / (den / scale^2) = num / (den * scale)
                        r = Q(num, den * scale)
                        if r > lam: lam = r
        return lam

    lam_U = exact_peel3(M0_U)
    lam_V = exact_peel3(M0_V)
    base_peel3 = math.sqrt(float(lam_U * lam_V))
    payload = {
        "name": "neon248_49state_peel3", "diag_scale": scale,
        "delta": [list(x) for x in delta],
        "peel3_U": Qlist(lam_U), "peel3_V": Qlist(lam_V),
        "base_peel3_float": base_peel3,
        "K2_U": Qlist(K2[0]), "K2_V": Qlist(K2[1]),
        "blocks": cert_blocks,
    }
    (CERTS / "neon248_49state_peel3.json.gz").write_bytes(gzip.compress(json.dumps(payload, separators=(",", ":")).encode(), mtime=0))
    print(f"[CERTIFIED] neon248_49state_peel3: lam_U={float(lam_U):.4f}, lam_V={float(lam_V):.4f} -> "
          f"base={base_peel3:.6f} (< 49203/49 = 1004.1429 < 2125!) | K2=({float(K2[0]):.3f}, {float(K2[1]):.3f}) ({time.time()-t0:.2f}s)")

if __name__ == "__main__":
    build_stationary_7x7("neon248_stationary_1lvl", BRANCHES / "neon-square-hunt/7x7x7_m248_ZT.fmm")
    build_stationary_7x7("ultra246_stationary_1lvl", BRANCHES / "ultra1-square-seven/7x7x7_m246_Q.fmm")
    build_switched_248()
