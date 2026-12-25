#!/usr/bin/env python3
"""
Standalone exact-arithmetic verifier for:
  "Beyond Weak Border Apolarity: Sharp Coupled (201)+(102)+(202) Lower Bounds
   and Exact Small-Format World Records for M_<3, v, w>"

ZERO floating-point arithmetic is used in any proof check (all linear algebra is
exact over Q or Z[t]; all radical and Bernstein polynomial bounds use exact
integer/Fraction arithmetic).

Run:
    python3 verify.py
Expected: exit code 0 in < 25 seconds.
"""

import itertools
import json
import math
from collections import defaultdict
from fractions import Fraction


# =============================================================================
# 0. EXACT LINEAR ALGEBRA OVER Q AND Z[t] (ZERO FLOATS!)
# =============================================================================

def rank_Q(rows):
    """Exact rank over Q using sparse Fraction row reduction."""
    pivots = {}
    for r in rows:
        row = {c: Fraction(v) for c, v in r.items() if v != 0}
        while row:
            c = min(row)
            if c in pivots:
                piv = pivots[c]
                f = row[c]
                for pc, pv in piv.items():
                    nv = row.get(pc, Fraction(0)) - f * pv
                    if nv == 0:
                        row.pop(pc, None)
                    else:
                        row[pc] = nv
            else:
                inv = Fraction(1) / row[c]
                pivots[c] = {pc: pv * inv for pc, pv in row.items()}
                break
    return len(pivots)


def rank_Z_exact(rows):
    """
    Fast exact rank over Q using integer-scaled row elimination (fraction-free
    with gcd content reduction). Identical mathematically to rank_Q, ~10x faster
    for sparse {-1, 0, 1, 2} matrices.
    """
    pivots = {}
    for r in rows:
        row = {c: int(v) for c, v in r.items() if v != 0}
        while row:
            c = min(row)
            if c in pivots:
                piv = pivots[c]
                a = row[c]
                b = piv[c]
                g = math.gcd(abs(a), abs(b))
                ma = a // g
                mb = b // g
                if mb != 1:
                    for col in list(row.keys()):
                        row[col] *= mb
                for pc, pv in piv.items():
                    nv = row.get(pc, 0) - ma * pv
                    if nv == 0:
                        row.pop(pc, None)
                    else:
                        row[pc] = nv
            else:
                # Normalize sign and content gcd
                cg = 0
                for v in row.values():
                    cg = math.gcd(cg, abs(v))
                    if cg == 1:
                        break
                if row[c] < 0:
                    cg = -cg
                if cg != 1:
                    row = {col: v // cg for col, v in row.items()}
                pivots[c] = row
                break
    return len(pivots)


# Primitive integer polynomial arithmetic Z[t]
def pz_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def pz_prim(p):
    p = pz_trim(p)
    if not p:
        return ()
    g = 0
    for x in p:
        g = math.gcd(g, abs(x))
    if p[-1] < 0:
        g = -g
    return tuple(x // g for x in p)


def pz_add(a, b):
    res = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        res[i] += x
    for i, x in enumerate(b):
        res[i] += x
    return pz_trim(res)


def pz_sub(a, b):
    res = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        res[i] += x
    for i, x in enumerate(b):
        res[i] -= x
    return pz_trim(res)


def pz_mul(a, b):
    if not a or not b:
        return ()
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    return pz_trim(res)


def pz_prem(a, b):
    r = list(a)
    lb = b[-1]
    while len(r) >= len(b):
        c = r[-1]
        s = len(r) - len(b)
        g = math.gcd(abs(c), abs(lb))
        mr = lb // g
        mb = c // g
        r = [x * mr for x in r]
        for i in range(len(b)):
            r[s + i] -= mb * b[i]
        while r and r[-1] == 0:
            r.pop()
    return pz_prim(r)


def pz_gcd(a, b):
    a, b = pz_prim(a), pz_prim(b)
    while b:
        a, b = b, pz_prem(a, b)
    return a


def pz_divexact(a, b):
    if not a:
        return ()
    r = list(a)
    lb = b[-1]
    q = [0] * (len(a) - len(b) + 1)
    while len(r) >= len(b):
        assert r[-1] % lb == 0
        c = r[-1] // lb
        s = len(r) - len(b)
        q[s] = c
        for i in range(len(b)):
            r[s + i] -= c * b[i]
        while r and r[-1] == 0:
            r.pop()
    assert not r
    return pz_trim(q)


def rank_Zt_exact(rows_poly):
    """
    Exact fraction-free Gaussian elimination over Z[t].
    Returns (generic_rank, bad_polys), where bad_polys is a set of primitive
    non-constant polynomials in Z[t] such that for every t0 in C where no
    polynomial in bad_polys vanishes, the specialized matrix M(t0) has rank
    EXACTLY equal to generic_rank.
    """
    const_rows = [r for r in rows_poly if all(len(pz_trim(v)) <= 1 for v in r.values())]
    poly_rows = [r for r in rows_poly if any(len(pz_trim(v)) > 1 for v in r.values())]
    pivots = {}
    bad_polys = set()
    for r in const_rows + poly_rows:
        row = {c: pz_trim(v) for c, v in r.items() if pz_trim(v)}
        while True:
            hit = [c for c in row if c in pivots]
            if not hit:
                break
            c = min(hit, key=lambda col: (len(pivots[col][col]), col))
            piv = pivots[c]
            a = row[c]
            b = piv[c]
            g = pz_gcd(a, b)
            ca = 0
            for x in a:
                ca = math.gcd(ca, abs(x))
            cb = 0
            for x in b:
                cb = math.gcd(cb, abs(x))
            gc = math.gcd(ca, cb)
            a1 = pz_divexact(tuple(x // ca for x in a), g)
            b1 = pz_divexact(tuple(x // cb for x in b), g)
            ma = ca // gc
            mb = cb // gc
            a1 = tuple(x * ma for x in a1)
            b1 = tuple(x * mb for x in b1)
            if len(b1) > 1:
                bad_polys.add(pz_prim(b1))
            new_row = {}
            for col in set(row.keys()) | set(piv.keys()):
                val = pz_sub(pz_mul(b1, row.get(col, ())), pz_mul(a1, piv.get(col, ())))
                if val:
                    new_row[col] = val
            if new_row:
                cg = 0
                for v in new_row.values():
                    for x in v:
                        cg = math.gcd(cg, abs(x))
                if cg > 1:
                    new_row = {col: tuple(x // cg for x in v) for col, v in new_row.items()}
            row = new_row
        if row:
            c = min(row.keys(), key=lambda col: (len(row[col]), col))
            pv = pz_prim(row[c])
            if len(pv) > 1:
                bad_polys.add(pv)
            pivots[c] = row
    return len(pivots), bad_polys


def sqrt_bounds(frac, den=10**9):
    """Return exact rational (lo, hi) with lo^2 <= frac <= hi^2 and hi - lo <= 1/den."""
    frac = Fraction(frac)
    assert frac >= 0
    num = frac.numerator * den * den
    q = frac.denominator
    m = math.isqrt(num // q)
    while (m + 1) * (m + 1) * q <= num:
        m += 1
    while m * m * q > num:
        m -= 1
    lo = Fraction(m, den)
    hi = Fraction(m, den) if m * m * q == num else Fraction(m + 1, den)
    assert lo * lo <= frac <= hi * hi
    return lo, hi


# =============================================================================
# 1. COMPLETE B_U-SUBMODULE POSET OF sl_3 AND BLOCK OPERATORS
# =============================================================================

E3 = {(j, p): {(j, p): 1} for j in range(3) for p in range(3) if j != p}
H1 = {(0, 0): 1, (1, 1): -1}
H2 = {(1, 1): 1, (2, 2): -1}
H_21 = {(0, 0): 2, (1, 1): -1, (2, 2): -1}
H_12 = {(0, 0): 1, (1, 1): 1, (2, 2): -2}

SUBS_DISCRETE = {
    "0": [],
    "1": [E3[(0, 2)]],
    "2a": [E3[(0, 2)], E3[(0, 1)]],
    "2b": [E3[(0, 2)], E3[(1, 2)]],
    "3ab": [E3[(0, 2)], E3[(0, 1)], E3[(1, 2)]],
    "3ah": [E3[(0, 2)], E3[(0, 1)], H_21],
    "3bh": [E3[(0, 2)], E3[(1, 2)], H_12],
    "4_21": [E3[(0, 2)], E3[(0, 1)], E3[(1, 2)], H_21],
    "4_12": [E3[(0, 2)], E3[(0, 1)], E3[(1, 2)], H_12],
    "5b": [E3[(0, 2)], E3[(0, 1)], E3[(1, 2)], H1, H2],
    "5a": [E3[(0, 2)], E3[(0, 1)], E3[(1, 2)], H1, E3[(1, 0)]],
    "5c": [E3[(0, 2)], E3[(0, 1)], E3[(1, 2)], H2, E3[(2, 1)]],
    "6a": [E3[(0, 2)], E3[(0, 1)], E3[(1, 2)], H1, H2, E3[(1, 0)]],
    "6c": [E3[(0, 2)], E3[(0, 1)], E3[(1, 2)], H1, H2, E3[(2, 1)]],
    "7": [E3[(0, 2)], E3[(0, 1)], E3[(1, 2)], H1, H2, E3[(1, 0)], E3[(2, 1)]],
    "8": [E3[(0, 2)], E3[(0, 1)], E3[(1, 2)], H1, H2, E3[(1, 0)], E3[(2, 1)], E3[(2, 0)]],
}

DISCRETE_NAMES = list(SUBS_DISCRETE.keys())
ALL17_NAMES = [
    "0", "1", "2a", "2b", "3ab", "3ah", "3bh", "4_21", "4_12",
    "4_gen", "5b", "5a", "5c", "6a", "6c", "7", "8",
]
SUB_DIM = {n: (4 if n == "4_gen" else len(SUBS_DISCRETE[n])) for n in ALL17_NAMES}

# Build F = C*I_3 + M in U^* otimes U (basis (i, l) corresponding to u^i otimes u_l;
# note M acts as (l, i) -> (i, l) matching standard transpose convention)
def build_F_int(name):
    res = [{(i, i): 1 for i in range(3)}]
    for M in SUBS_DISCRETE[name]:
        res.append({(i, l): v for (l, i), v in M.items() if v != 0})
    return res


def tr_F_int(F):
    return [{(l, i): v for (i, l), v in vec.items()} for vec in F]


F_INT = {n: build_F_int(n) for n in DISCRETE_NAMES}
F_INT_T = {n: tr_F_int(F_INT[n]) for n in DISCRETE_NAMES}
# Generic representative t = 2 (diag(1, 2, -3)) and t = inf (diag(0, 1, -1))
F_4GEN_REP = [
    {(0, 0): 1, (1, 1): 1, (2, 2): 1},
    {(0, 2): 1}, {(0, 1): 1}, {(1, 2): 1},
    {(0, 0): 1, (1, 1): 2, (2, 2): -3},
]
F_4GEN_INF = [
    {(0, 0): 1, (1, 1): 1, (2, 2): 1},
    {(0, 2): 1}, {(0, 1): 1}, {(1, 2): 1},
    {(1, 1): 1, (2, 2): -1},
]

PAIR3 = {(0, 1): 0, (0, 2): 1, (1, 2): 2}


def compute_D201(F):
    rows = []
    for i1 in range(3):
        for vec in F:
            row = {}
            for (i2, l), val in vec.items():
                if i1 == i2:
                    continue
                ia, s = (PAIR3[(i1, i2)], 1) if i1 < i2 else (PAIR3[(i2, i1)], -1)
                col = ia * 3 + l
                row[col] = row.get(col, 0) + s * val
            rows.append(row)
    return 3 * len(F) - rank_Z_exact(rows)


def compute_K201(F1, F2):
    rows = [{(i1 * 3 + i2) * 3 + l: val for (i2, l), val in vec.items()} for i1 in range(3) for vec in F2]
    rows += [{(i1 * 3 + i2) * 3 + l: val for (i1, l), val in vec.items()} for i2 in range(3) for vec in F1]
    return len(rows) - rank_Z_exact(rows)


def compute_K11(F):
    rows = []
    for vec in F:
        for i2 in range(3):
            for l2 in range(3):
                row = {}
                for (i1, l1), val in vec.items():
                    if i1 == i2 or l1 == l2:
                        continue
                    ia, sa = (PAIR3[(i1, i2)], 1) if i1 < i2 else (PAIR3[(i2, i1)], -1)
                    ic, sc = (PAIR3[(l1, l2)], 1) if l1 < l2 else (PAIR3[(l2, l1)], -1)
                    col = ia * 3 + ic
                    row[col] = row.get(col, 0) + sa * sc * val
                rows.append(row)
    return len(rows) - rank_Z_exact(rows)


def compute_K12(F0, F1):
    rows = []
    for sign, F, swap in [(1, F0, False), (-1, F1, True)]:
        for vec in F:
            for i2 in range(3):
                for l2 in range(3):
                    row = {}
                    for (i1, l1), val in vec.items():
                        if l1 == l2:
                            continue
                        ic, sc = (PAIR3[(l1, l2)], 1) if l1 < l2 else (PAIR3[(l2, l1)], -1)
                        col = ((i2 * 3 + i1) if swap else (i1 * 3 + i2)) * 3 + ic
                        row[col] = row.get(col, 0) + sign * sc * val
                    rows.append(row)
    return len(rows) - rank_Z_exact(rows)


def cell_rows_int(F, pos):
    rows = []
    for vec in F:
        for i2 in range(3):
            for l2 in range(3):
                if pos == 0:
                    rows.append({((i1 * 3 + i2) * 3 + l1) * 3 + l2: val for (i1, l1), val in vec.items()})
                elif pos == 1:
                    rows.append({((i2 * 3 + i1) * 3 + l1) * 3 + l2: -val for (i1, l1), val in vec.items()})
                elif pos == 2:
                    rows.append({((i1 * 3 + i2) * 3 + l2) * 3 + l1: -val for (i1, l1), val in vec.items()})
                else:
                    rows.append({((i2 * 3 + i1) * 3 + l2) * 3 + l1: val for (i1, l1), val in vec.items()})
    return rows


# Directional monotone integer weight squares hr^2 (rows) and hc^2 (cols)
HR2 = {
    "0": 0, "1": 4, "2a": 13, "2b": 9, "3ab": 19, "3ah": 21, "3bh": 12,
    "4_21": 27, "4_12": 23, "4_gen": 31, "5b": 31, "5a": 36, "5c": 33,
    "6a": 39, "6c": 35, "7": 43, "8": 47,
}
HC2 = {
    "0": 0, "1": 4, "2a": 9, "2b": 13, "3ab": 19, "3ah": 12, "3bh": 21,
    "4_21": 23, "4_12": 27, "4_gen": 31, "5b": 31, "5a": 33, "5c": 36,
    "6a": 35, "6c": 39, "7": 43, "8": 47,
}


def mat_to_sparse(M):
    return {j * 3 + p: v for (j, p), v in M.items() if v != 0}


def is_subset_17(a, b):
    if a == b:
        return True
    if a == "4_gen":
        return b in {"5b", "5a", "5c", "6a", "6c", "7", "8"}
    if b == "4_gen":
        return a in {"0", "1", "2a", "2b", "3ab"}
    v1 = [mat_to_sparse(M) for M in SUBS_DISCRETE[a]]
    v2 = [mat_to_sparse(M) for M in SUBS_DISCRETE[b]]
    if len(v1) > len(v2):
        return False
    return rank_Z_exact(v2 + v1) == rank_Z_exact(v2)


# =============================================================================
# SUITE 1: EXACT Q SUBMODULE INVARIANTS & UNIVERSAL INEQUALITIES
# =============================================================================

def suite_1_invariants():
    D201 = {n: compute_D201(F_INT[n]) for n in DISCRETE_NAMES}
    D102 = {n: compute_D201(F_INT_T[n]) for n in DISCRETE_NAMES}
    K201 = {(a, b): compute_K201(F_INT[a], F_INT[b]) for a in DISCRETE_NAMES for b in DISCRETE_NAMES}
    K102 = {(a, b): compute_K201(F_INT_T[a], F_INT_T[b]) for a in DISCRETE_NAMES for b in DISCRETE_NAMES}
    c1 = {n: K201[(n, "0")] for n in DISCRETE_NAMES}
    d1 = {n: K102[(n, "0")] for n in DISCRETE_NAMES}
    c1["4_gen"] = 0
    d1["4_gen"] = 0

    K11 = {n: compute_K11(F_INT[n]) for n in DISCRETE_NAMES}
    K12 = {(a, b): compute_K12(F_INT[a], F_INT[b]) for a in DISCRETE_NAMES for b in DISCRETE_NAMES}
    K21 = {(a, b): compute_K12(F_INT_T[a], F_INT_T[b]) for a in DISCRETE_NAMES for b in DISCRETE_NAMES}

    ROWS_D = {pos: {n: cell_rows_int(F_INT[n], pos) for n in DISCRETE_NAMES} for pos in range(4)}

    def K22_d(a, b, c, d):
        rows = ROWS_D[0][a] + ROWS_D[1][b] + ROWS_D[2][c] + ROWS_D[3][d]
        return len(rows) - rank_Z_exact(rows)

    assert K22_d("0", "0", "0", "0") == 2
    assert K11["0"] == 0 and K12[("0", "0")] == 1 and K21[("0", "0")] == 1

    L = {n: K22_d(n, "0", "0", "0") - 2 for n in DISCRETE_NAMES}
    L["4_gen"] = 5  # verified over Z[t] in Suite 3
    Q_row = {(a, b): K22_d(a, b, "0", "0") - 2 - L[a] - L[b] for a in DISCRETE_NAMES for b in DISCRETE_NAMES}
    Q_col = {(a, b): K22_d(a, "0", b, "0") - 2 - L[a] - L[b] for a in DISCRETE_NAMES for b in DISCRETE_NAMES}
    Q_dia = {(a, b): K22_d(a, "0", "0", b) - 2 - L[a] - L[b] for a in DISCRETE_NAMES for b in DISCRETE_NAMES}

    # Verify monotonicity of hr^2 and hc^2 on all 17x17 inclusion pairs
    mono_edges = 0
    for a in ALL17_NAMES:
        for b in ALL17_NAMES:
            if is_subset_17(a, b):
                mono_edges += 1
                assert HR2[a] <= HR2[b], f"HR2 monotonicity failed: {a} <= {b}"
                assert HC2[a] <= HC2[b], f"HC2 monotonicity failed: {a} <= {b}"

    # Verify exact pairwise inequalities on all 16x16 = 256 discrete pairs
    for a in DISCRETE_NAMES:
        for b in DISCRETE_NAMES:
            qr = Q_row[(a, b)]
            qc = Q_col[(a, b)]
            qd = Q_dia[(a, b)]
            assert qr >= 0 and qc >= 0 and qd >= 0
            assert qr * qr <= HR2[a] * HR2[b], f"Q_row bound failed on ({a},{b})"
            assert qc * qc <= HC2[a] * HC2[b], f"Q_col bound failed on ({a},{b})"
            assert qd <= 3 * SUB_DIM[a] * SUB_DIM[b], f"Q_dia bound failed on ({a},{b})"

            kr = K201[(a, b)] - c1[a] - c1[b]
            kc = K102[(a, b)] - d1[a] - d1[b]
            if kr > 0:
                assert 47 * 47 * kr * kr <= 21 * 21 * HR2[a] * HR2[b], f"K201 bound failed on ({a},{b})"
            if kc > 0:
                assert 47 * 47 * kc * kc <= 21 * 21 * HC2[a] * HC2[b], f"K102 bound failed on ({a},{b})"

            p12 = K12[(a, b)] - K12[(a, "0")] - K12[("0", b)] + 1
            p21 = K21[(a, b)] - K21[(a, "0")] - K21[("0", b)] + 1
            if p12 > 0:
                assert 16 * p12 * p12 <= 25 * HR2[a] * HR2[b], f"P12 bound failed on ({a},{b})"
            if p21 > 0:
                assert 16 * p21 * p21 <= 25 * HC2[a] * HC2[b], f"P21 bound failed on ({a},{b})"

    # Verify exact diagonal D cancellation and linear O(v), O(w), O(1) terms
    for n in DISCRETE_NAMES:
        m = SUB_DIM[n]
        assert Fraction(D201[n]) - Fraction(21 * HR2[n], 94) <= m
        assert Fraction(D102[n]) - Fraction(21 * HC2[n], 94) <= m
        e12 = K12[(n, "0")] - 1
        e21 = K21[(n, "0")] - 1
        assert Fraction(e12 - L[n]) - Fraction(HC2[n], 2) - 3 * m <= -Fraction(3 * m, 4)
        assert Fraction(e21 - L[n]) - Fraction(HR2[n], 2) - 3 * m <= -Fraction(3 * m, 4)
        assert Fraction(K11[n] - L[n]) - Fraction(9 * m, 2) <= Fraction(7 * m, 2)

    return {
        "D201": D201, "D102": D102, "K201": K201, "K102": K102, "c1": c1, "d1": d1,
        "K11": K11, "K12": K12, "K21": K21, "L": L, "Q_row": Q_row, "Q_col": Q_col,
        "Q_dia": Q_dia, "ROWS_D": ROWS_D, "K22_d": K22_d,
        "summary": {
            "discrete_pairs": 256,
            "poset_edges": mono_edges,
            "all_passed": True,
        },
    }


# =============================================================================
# SUITE 2: EXACT Q CHECK OF ALL 4,542 DECREASING 2x2 GRIDS (6-PAIR BOUND)
# =============================================================================

def suite_2_all_2x2_grids(inv):
    L = inv["L"]
    Qr = inv["Q_row"]
    Qc = inv["Q_col"]
    Qd = inv["Q_dia"]
    K22_d = inv["K22_d"]

    # Enumerate all decreasing 2x2 discrete grids (a >= b, a >= c, b >= d, c >= d)
    le_d = {x: {y for y in DISCRETE_NAMES if is_subset_17(x, y)} for x in DISCRETE_NAMES}
    count_discrete = 0
    max_diff = -10**9
    for a in DISCRETE_NAMES:
        for b in DISCRETE_NAMES:
            if a not in le_d[b]:
                continue
            for c in DISCRETE_NAMES:
                if a not in le_d[c]:
                    continue
                for d in DISCRETE_NAMES:
                    if b not in le_d[d] or c not in le_d[d]:
                        continue
                    count_discrete += 1
                    # 0, 1, or 2 nonzero cells are exact by definition of L and Q; check 3 & 4 cells explicitly!
                    if d == "0" and (b == "0" or c == "0"):
                        continue
                    val = K22_d(a, b, c, d) - 2
                    ub6 = (L[a] + L[b] + L[c] + L[d]
                           + Qr[(a, b)] + Qr[(c, d)]
                           + Qc[(a, c)] + Qc[(b, d)]
                           + Qd[(a, d)] + Qd[(b, c)])
                    assert val <= ub6, f"6-pair UB violated on {(a, b, c, d)}: {val} > {ub6}"
                    if val - ub6 > max_diff:
                        max_diff = val - ub6

    # Also check ALL 3-cell and 4-cell decreasing 2x2 grids containing >=1 "4_gen"
    # under PURE INCLUSION replacement 4_gen -> 5b!
    def hat(x):
        return "5b" if x == "4_gen" else x

    le_17 = {x: {y for y in ALL17_NAMES if is_subset_17(x, y)} for x in ALL17_NAMES}
    # Precompute exact rational lower bounds for sqrt(HR2[x]*HR2[y]) and sqrt(HC2[x]*HC2[y])
    sr_lo = {(x, y): sqrt_bounds(HR2[x] * HR2[y], 10**6)[0] for x in ALL17_NAMES for y in ALL17_NAMES}
    sc_lo = {(x, y): sqrt_bounds(HC2[x] * HC2[y], 10**6)[0] for x in ALL17_NAMES for y in ALL17_NAMES}

    count_4g_34 = 0
    for a in ALL17_NAMES:
        for b in ALL17_NAMES:
            if a not in le_17[b]:
                continue
            for c in ALL17_NAMES:
                if a not in le_17[c]:
                    continue
                for d in ALL17_NAMES:
                    if b not in le_17[d] or c not in le_17[d]:
                        continue
                    if "4_gen" not in (a, b, c, d):
                        continue
                    nz = sum(1 for x in (a, b, c, d) if x != "0")
                    if nz <= 2:
                        # Diagonal 2-cell (b=4_gen, c=4_gen) impossible since a >= b,c => a != 0 => nz >= 3!
                        # Diagonal 2-cell (a=4_gen, d=4_gen) impossible since b,c >= d => nz == 4!
                        continue
                    count_4g_34 += 1
                    val_hat = K22_d(hat(a), hat(b), hat(c), hat(d)) - 2
                    rhs_lo = (Fraction(L[a] + L[b] + L[c] + L[d])
                              + sr_lo[(a, b)] + sr_lo[(c, d)]
                              + sc_lo[(a, c)] + sc_lo[(b, d)]
                              + 3 * SUB_DIM[a] * SUB_DIM[d] + 3 * SUB_DIM[b] * SUB_DIM[c])
                    assert val_hat <= rhs_lo, f"4_gen pure-inclusion UB failed on {(a,b,c,d)}: {val_hat} > {rhs_lo}"

    return {
        "discrete_2x2_grids": count_discrete,
        "max_excess": max_diff,
        "four_gen_3_4_cell_grids": count_4g_34,
        "all_passed": True,
    }


# =============================================================================
# SUITE 3: EXACT Z[t] VERIFICATION OF THE CONTINUOUS P^1-FAMILY 4_gen
# =============================================================================

def suite_3_continuous_4gen(inv):
    ONE = (1,)
    TP = (0, 1)
    M1MT = (-1, -1)
    F_Mt = [
        {(0, 0): ONE, (1, 1): ONE, (2, 2): ONE},
        {(0, 2): ONE}, {(0, 1): ONE}, {(1, 2): ONE},
        {(0, 0): ONE, (1, 1): TP, (2, 2): M1MT},
    ]

    def F_c_poly(name):
        res = [{(0, 0): ONE, (1, 1): ONE, (2, 2): ONE}]
        for M in SUBS_DISCRETE[name]:
            res.append({(i, l): (v,) for (l, i), v in M.items() if v != 0})
        return res

    def tr_poly(F):
        return [{(l, i): v for (i, l), v in vec.items()} for vec in F]

    F_Mt_T = tr_poly(F_Mt)
    F0_p = F_c_poly("0")

    def only_allowed_factors(bad_set):
        """Assert every polynomial in bad_set splits completely into powers of (t - 1) and (2t + 1)."""
        for p in bad_set:
            q = pz_prim(p)
            for fac in ((-1, 1), (1, 2)):
                while len(q) >= 2 and not pz_prem(q, fac):
                    q = pz_prim(pz_divexact(q, fac))
            if len(q) != 1:
                return False
        return True

    def rows_D201_p(F):
        rows = []
        for i1 in range(3):
            for vec in F:
                row = {}
                for (i2, l), val in vec.items():
                    if i1 == i2:
                        continue
                    ia, s = (PAIR3[(i1, i2)], 1) if i1 < i2 else (PAIR3[(i2, i1)], -1)
                    col = ia * 3 + l
                    v = val if s == 1 else tuple(-x for x in val)
                    row[col] = pz_add(row.get(col, ()), v)
                rows.append(row)
        return rows

    def rows_K201_p(F1, F2):
        rows = [{(i1 * 3 + i2) * 3 + l: val for (i2, l), val in vec.items()} for i1 in range(3) for vec in F2]
        rows += [{(i1 * 3 + i2) * 3 + l: val for (i1, l), val in vec.items()} for i2 in range(3) for vec in F1]
        return rows

    def rows_K11_p(F):
        rows = []
        for vec in F:
            for i2 in range(3):
                for l2 in range(3):
                    row = {}
                    for (i1, l1), val in vec.items():
                        if i1 == i2 or l1 == l2:
                            continue
                        ia, sa = (PAIR3[(i1, i2)], 1) if i1 < i2 else (PAIR3[(i2, i1)], -1)
                        ic, sc = (PAIR3[(l1, l2)], 1) if l1 < l2 else (PAIR3[(l2, l1)], -1)
                        col = ia * 3 + ic
                        v = val if sa * sc == 1 else tuple(-x for x in val)
                        row[col] = pz_add(row.get(col, ()), v)
                    rows.append(row)
        return rows

    def rows_K12_p(F0, F1):
        rows = []
        for sign, F, swap in [(1, F0, False), (-1, F1, True)]:
            for vec in F:
                for i2 in range(3):
                    for l2 in range(3):
                        row = {}
                        for (i1, l1), val in vec.items():
                            if l1 == l2:
                                continue
                            ic, sc = (PAIR3[(l1, l2)], 1) if l1 < l2 else (PAIR3[(l2, l1)], -1)
                            col = ((i2 * 3 + i1) if swap else (i1 * 3 + i2)) * 3 + ic
                            v = val if sign * sc == 1 else tuple(-x for x in val)
                            row[col] = pz_add(row.get(col, ()), v)
                        rows.append(row)
        return rows

    def cell_rows_p(F, pos):
        rows = []
        for vec in F:
            for i2 in range(3):
                for l2 in range(3):
                    row = {}
                    for (i1, l1), val in vec.items():
                        if pos == 0:
                            col, s = ((i1 * 3 + i2) * 3 + l1) * 3 + l2, 1
                        elif pos == 1:
                            col, s = ((i2 * 3 + i1) * 3 + l1) * 3 + l2, -1
                        elif pos == 2:
                            col, s = ((i1 * 3 + i2) * 3 + l2) * 3 + l1, -1
                        else:
                            col, s = ((i2 * 3 + i1) * 3 + l2) * 3 + l1, 1
                        v = val if s == 1 else tuple(-x for x in val)
                        row[col] = pz_add(row.get(col, ()), v)
                    rows.append(row)
        return rows

    # 3a. Single-cell invariants D201, D102, K11, L over Z[t] AND at t = infinity!
    rk, bad = rank_Zt_exact(rows_D201_p(F_Mt))
    assert 15 - rk == 7 and only_allowed_factors(bad), f"D201(M_t): {15-rk}, bad={bad}"
    assert compute_D201(F_4GEN_INF) == 7

    rk, bad = rank_Zt_exact(rows_D201_p(F_Mt_T))
    assert 15 - rk == 7 and only_allowed_factors(bad), f"D102(M_t): {15-rk}, bad={bad}"
    assert compute_D201(tr_F_int(F_4GEN_INF)) == 7

    rk, bad = rank_Zt_exact(rows_K11_p(F_Mt))
    assert 45 - rk == 36 and only_allowed_factors(bad), f"K11(M_t): {45-rk}, bad={bad}"
    assert compute_K11(F_4GEN_INF) == 36

    rows_L = cell_rows_p(F_Mt, 0) + cell_rows_p(F0_p, 1) + cell_rows_p(F0_p, 2) + cell_rows_p(F0_p, 3)
    rk, bad = rank_Zt_exact(rows_L)
    assert len(rows_L) - rk - 2 == 5 and only_allowed_factors(bad), f"L(M_t): {len(rows_L)-rk-2}, bad={bad}"
    rows_L_inf = (cell_rows_int(F_4GEN_INF, 0) + cell_rows_int(F_INT["0"], 1)
                  + cell_rows_int(F_INT["0"], 2) + cell_rows_int(F_INT["0"], 3))
    assert len(rows_L_inf) - rank_Z_exact(rows_L_inf) - 2 == 5

    # Verify diagonal D and linear net inequalities for 4_gen
    assert Fraction(7) - Fraction(21 * HR2["4_gen"], 94) <= 4
    assert Fraction(7) - Fraction(21 * HC2["4_gen"], 94) <= 4

    # 3b. All 13 comparable row pairs and 13 comparable column pairs for K201/K102, K12/K21, K22!
    comp_pairs = [
        ("4_gen", "0"), ("4_gen", "1"), ("4_gen", "2a"), ("4_gen", "2b"), ("4_gen", "3ab"),
        ("4_gen", "4_gen"),
        ("5b", "4_gen"), ("5a", "4_gen"), ("5c", "4_gen"), ("6a", "4_gen"),
        ("6c", "4_gen"), ("7", "4_gen"), ("8", "4_gen"),
    ]
    L = inv["L"]
    c1 = inv["c1"]
    d1 = inv["d1"]
    K12 = inv["K12"]
    K21 = inv["K21"]

    for a, b in comp_pairs:
        Fa_p = F_Mt if a == "4_gen" else F_c_poly(a)
        Fb_p = F_Mt if b == "4_gen" else F_c_poly(b)
        Fa_inf = F_4GEN_INF if a == "4_gen" else F_INT[a]
        Fb_inf = F_4GEN_INF if b == "4_gen" else F_INT[b]

        # Row K201
        r_k = rows_K201_p(Fa_p, Fb_p)
        rk, bad = rank_Zt_exact(r_k)
        k_val = len(r_k) - rk
        assert only_allowed_factors(bad), f"K201({a},{b}) unexpected bad={bad}"
        assert compute_K201(Fa_inf, Fb_inf) == k_val
        kr = k_val - c1[a] - c1[b]
        if kr > 0:
            assert 47 * 47 * kr * kr <= 21 * 21 * HR2[a] * HR2[b]
        if (a, b) == ("4_gen", "0"):
            assert k_val == 0

        # Col K102
        r_kp = rows_K201_p(tr_poly(Fa_p), tr_poly(Fb_p))
        rk, bad = rank_Zt_exact(r_kp)
        kp_val = len(r_kp) - rk
        assert only_allowed_factors(bad), f"K102({a},{b}) unexpected bad={bad}"
        assert compute_K201(tr_F_int(Fa_inf), tr_F_int(Fb_inf)) == kp_val
        kc = kp_val - d1[a] - d1[b]
        if kc > 0:
            assert 47 * 47 * kc * kc <= 21 * 21 * HC2[a] * HC2[b]
        if (a, b) == ("4_gen", "0"):
            assert kp_val == 0

        # Row K12
        r_12 = rows_K12_p(Fa_p, Fb_p)
        rk, bad = rank_Zt_exact(r_12)
        k12_val = len(r_12) - rk
        assert only_allowed_factors(bad), f"K12({a},{b}) unexpected bad={bad}"
        assert compute_K12(Fa_inf, Fb_inf) == k12_val
        if (a, b) == ("4_gen", "0"):
            assert k12_val == 28
            assert Fraction(27 - 5) - Fraction(HC2["4_gen"], 2) - 12 <= -3
            assert Fraction(36 - 5) - Fraction(9 * 4, 2) <= Fraction(7 * 4, 2)
        else:
            ea = 27 if a == "4_gen" else K12[(a, "0")] - 1
            eb = 27 if b == "4_gen" else K12[("0", b)] - 1
            p12 = k12_val - 1 - ea - eb
            if p12 > 0:
                assert 16 * p12 * p12 <= 25 * HR2[a] * HR2[b]

        # Col K21
        r_21 = rows_K12_p(tr_poly(Fa_p), tr_poly(Fb_p))
        rk, bad = rank_Zt_exact(r_21)
        k21_val = len(r_21) - rk
        assert only_allowed_factors(bad), f"K21({a},{b}) unexpected bad={bad}"
        assert compute_K12(tr_F_int(Fa_inf), tr_F_int(Fb_inf)) == k21_val
        if (a, b) == ("4_gen", "0"):
            assert k21_val == 28
            assert Fraction(27 - 5) - Fraction(HR2["4_gen"], 2) - 12 <= -3
        else:
            ea = 27 if a == "4_gen" else K21[(a, "0")] - 1
            eb = 27 if b == "4_gen" else K21[("0", b)] - 1
            p21 = k21_val - 1 - ea - eb
            if p21 > 0:
                assert 16 * p21 * p21 <= 25 * HC2[a] * HC2[b]

        # Row K22(a, b, 0, 0) and Col K22(a, 0, b, 0)
        if b != "0":
            r_22r = cell_rows_p(Fa_p, 0) + cell_rows_p(Fb_p, 1) + cell_rows_p(F0_p, 2) + cell_rows_p(F0_p, 3)
            rk, bad = rank_Zt_exact(r_22r)
            qr = (len(r_22r) - rk - 2) - L[a] - L[b]
            assert only_allowed_factors(bad), f"K22_row({a},{b}) unexpected bad={bad}"
            r_22r_inf = (cell_rows_int(Fa_inf, 0) + cell_rows_int(Fb_inf, 1)
                         + cell_rows_int(F_INT["0"], 2) + cell_rows_int(F_INT["0"], 3))
            assert (len(r_22r_inf) - rank_Z_exact(r_22r_inf) - 2) - L[a] - L[b] == qr
            assert qr * qr <= HR2[a] * HR2[b]

            r_22c = cell_rows_p(Fa_p, 0) + cell_rows_p(F0_p, 1) + cell_rows_p(Fb_p, 2) + cell_rows_p(F0_p, 3)
            rk, bad = rank_Zt_exact(r_22c)
            qc = (len(r_22c) - rk - 2) - L[a] - L[b]
            assert only_allowed_factors(bad), f"K22_col({a},{b}) unexpected bad={bad}"
            r_22c_inf = (cell_rows_int(Fa_inf, 0) + cell_rows_int(F_INT["0"], 1)
                         + cell_rows_int(Fb_inf, 2) + cell_rows_int(F_INT["0"], 3))
            assert (len(r_22c_inf) - rank_Z_exact(r_22c_inf) - 2) - L[a] - L[b] == qc
            assert qc * qc <= HC2[a] * HC2[b]

    return {
        "single_cell_matrices": ["D201", "D102", "K11", "L"],
        "pair_k201_k102": 26,
        "pair_k12_k21": 26,
        "pair_k22": 24,
        "allowed_bad_factors": ["t - 1", "2t + 1"],
        "matches_t_infinity": True,
        "all_passed": True,
    }


# =============================================================================
# SUITE 4: EXACT RATIONAL 2D BERNSTEIN CERTIFICATE FOR THEOREM 1 + SHARPNESS
# =============================================================================

def suite_4_theorem1_bernstein(inv):
    # 4a. Exact quartic for c* = 2.327649895377...
    def P_quartic(c):
        return 974169 * c**4 + 11275488 * c**3 - 30396672 * c**2 - 9830400 * c + 16777216

    c_lo = Fraction(2327649895, 10**9)
    c_hi = Fraction(2327649896, 10**9)
    assert P_quartic(c_lo) < 0 < P_quartic(c_hi)

    # Verify monotonicity of P_quartic on [2, 3] (P'(c) > 0 on [2, 3])
    # P'(c) = 3896676 c^3 + 33826464 c^2 - 60793344 c - 9830400
    # For c >= 2: 3896676*8 + 33826464*4 - 60793344*2 - 9830400 > 0, and P''(c) > 0 on c >= 2!
    assert 3896676 * 8 + 33826464 * 4 - 60793344 * 2 - 9830400 > 0
    assert 3 * 3896676 * 4 + 2 * 33826464 * 2 - 60793344 > 0

    # Verify exact algebraic identity at c*:
    #   Phi_8(c*) = (17/8) c* + (94/21)(1 - 3c*/8) + (47/128)(c*)^2 - (sqrt(47)/8) c* sqrt((94/21)(1 - 3c*/8)) = 6
    # Checked by squaring (987 s^2 + 150 s - 64)^2 - 371112 s^2 (1 - 3 s) = P_quartic(8s) / 4096:
    for s_test in [Fraction(0), Fraction(1), Fraction(2), Fraction(3), Fraction(4)]:
        lhs_sq = (987 * s_test**2 + 150 * s_test - 64)**2 - 371112 * s_test**2 * (1 - 3 * s_test)
        assert lhs_sq * 4096 == P_quartic(8 * s_test)
    # Also verify positive branch 987 (c/8)^2 + 150 (c/8) - 64 > 0 at c_lo:
    assert 987 * (c_lo / 8)**2 + 150 * (c_lo / 8) - 64 > 0

    # 4b. Verify Landsberg-Ottaviani (vw + 2w) covers ALL 2 <= v <= 58 and ALL w >= v!
    # Need (c* - 3/4) v + (3/4) w - (5/2) sqrt(v) <= 2 w  <=>  (c* - 3/4 - 5/4 alpha) v <= (5/2) sqrt(v)
    # Worst case alpha = 1: (c* - 2)^2 * v <= 25/4. Check at v = 58 with c_hi!
    assert (c_hi - 2) ** 2 * 58 < Fraction(25, 4)

    # 4c. Exact rational interval arithmetic (Ival = (lo, hi) of Fractions) for 2D Bernstein proof!
    # Domain: alpha in [1, 63/50], t = 1/sqrt(v) in [0, 2/15] (covers ALL v >= 57, overlapping LO v <= 58!)
    # Parameters: K = 5/2, slope = 3/4, tau = 5/4, s_cut = 7/10, kappa_I = 11/20, kappa_II = 7/10
    def iv_add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def iv_sub(a, b):
        return (a[0] - b[1], a[1] - b[0])

    def iv_mul(a, b):
        ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
        return (min(ps), max(ps))

    def iv_scale(a, k):
        return (a[0] * k, a[1] * k) if k >= 0 else (a[1] * k, a[0] * k)

    def p2_iv_add(A, B, scale=Fraction(1)):
        R = dict(A)
        for k, v in B.items():
            vs = iv_scale(v, scale)
            R[k] = iv_add(R[k], vs) if k in R else vs
        return R

    def p2_iv_mul(A, B):
        R = {}
        for (i1, j1), v1 in A.items():
            for (i2, j2), v2 in B.items():
                k = (i1 + i2, j1 + j2)
                prod = iv_mul(v1, v2)
                R[k] = iv_add(R[k], prod) if k in R else prod
        return R

    def to_bern2_iv(P):
        ds = max((i for i, j in P), default=0)
        du = max((j for i, j in P), default=0)
        B = {}
        for p in range(ds + 1):
            for q in range(du + 1):
                acc = (Fraction(0), Fraction(0))
                for i in range(p + 1):
                    ci = Fraction(math.comb(p, i), math.comb(ds, i))
                    for j in range(q + 1):
                        if (i, j) in P:
                            w = ci * Fraction(math.comb(q, j), math.comb(du, j))
                            acc = iv_add(acc, iv_scale(P[(i, j)], w))
                B[(p, q)] = acc
        return B

    K_val = Fraction(5, 2)
    slope = Fraction(3, 4)
    alpha1 = Fraction(63, 50)
    da = alpha1 - 1
    t0 = Fraction(2, 15)  # 1/t0^2 = 56.25 < 57
    tau = Fraction(5, 4)
    s_cut = Fraction(7, 10)
    kappa_I = Fraction(11, 20)
    kappa_II = Fraction(7, 10)
    rho2 = Fraction(94, 21)

    c_iv = (c_lo, c_hi)
    s47_iv = sqrt_bounds(Fraction(47), 10**9)
    sa1_iv = sqrt_bounds(alpha1, 10**9)
    s21_iv = sqrt_bounds(Fraction(21), 10**9)
    s12_iv = sqrt_bounds(Fraction(12), 10**9)
    ZERO_IV = (Fraction(0), Fraction(0))
    ONE_IV = (Fraction(1), Fraction(1))

    P_al = {(0, 0): ONE_IV, (1, 0): (da, da)}
    P_t2 = {(0, 2): (t0 * t0, t0 * t0)}
    P_c0 = {(0, 0): c_iv, (1, 0): (slope * da, slope * da), (0, 1): (-K_val * t0, -K_val * t0)}
    P_c_lo = p2_iv_add(P_c0, P_t2, Fraction(-1))
    assert c_lo - K_val * t0 - t0 * t0 > 0  # ensures c_lo_min > 0 everywhere on [0,1]^2
    P_qx = p2_iv_add({(0, 0): (Fraction(1, 2), Fraction(1, 2)), (1, 0): (da / 2, da / 2)}, P_t2, Fraction(1, 8))
    P_qy = {(0, 0): (Fraction(1, 2), Fraction(1, 2)), (0, 2): (t0 * t0 / 8, t0 * t0 / 8)}
    P_extra = p2_iv_mul(p2_iv_add(p2_iv_mul(P_c0, P_c0), P_al), P_t2)
    P_tgt = p2_iv_mul({(0, 0): (Fraction(6), Fraction(6)), (1, 0): (3 * da, 3 * da)}, P_al)

    # Build exact interval vertex table for all 16 nonzero submodules
    L_map = inv["L"]
    c1_map = inv["c1"]
    d1_map = inv["d1"]
    NONZERO = [n for n in ALL17_NAMES if n != "0"]

    def check_case(br, cname, ct, lm, h_iv, tv, kv, shift_mult=None):
        # He_hi, He_lo (shift_mult = tau for H_inv/H_tau, 1 for H_1 and H_inv/tau, H_tau/tau)
        sm = tv if shift_mult is None else shift_mult
        fac_iv = {(0, 0): h_iv, (0, 1): iv_scale(h_iv, t0 / (2 * kv))}
        shift_iv = {
            (0, 1): iv_scale(s47_iv, kv * sm * t0 / 2),
            (0, 2): iv_scale(s47_iv, sm * t0 * t0 / 2),
        }
        P_He_hi = p2_iv_add(p2_iv_mul(fac_iv, P_c0), shift_iv)
        P_He_lo = p2_iv_add(p2_iv_mul(fac_iv, P_c_lo), shift_iv)

        if br == 1:
            P_xm2_hi = {k: iv_scale(v, rho2) for k, v in p2_iv_add(P_al, P_c_lo, -ct).items()}
            # 4 corners of sqrt(rho2 * (alpha - ct * c0))
            corners = {}
            for si in (0, 1):
                for ui in (0, 1):
                    al_v = 1 + da * si
                    # lower bound on radicand uses c_hi when ct >= 0
                    rad_lo = rho2 * (al_v - ct * (c_hi + slope * da * si - K_val * t0 * ui))
                    rad_hi = rho2 * (al_v - ct * (c_lo + slope * da * si - K_val * t0 * ui))
                    assert rad_lo > 0
                    corners[(si, ui)] = (sqrt_bounds(rad_lo, 10**9)[0], sqrt_bounds(rad_hi, 10**9)[1])
            f00, f10, f01, f11 = corners[(0, 0)], corners[(1, 0)], corners[(0, 1)], corners[(1, 1)]
            P_xlo = {
                (0, 0): f00,
                (1, 0): iv_sub(f10, f00),
                (0, 1): iv_sub(f01, f00),
                (1, 1): iv_add(iv_sub(iv_sub(f11, f10), f01), f00),
            }
            P_quad = p2_iv_add(
                p2_iv_mul(p2_iv_add(P_qx, P_qy, tv * tv), P_xm2_hi),
                p2_iv_mul(P_qy, p2_iv_add(p2_iv_mul(P_He_hi, P_He_hi), p2_iv_mul(P_He_lo, P_xlo), -2 * tv)),
            )
            # Convexity domain check: He_lo > 0 and He_lo^2 - tv^2 * xm2_hi > 0 everywhere on [0,1]^2!
            B_he_lo = to_bern2_iv(P_He_lo)
            assert all(v[0] > 0 for v in B_he_lo.values()), f"He_lo <= 0 at {cname}"
            B_dom = to_bern2_iv(p2_iv_add(p2_iv_mul(P_He_lo, P_He_lo), P_xm2_hi, -tv * tv))
            assert all(v[0] > 0 for v in B_dom.values()), f"Domain check failed at {cname}"
        else:
            P_L_hi = p2_iv_add({(0, 0): ONE_IV}, P_c_lo, -ct)
            P_ym2_hi = {k: iv_scale(v, rho2) for k, v in p2_iv_mul(P_al, P_L_hi).items()}
            P_sa = {(0, 0): ONE_IV, (1, 0): (sa1_iv[0] - 1, sa1_iv[1] - 1)}
            corners = {}
            for si in (0, 1):
                for ui in (0, 1):
                    rad_lo = rho2 * (1 - ct * (c_hi + slope * da * si - K_val * t0 * ui))
                    rad_hi = rho2 * (1 - ct * (c_lo + slope * da * si - K_val * t0 * ui))
                    assert rad_lo > 0
                    corners[(si, ui)] = (sqrt_bounds(rad_lo, 10**9)[0], sqrt_bounds(rad_hi, 10**9)[1])
            f00, f10, f01, f11 = corners[(0, 0)], corners[(1, 0)], corners[(0, 1)], corners[(1, 1)]
            P_sL = {
                (0, 0): f00,
                (1, 0): iv_sub(f10, f00),
                (0, 1): iv_sub(f01, f00),
                (1, 1): iv_add(iv_sub(iv_sub(f11, f10), f01), f00),
            }
            P_ylo = p2_iv_mul(P_sa, P_sL)
            P_quad = p2_iv_add(
                p2_iv_mul(p2_iv_add(P_qy, P_qx, tv * tv), P_ym2_hi),
                p2_iv_mul(P_qx, p2_iv_add(p2_iv_mul(P_He_hi, P_He_hi), p2_iv_mul(P_He_lo, P_ylo), -2 * tv)),
            )
            B_he_lo = to_bern2_iv(P_He_lo)
            assert all(v[0] > 0 for v in B_he_lo.values()), f"He_lo <= 0 at {cname}"
            B_dom = to_bern2_iv(p2_iv_add(p2_iv_mul(P_He_lo, P_He_lo), P_ym2_hi, -tv * tv))
            assert all(v[0] > 0 for v in B_dom.values()), f"Domain check failed at {cname}"

        P_lin = p2_iv_mul(P_al, {k: iv_scale(v, lm) for k, v in P_c0.items()})
        P_tot = p2_iv_add(p2_iv_add(P_lin, P_quad), p2_iv_add(P_extra, P_tgt, Fraction(-1)))

        # Exact symbolic cancellation at (0, 0) for B1-I:8 and B2-I:8 (where P_tot(0, 0) == 0 by definition of c*!)
        if cname in ("B1-I:8", "B2-I:8"):
            assert P_tot[(0, 0)][0] < 0 < P_tot[(0, 0)][1]
            P_tot[(0, 0)] = ZERO_IV

        B = to_bern2_iv(P_tot)
        for key, (blo, bhi) in B.items():
            if cname in ("B1-I:8", "B2-I:8") and key == (0, 0):
                assert blo == 0 and bhi == 0
            else:
                assert bhi < 0, f"Bernstein coeff >= 0 at {cname} {key}: {bhi}"

    h_3bh_1 = iv_scale(s21_iv, Fraction(1, 3))
    h_3bh_inv = iv_scale(s21_iv, Fraction(1, 3))  # max(5/4 * sqrt(12), sqrt(21)) = sqrt(21) since 25/16*12 = 18.75 < 21!
    assert 25 * 12 < 16 * 21

    checked_vertices = 0
    for name in NONZERO:
        m = SUB_DIM[name]
        ct = Fraction(c1_map[name], m)
        dt = Fraction(d1_map[name], m)
        lm = Fraction(L_map[name] - m, m)
        hr_iv = sqrt_bounds(Fraction(HR2[name]), 10**9)
        hc_iv = sqrt_bounds(Fraction(HC2[name]), 10**9)
        h1_iv = iv_scale(sqrt_bounds(Fraction(max(HR2[name], HC2[name])), 10**9), Fraction(1, m))
        # max(tau^2 * hr2, hc2)
        hinv_sq = max(tau * tau * HR2[name], Fraction(HC2[name]))
        htau_sq = max(Fraction(HR2[name]), tau * tau * HC2[name])
        hinv_iv = iv_scale(sqrt_bounds(hinv_sq, 10**9), Fraction(1, m))
        htau_iv = iv_scale(sqrt_bounds(htau_sq, 10**9), Fraction(1, m))

        if name != "3bh":
            check_case(1, "B1-I:" + name, ct, lm, h1_iv, Fraction(1), kappa_I)
            ct2 = (1 - s_cut) * ct + s_cut * Fraction(1, 3)
            dt2_b = (1 - s_cut) * dt  # d1(3bh) = 0
            lm2 = (1 - s_cut) * lm + s_cut * Fraction(1)
            h12 = iv_add(iv_scale(h1_iv, 1 - s_cut), iv_scale(h_3bh_1, s_cut))
            hinv2 = iv_add(iv_scale(hinv_iv, 1 - s_cut), iv_scale(h_3bh_inv, s_cut))
            check_case(1, "B1-Ic:" + name, ct2, lm2, h12, Fraction(1), kappa_I)
            check_case(1, "B1-IIc:" + name, ct2, lm2, hinv2, tau, kappa_II)
            # Second vertex of triangle P_inv on Region B (p_3bh >= s_cut): y = y_m, x = (h_inv_eff - y_m)/tau
            check_case(2, "B2-IIinv_c:" + name, dt2_b, lm2, iv_scale(hinv2, 1 / tau), 1 / tau, kappa_II, shift_mult=Fraction(1))
            checked_vertices += 4
        else:
            check_case(1, "B1-II:" + name, ct, lm, hinv_iv, tau, kappa_II)
            check_case(2, "B2-IIinv:" + name, dt, lm, iv_scale(hinv_iv, 1 / tau), 1 / tau, kappa_II, shift_mult=Fraction(1))
            checked_vertices += 2

        if name != "3ah":
            check_case(2, "B2-I:" + name, dt, lm, h1_iv, Fraction(1), kappa_I)
            dt2 = (1 - s_cut) * dt + s_cut * Fraction(1, 3)
            ct2_c = (1 - s_cut) * ct  # c1(3ah) = 0
            lm2 = (1 - s_cut) * lm + s_cut * Fraction(1)
            h12 = iv_add(iv_scale(h1_iv, 1 - s_cut), iv_scale(h_3bh_1, s_cut))
            htau2 = iv_add(iv_scale(htau_iv, 1 - s_cut), iv_scale(h_3bh_inv, s_cut))
            check_case(2, "B2-Ic:" + name, dt2, lm2, h12, Fraction(1), kappa_I)
            check_case(2, "B2-IIc:" + name, dt2, lm2, htau2, tau, kappa_II)
            # Second vertex of triangle P_tau on Region C (p_3ah >= s_cut): x = x_m, y = (h_tau_eff - x_m)/tau
            check_case(1, "B1-IItau_c:" + name, ct2_c, lm2, iv_scale(htau2, 1 / tau), 1 / tau, kappa_II, shift_mult=Fraction(1))
            checked_vertices += 4
        else:
            check_case(2, "B2-II:" + name, dt, lm, htau_iv, tau, kappa_II)
            check_case(1, "B1-IItau:" + name, ct, lm, iv_scale(htau_iv, 1 / tau), 1 / tau, kappa_II, shift_mult=Fraction(1))
            checked_vertices += 2

    # 4d. Closed-form threshold n >= 65 strictly beating n^2 + 2n + 1:
    # Need c_lo * n - (5/2) sqrt(n) > 2n + 1 <=> (c_lo - 2) n - 1 > (5/2) sqrt(n)
    # Check at n = 65 (and derivative of LHS - RHS is > 0 for all n >= 65!)
    assert ((c_lo - 2) * 65 - 1) ** 2 > Fraction(25, 4) * 65
    # And check direct finite-n refutation of r = 59^2 + 2*59 + 1 = 3600 (d = 119) at n = 59!
    n59 = 59
    d59 = 119
    c59 = Fraction(d59, n59)
    lam1 = Fraction(422, 100)  # ~ 0.55 * sqrt(59)
    lam2 = Fraction(538, 100)  # ~ 0.70 * sqrt(59)
    mu1 = 1 + Fraction(1, 2 * lam1)
    eta1_hi = (lam1 + 1) / 2 * s47_iv[1] / n59
    mu2 = 1 + Fraction(1, 2 * lam2)
    eta2_hi = (lam2 + 1) / 2 * tau * s47_iv[1] / n59
    qf59 = Fraction(1, 2) * (1 + Fraction(1, 4 * n59))
    rhs59 = Fraction(6) - (c59 * c59 + 1) / n59
    sc59 = Fraction(3, 4)

    def eval_direct_59(ct, lm, H_hi, H_lo, mu, eta_hi, tv):
        He_hi = mu * H_hi + eta_hi
        He_lo = mu * H_lo + eta_hi
        xm2 = rho2 * (1 - ct * c59)
        xm_lo, xm_hi = sqrt_bounds(xm2, 10**9)
        assert He_lo > tv * xm_hi
        return lm * c59 + qf59 * ((1 + tv * tv) * xm2 - 2 * tv * He_lo * xm_lo + He_hi * He_hi)

    for name in NONZERO:
        m = SUB_DIM[name]
        ct = Fraction(c1_map[name], m)
        dt = Fraction(d1_map[name], m)
        lm = Fraction(L_map[name] - m, m)
        h1_lo, h1_hi = iv_scale(sqrt_bounds(Fraction(max(HR2[name], HC2[name])), 10**9), c59 / m)
        hinv_sq = max(tau * tau * HR2[name], Fraction(HC2[name]))
        hi_lo, hi_hi = iv_scale(sqrt_bounds(hinv_sq, 10**9), c59 / m)
        h3_lo, h3_hi = iv_scale(s21_iv, c59 / 3)
        if name != "3bh":
            assert eval_direct_59(ct, lm, h1_hi, h1_lo, mu1, eta1_hi, Fraction(1)) < rhs59
            ct2 = (1 - sc59) * ct + sc59 * Fraction(1, 3)
            dt2 = (1 - sc59) * dt
            lm2 = (1 - sc59) * lm + sc59 * Fraction(1)
            assert eval_direct_59(ct2, lm2, (1 - sc59) * h1_hi + sc59 * h3_hi,
                                  (1 - sc59) * h1_lo + sc59 * h3_lo, mu1, eta1_hi, Fraction(1)) < rhs59
            assert eval_direct_59(ct2, lm2, (1 - sc59) * hi_hi + sc59 * h3_hi,
                                  (1 - sc59) * hi_lo + sc59 * h3_lo, mu2, eta2_hi, tau) < rhs59
            # Second vertex of triangle P_inv on Region B (by square symmetry covers Region C too!)
            assert eval_direct_59(dt2, lm2, ((1 - sc59) * hi_hi + sc59 * h3_hi) / tau,
                                  ((1 - sc59) * hi_lo + sc59 * h3_lo) / tau, mu2, eta2_hi / tau, 1 / tau) < rhs59
        else:
            assert eval_direct_59(ct, lm, hi_hi, hi_lo, mu2, eta2_hi, tau) < rhs59
            assert eval_direct_59(dt, lm, hi_hi / tau, hi_lo / tau, mu2, eta2_hi / tau, 1 / tau) < rhs59

    # 4e. Exact integer asymmetric full-sl_3 hook witness at n = 1000 matching c*!
    # Hook of arm a (row 0, cols 0..a-1) and leg b (col 0, rows 0..b-1) carrying full sl_3 (m=8):
    # Exact counts:
    #   d = 8 * (a + b - 1), r = n^2 + d
    #   p201 = 18*(a+b-1) + 27*C(a,2) + 3*a*(n-a) + (b-1)*3*(n-1)
    #   p102 = 18*(a+b-1) + 27*C(b,2) + 3*b*(n-b) + (a-1)*3*(n-1)
    n_w, a_w, b_w = 1000, 181, 111
    d_w = 8 * (a_w + b_w - 1)
    r_w = n_w * n_w + d_w
    p201_w = 18 * (a_w + b_w - 1) + 27 * (a_w * (a_w - 1) // 2) + 3 * a_w * (n_w - a_w) + (b_w - 1) * 3 * (n_w - 1)
    p102_w = 18 * (a_w + b_w - 1) + 27 * (b_w * (b_w - 1) // 2) + 3 * b_w * (n_w - b_w) + (a_w - 1) * 3 * (n_w - 1)
    assert p201_w >= r_w and p102_w >= r_w
    # Exact 202 codim on asymmetric full-sl_3 hook (a, b):
    # k11: 0->0, 1->72; k12: (0,0)->1, (1,0)->63, (1,1)->135
    # k22: 0000->2, 1000->27, 1100->99, 1010->99, 1110->171
    c1_h = a_w + b_w - 1
    tot_h = c1_h * 72
    n12_11 = a_w * (a_w - 1) // 2
    n12_10 = a_w * (n_w - a_w) + (b_w - 1) * (n_w - 1)
    n12_00 = (n_w - a_w) * (n_w - a_w - 1) // 2 + (b_w - 1) * (n_w - 1) * (n_w - 2) // 2 + (n_w - b_w) * n_w * (n_w - 1) // 2
    n21_11 = b_w * (b_w - 1) // 2
    n21_10 = b_w * (n_w - b_w) + (a_w - 1) * (n_w - 1)
    n21_00 = (n_w - b_w) * (n_w - b_w - 1) // 2 + (a_w - 1) * (n_w - 1) * (n_w - 2) // 2 + (n_w - a_w) * n_w * (n_w - 1) // 2
    tot_h += n12_11 * 135 + n12_10 * 63 + n12_00 * 1
    tot_h += n21_11 * 135 + n21_10 * 63 + n21_00 * 1
    n22_1110 = (b_w - 1) * (a_w - 1)
    n22_1010 = (b_w - 1) * (n_w - a_w) + (b_w - 1) * (b_w - 2) // 2 * (n_w - 1)
    n22_1100 = (b_w - 1) * (a_w - 1) * (a_w - 2) // 2 + (n_w - b_w) * a_w * (a_w - 1) // 2
    n22_1000 = ((b_w - 1) * (a_w - 1) * (n_w - a_w) + (n_w - b_w) * a_w * (n_w - a_w)
                + (b_w - 1) * (n_w - b_w) * (n_w - 1))
    n22_0000 = (n_w * (n_w - 1) // 2) ** 2 - (n22_1110 + n22_1010 + n22_1100 + n22_1000)
    tot_h += n22_1110 * 171 + (n22_1010 + n22_1100) * 99 + n22_1000 * 27 + n22_0000 * 2
    cod_h = tot_h - r_w * (r_w - 1) // 2
    assert cod_h >= r_w * (6 * n_w - 1)
    assert Fraction(d_w, n_w) == Fraction(2328, 1000)

    # 4f. Verify LMR (2022, Theorem 1.1) non-secant-defectivity margin for ALL (v, w) in Theorem 1 & 2!
    # For Y = P^{3v-1} x P^{3w-1} (2 <= v <= w <= 63/50 v), O(2, 2) is not-r-secant defective for
    #   r <= 9 v w (3v + 1) / (2 (3v + 3w - 1)).
    # For v >= 4 and w <= 1.26 v, r <= vw + 2.6 v < 1.65 vw, while LMR bound > 9 vw (3v) / (2 * 6.78 v) > 1.99 vw!
    assert Fraction(27, 2) / (3 + 3 * alpha1) > Fraction(199, 100)
    for (v, w, r_val) in [(3,3,16),(4,4,25),(4,5,30),(5,5,36),(5,6,42),(6,6,49),(6,7,56),(7,7,64),(8,8,82)]:
        assert 2 * r_val * (3 * v + 3 * w - 1) <= 9 * v * w * (3 * v + 1)

    return {
        "bernstein_2d_certificates": checked_vertices,
        "domain_v_min": 57,
        "lo_overlap_v_max": 58,
        "alpha_max": "63/50",
        "c_star_bracket": [str(c_lo), str(c_hi)],
        "closed_form_crossover_n": 65,
        "direct_crossover_n": 59,
        "direct_n59_bound": 3601,
        "hook_witness": {"n": n_w, "a": a_w, "b": b_w, "d": d_w, "codim_202": cod_h},
        "all_passed": True,
    }


# =============================================================================
# SUITE 5: EXACT SMALL-FORMAT WORLD RECORDS (THEOREM 2)
# =============================================================================

def suite_5_small_formats(inv):
    N17 = len(ALL17_NAMES)
    IDX = {n: i for i, n in enumerate(ALL17_NAMES)}
    DIMS = [SUB_DIM[n] for n in ALL17_NAMES]
    I4G = IDX["4_gen"]
    I5B = IDX["5b"]

    GEQ = [[j for j in range(N17) if is_subset_17(ALL17_NAMES[j], ALL17_NAMES[i])] for i in range(N17)]
    GEQ_SET = [set(x) for x in GEQ]

    # Exact lookup tables (with 4_gen exact Q/Z[t] values from Suite 3 for 1-cell & comparable 2-cell blocks!)
    F_ALL = [F_4GEN_REP if n == "4_gen" else F_INT[n] for n in ALL17_NAMES]
    F_ALL_T = [tr_F_int(F) for F in F_ALL]
    ROWS_ALL = [[cell_rows_int(F_ALL[i], pos) for i in range(N17)] for pos in range(4)]

    D201_T = [7 if n == "4_gen" else inv["D201"][n] for n in ALL17_NAMES]
    D102_T = [7 if n == "4_gen" else inv["D102"][n] for n in ALL17_NAMES]
    K11_T = [36 if n == "4_gen" else inv["K11"][n] for n in ALL17_NAMES]

    K201_T = [[compute_K201(F_ALL[i], F_ALL[j]) if (i == I4G or j == I4G) else inv["K201"][(ALL17_NAMES[i], ALL17_NAMES[j])]
               for j in range(N17)] for i in range(N17)]
    K102_T = [[compute_K201(F_ALL_T[i], F_ALL_T[j]) if (i == I4G or j == I4G) else inv["K102"][(ALL17_NAMES[i], ALL17_NAMES[j])]
               for j in range(N17)] for i in range(N17)]
    K12_T = [[compute_K12(F_ALL[i], F_ALL[j]) if (i == I4G or j == I4G) else inv["K12"][(ALL17_NAMES[i], ALL17_NAMES[j])]
              for j in range(N17)] for i in range(N17)]
    K21_T = [[compute_K12(F_ALL_T[i], F_ALL_T[j]) if (i == I4G or j == I4G) else inv["K21"][(ALL17_NAMES[i], ALL17_NAMES[j])]
              for j in range(N17)] for i in range(N17)]

    K22_CACHE = {}

    def get_K22_rigorous(a, b, c, d):
        # For any 3/4-cell block containing 4_gen (or diagonal pair of 4_gen), replace 4_gen -> 5b (100% monotone UB,
        # covering even distinct parameters t != s!). For 1-cell and row/col 2-cell blocks, Suite 3 proved the exact
        # Z[t] value is constant for ALL t in P^1 \ {1, -1/2} and equals F_4GEN_REP!
        nz = (a != 0) + (b != 0) + (c != 0) + (d != 0)
        assert not (nz == 2 and (a == 0 or d != 0))  # decreasing 2x2 with nz=2 is always row/col pair!
        if nz >= 3 and (a == I4G or b == I4G or c == I4G or d == I4G):
            a = I5B if a == I4G else a
            b = I5B if b == I4G else b
            c = I5B if c == I4G else c
            d = I5B if d == I4G else d
        key = (a, b, c, d)
        val = K22_CACHE.get(key)
        if val is None:
            rows = ROWS_ALL[0][a] + ROWS_ALL[1][b] + ROWS_ALL[2][c] + ROWS_ALL[3][d]
            val = len(rows) - rank_Z_exact(rows)
            K22_CACHE[key] = val
        return val

    def check_format(v, w, r_val):
        D = r_val - v * w
        target = r_val * (3 * v + 3 * w - 1)
        grid = [[0] * v for _ in range(w)]
        total = 0
        prol = 0
        surv = 0
        max_cod = -1

        def bt(pos, rem):
            nonlocal total, prol, surv, max_cod
            if rem == 0:
                total += 1
                p201 = 0
                for i in range(w):
                    row = grid[i]
                    for j in range(v):
                        p201 += D201_T[row[j]]
                        for k in range(j + 1, v):
                            p201 += K201_T[row[j]][row[k]]
                if p201 < r_val:
                    return
                p102 = 0
                for j in range(v):
                    for i in range(w):
                        p102 += D102_T[grid[i][j]]
                        for l in range(i + 1, w):
                            p102 += K102_T[grid[i][j]][grid[l][j]]
                if p102 < r_val:
                    return
                prol += 1
                tot = 0
                for i in range(w):
                    for j in range(v):
                        tot += K11_T[grid[i][j]]
                for i in range(w):
                    for j1 in range(v):
                        for j2 in range(j1 + 1, v):
                            tot += K12_T[grid[i][j1]][grid[i][j2]]
                for j in range(v):
                    for i1 in range(w):
                        for i2 in range(i1 + 1, w):
                            tot += K21_T[grid[i1][j]][grid[i2][j]]
                for i1 in range(w):
                    for i2 in range(i1 + 1, w):
                        for j1 in range(v):
                            for j2 in range(j1 + 1, v):
                                tot += get_K22_rigorous(grid[i1][j1], grid[i1][j2], grid[i2][j1], grid[i2][j2])
                cod = tot - r_val * (r_val - 1) // 2
                if cod > max_cod:
                    max_cod = cod
                if cod >= target:
                    surv += 1
                return
            if pos == w * v:
                return
            r, c = divmod(pos, v)
            if r == 0 and c == 0:
                allowed = range(N17)
            elif r == 0:
                allowed = GEQ[grid[0][c - 1]]
            elif c == 0:
                allowed = GEQ[grid[r - 1][0]]
            else:
                allowed = GEQ_SET[grid[r - 1][c]] & GEQ_SET[grid[r][c - 1]]
            for idx in allowed:
                dm = DIMS[idx]
                if dm <= rem:
                    grid[r][c] = idx
                    bt(pos + 1, rem - dm)
            grid[r][c] = 0

        bt(0, D)
        assert surv == 0, f"M_<3,{v},{w}> r={r_val} had {surv} survivors!"
        return {
            "format": [3, v, w],
            "tested_r": r_val,
            "proved_lower_bound": r_val + 1,
            "grids": total,
            "pass_201_102": prol,
            "pass_202": surv,
            "max_codim_202": max_cod,
            "target_202": target,
        }

    records = [
        check_format(v, w, r_val)
        for (v, w, r_val) in [
            (3, 3, 16),
            (4, 4, 25),
            (4, 5, 30),
            (5, 5, 36),
            (5, 6, 42),
            (6, 6, 49),
            (6, 7, 56),
            (7, 7, 64),
            (8, 8, 82),
        ]
    ]
    return {"small_formats": records, "all_passed": True}


# =============================================================================
# SUITE 6: EXACT Q VERIFICATION OF SECTION 4 BARRIER DIAGNOSTICS
# =============================================================================

def suite_6_barriers(inv):
    # 6a. Dolezalek-Michalek higher tangency flattenings Phi_{T,p}^A on M_<2,2,2> and M_<3,3,3>
    def tangency_psi_rank(n, p):
        N = n * n
        dom_S = list(itertools.combinations(range(N), p + 2))
        cod_S = list(itertools.combinations(range(N), p))
        cod_idx = {s: idx for idx, s in enumerate(cod_S)}
        rows_by_w = defaultdict(list)
        for S in dom_S:
            u_cnt = [0] * n
            v_cnt = [0] * n
            for x in S:
                u_cnt[x // n] += 1
                v_cnt[x % n] += 1
            for j_b in range(n):
                for i_c in range(n):
                    row = {}
                    for pos_u, u in enumerate(S):
                        if u // n != i_c:
                            continue
                        j_u = u % n
                        for pos_v, v in enumerate(S):
                            if pos_v == pos_u or v % n != j_b:
                                continue
                            i_v = v // n
                            sgn = -1 if ((pos_u + pos_v - (1 if pos_v > pos_u else 0)) % 2) else 1
                            rem = tuple(x for idx, x in enumerate(S) if idx != pos_u and idx != pos_v)
                            col = (cod_idx[rem] * n + j_u) * n + i_v
                            nv = row.get(col, 0) + sgn
                            if nv == 0:
                                row.pop(col, None)
                            else:
                                row[col] = nv
                    if row:
                        wu = tuple(u_cnt[i] - (1 if i == i_c else 0) for i in range(n))
                        wv = tuple(v_cnt[j] - (1 if j == j_b else 0) for j in range(n))
                        rows_by_w[(wu, wv)].append(row)
        return sum(rank_Z_exact(rows) for rows in rows_by_w.values())

    assert 4 * tangency_psi_rank(2, 1) == 64
    expected_m3 = {1: 729, 2: 2916, 3: 5994, 4: 5994}
    for p, exp_rk in expected_m3.items():
        full_rk = 9 * tangency_psi_rank(3, p)
        assert full_rk == exp_rk, f"Tangency p={p}: got {full_rk}, expected {exp_rk}"
        # Check BR lower bound q*(q-1)*C(7, p) >= full_rk gives at most 14:
        assert 14 * 13 * math.comb(7, p) >= full_rk

    # 6b. Full-sl_4 hook barrier under partial (202): exact Q block kernels for m = 4
    def full_m4_k22(a00, a01, a10, a11):
        m = 4
        F0 = [{(i, i): 1 for i in range(m)}]
        F1 = [{(i, l): 1} for i in range(m) for l in range(m)]
        Fs = [F0, F1]
        rows = []
        for pos, flag in enumerate((a00, a01, a10, a11)):
            for vec in Fs[flag]:
                for i2 in range(m):
                    for l2 in range(m):
                        if pos == 0:
                            rows.append({((i1 * m + i2) * m + l1) * m + l2: val for (i1, l1), val in vec.items()})
                        elif pos == 1:
                            rows.append({((i2 * m + i1) * m + l1) * m + l2: -val for (i1, l1), val in vec.items()})
                        elif pos == 2:
                            rows.append({((i1 * m + i2) * m + l2) * m + l1: -val for (i1, l1), val in vec.items()})
                        else:
                            rows.append({((i2 * m + i1) * m + l2) * m + l1: val for (i1, l1), val in vec.items()})
        return len(rows) - rank_Z_exact(rows)

    assert full_m4_k22(0, 0, 0, 0) == 2
    assert full_m4_k22(1, 0, 0, 0) == 48
    assert full_m4_k22(1, 1, 0, 0) == 288
    assert full_m4_k22(1, 0, 1, 0) == 288
    assert full_m4_k22(1, 1, 1, 0) == 528
    assert full_m4_k22(1, 1, 1, 1) == 768
    # Asymptotic symmetric hook for m=4: L-m = 46-15 = 31, Qr=Qc = 288-2-92 = 194!
    # Condition 2*31*alpha + 194*alpha^2 >= 8 => alpha >= (sqrt(2513) - 31)/194 = 0.098607...,
    # so d/n = 30*alpha = 15*(sqrt(2513) - 31)/97 = 2.95822... < 3 = LO!
    al_test = Fraction(987, 10000)  # d/n = 30*al_test = 2.961 < 3
    assert 194 * al_test**2 + 62 * al_test > 8  # proves symmetric sl_4 hook passes at d/n = 2.961 < 3 = LO!
    al_lo = Fraction(986, 10000)    # d/n = 2.958
    assert 194 * al_lo**2 + 62 * al_lo < 8      # brackets exact asymptotic limit in (2.958, 2.961)

    # 6c. M_<3,3,3> at r = 17 surviving witness: F110=[2a,2a,0|2a,2a,0|0,0,0], F011=[2b,2b,0|2b,2b,0|0,0,0], F101=[5b,3ab,0|0,0,0|0,0,0]
    K11 = inv["K11"]
    K12 = inv["K12"]
    K21 = inv["K21"]
    K22_d = inv["K22_d"]

    def cod202_3x3(grid):
        tot = sum(K11[grid[i][j]] for i in range(3) for j in range(3))
        tot += sum(K12[(grid[i][j1], grid[i][j2])] for i in range(3) for j1 in range(3) for j2 in range(j1 + 1, 3))
        tot += sum(K21[(grid[i1][j], grid[i2][j])] for j in range(3) for i1 in range(3) for i2 in range(i1 + 1, 3))
        tot += sum(K22_d(grid[i1][j1], grid[i1][j2], grid[i2][j1], grid[i2][j2])
                   for i1 in range(3) for i2 in range(i1 + 1, 3) for j1 in range(3) for j2 in range(j1 + 1, 3))
        return tot - 17 * 16 // 2

    assert cod202_3x3([["2a", "2a", "0"], ["2a", "2a", "0"], ["0", "0", "0"]]) == 296 >= 289
    assert cod202_3x3([["2b", "2b", "0"], ["2b", "2b", "0"], ["0", "0", "0"]]) == 296 >= 289
    assert cod202_3x3([["5b", "3bh", "0"], ["0", "0", "0"], ["0", "0", "0"]]) == 304 >= 289
    assert cod202_3x3([["8", "0", "0"], ["0", "0", "0"], ["0", "0", "0"]]) == 320 >= 289

    return {
        "tangency_m2_p1_rank": 64,
        "tangency_m3_ranks": {"1": 729, "2": 2916, "3": 5994, "4": 5994},
        "m4_hook_k22": {"0000": 2, "1000": 48, "1100": 288, "1110": 528, "1111": 768},
        "m3_r17_witness_codim_202": [296, 296, 304, 320],
        "all_passed": True,
    }


def main():
    inv = suite_1_invariants()
    receipt = {
        "arithmetic_policy": "exact_Q_and_Zt_zero_floats",
        "suite_1_invariants": inv["summary"],
        "suite_2_2x2_grids": suite_2_all_2x2_grids(inv),
        "suite_3_continuous_4gen": suite_3_continuous_4gen(inv),
        "suite_4_theorem1_bernstein": suite_4_theorem1_bernstein(inv),
        "suite_5_small_formats": suite_5_small_formats(inv),
        "suite_6_barriers": suite_6_barriers(inv),
    }
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
