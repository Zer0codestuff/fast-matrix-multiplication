#!/usr/bin/env python3
"""Exact integer and rational certificate checker for SP-07 tightened bounds and barriers.

Uses only the Python standard library (integers and exact Fractions).
Refuses to run under -O or -OO so all assert checks remain active.
"""

from __future__ import annotations

import math
from fractions import Fraction

if not __debug__:
    raise SystemExit("Refusing to run with optimizations (-O/-OO) enabled.")

Q = 1 << 60
Q_ROT = 1 << 100


def isqrt_ceil(num: int, den: int) -> int:
    """Return smallest integer m >= 0 with m^2 >= num / den (num >= 0, den > 0)."""
    assert num >= 0 and den > 0
    if num == 0:
        return 0
    q = (num + den - 1) // den
    r = math.isqrt(q)
    if r * r * den < num:
        r += 1
    assert r * r * den >= num
    assert r == 0 or (r - 1) * (r - 1) * den < num
    return r


def frac_floor_scale(x: Fraction, scale: int) -> int:
    """Return floor(x * scale) as an exact integer."""
    return (x.numerator * scale) // x.denominator


def frac_ceil_scale(x: Fraction, scale: int) -> int:
    """Return ceil(x * scale) as an exact integer."""
    num = x.numerator * scale
    den = x.denominator
    return -((-num) // den)


def pi_bounds() -> tuple[Fraction, Fraction]:
    """Exact rational enclosure [pi_lo, pi_hi] via Machin's formula with 80 alternating terms."""
    def atan_bounds(inv_q: int, n_terms: int) -> tuple[Fraction, Fraction]:
        q2 = inv_q * inv_q
        assert n_terms % 2 == 0
        s = Fraction(0)
        p = inv_q
        for k in range(n_terms):
            term = Fraction(1, (2 * k + 1) * p)
            if k % 2 == 0:
                s += term
            else:
                s -= term
            p *= q2
        next_term = Fraction(1, (2 * n_terms + 1) * p)
        return s, s + next_term

    a5_lo, a5_hi = atan_bounds(5, 80)
    a239_lo, a239_hi = atan_bounds(239, 80)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    assert Fraction(3141592653589793238, 10**18) < pi_lo < pi_hi < Fraction(3141592653589793239, 10**18)
    return pi_lo, pi_hi


def cos_sin_exact_bounds(x: Fraction, n_pairs: int = 30) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Return (cos_lo, cos_hi, sin_lo, sin_hi) for exact rational x >= 0 via alternating Taylor series."""
    assert x >= 0
    x2 = x * x
    assert x2 < (2 * n_pairs + 1) * (2 * n_pairs + 2)
    c_sum = Fraction(0)
    term = Fraction(1)
    for k in range(2 * n_pairs):
        c_sum += term if (k % 2 == 0) else -term
        term = term * x2 / ((2 * k + 1) * (2 * k + 2))
    c_lo, c_hi = c_sum, c_sum + term
    s_sum = Fraction(0)
    term = x
    for k in range(2 * n_pairs):
        s_sum += term if (k % 2 == 0) else -term
        term = term * x2 / ((2 * k + 2) * (2 * k + 3))
    s_lo, s_hi = s_sum, s_sum + term
    assert c_lo <= c_hi and s_lo <= s_hi
    return c_lo, c_hi, s_lo, s_hi


def build_spherical_polys(k_max: int) -> tuple[list[list[int]], list[list[int]]]:
    """Build exact integer polynomials P_k(u), Q_k(u) with f_k(t) = P_k(1/t) sin(t) + Q_k(1/t) cos(t).

    Recurrence: f_0(t) = sin(t), f_1(t) = (1/t) sin(t) - cos(t),
    f_{k+1}(t) = ((2k+1)/t) f_k(t) - f_{k-1}(t).
    """
    P: list[list[int]] = [[1], [0, 1]]
    Q: list[list[int]] = [[0], [-1]]
    for k in range(1, k_max):
        deg = k + 1
        pk = [0] * (deg + 1)
        qk = [0] * (deg + 1)
        for r, v in enumerate(P[k]):
            pk[r + 1] += (2 * k + 1) * v
        for r, v in enumerate(P[k - 1]):
            pk[r] -= v
        for r, v in enumerate(Q[k]):
            qk[r + 1] += (2 * k + 1) * v
        for r, v in enumerate(Q[k - 1]):
            qk[r] -= v
        P.append(pk)
        Q.append(qk)
    return P, Q


def double_factorial(m: int) -> int:
    res = 1
    while m > 1:
        res *= m
        m -= 2
    return res


def eval_fk_series_bounds(k: int, t: Fraction, m_terms: int) -> tuple[Fraction, Fraction]:
    """Exact enclosure [lo, hi] of f_k(t) = sum_{m>=0} (-1)^m t^{2m+k+1} / (2^m m! (2m+2k+1)!!)."""
    assert t >= 0 and m_terms % 2 == 0
    t2 = t * t
    assert t2 < 2 * (m_terms + 1) * (2 * m_terms + 2 * k + 3)
    s = Fraction(0)
    num = t ** (k + 1)
    den = double_factorial(2 * k + 1)
    term = num / den
    for m in range(m_terms):
        s += term if (m % 2 == 0) else -term
        term = term * t2 / (2 * (m + 1) * (2 * m + 2 * k + 3))
    return s, s + term


def rot_mul_scale(c1: int, s1: int, c2: int, s2: int, scale: int) -> tuple[int, int]:
    """Multiply two rotations at integer scale (rounded to nearest via half-up)."""
    c = (c1 * c2 - s1 * s2 + scale // 2) // scale
    s = (s1 * c2 + c1 * s2 + scale // 2) // scale
    return c, s


def rot_pow_with_error(c: int, s: int, n: int, scale: int, err0: Fraction) -> tuple[int, int, Fraction]:
    """Binary exponentiation of rotation (c, s) with rigorous Euclidean error bound tracking.

    For unit complex numbers z1, z2 with approximations w1, w2 satisfying |w1 - z1| <= e1,
    |w2 - z2| <= e2, complex multiplication followed by half-up coordinate rounding satisfies:
        |round(w1 * w2) - z1 * z2| <= e1 + e2 + e1 * e2 + 2 / scale.
    """
    rc, rs = scale, 0
    bc, bs = c, s
    r_err = Fraction(0)
    b_err = err0
    round_u = Fraction(2, scale)
    k = n
    while k > 0:
        if k & 1:
            rc, rs = rot_mul_scale(rc, rs, bc, bs, scale)
            r_err = r_err + b_err + r_err * b_err + round_u
        bc, bs = rot_mul_scale(bc, bs, bc, bs, scale)
        b_err = 2 * b_err + b_err * b_err + round_u
        k >>= 1
    return rc, rs, r_err


def verify_upper_bound(pi_lo: Fraction, pi_hi: Fraction) -> dict[str, object]:
    """Certify Theorem 1: C_normal <= C_w <= 941/500 = 1.882 via 11-term elementary sin/cos kernel."""
    C = Fraction(941, 500)
    d = Fraction(500, 941)
    T = 512
    H = 120
    a_step = Fraction(1, H)
    t_split = 48
    M = T * H
    M_sp = t_split * H

    # 11-term kernel k(t) = 10^-4 * sum c_num * f_k(t) / t^p.
    # p=3 corresponds to m=5/2 Rodrigues polynomial, p=2 corresponds to m=3/2 Rodrigues polynomial.
    terms = [
        (3, 3, 23661),
        (7, 3, 10981),
        (15, 3, -69765),
        (19, 3, 67829),
        (21, 3, -48910),
        (2, 2, 46876),
        (8, 2, 1264),
        (10, 2, -2619),
        (12, 2, 2755),
        (16, 2, -118),
        (18, 2, 1926),
    ]
    scale_c = Fraction(1, 10000)

    # 1) Certify max |G_0(t)| < 1/4 where G_0(t) = sin(t) - (2/pi)*t on [0, pi/2].
    t0 = Fraction(22, 25)
    c0_lo, _, _, _ = cos_sin_exact_bounds(t0, 16)
    assert c0_lo > Fraction(2, 1) / pi_lo
    sin_ub = Fraction(78, 100)
    assert sin_ub * sin_ub + (Fraction(2, 1) / pi_hi) ** 2 > 1
    g0_ub = sin_ub - (Fraction(2, 1) / pi_hi) * t0
    assert g0_ub < Fraction(1, 4)

    # 2) Build exact integer sin/cos representation k(t) = sum_{r=2}^{Rmax} (p_r sin t + q_r cos t) / t^r.
    k_max = max(k for k, _, _ in terms)
    P_tab, Q_tab = build_spherical_polys(k_max)
    Rmax = max(k + p for k, p, _ in terms)
    pr = [Fraction(0)] * (Rmax + 1)
    qr = [Fraction(0)] * (Rmax + 1)
    for k, p, c_num in terms:
        c = c_num * scale_c
        for r, v in enumerate(P_tab[k]):
            pr[r + p] += c * v
        for r, v in enumerate(Q_tab[k]):
            qr[r + p] += c * v
    assert pr[0] == 0 and pr[1] == 0 and qr[0] == 0 and qr[1] == 0 and qr[2] == 0

    # Cross-check P_tab, Q_tab identity at t = 1 in exact rational arithmetic.
    c1_lo, c1_hi, s1_lo, s1_hi = cos_sin_exact_bounds(Fraction(1), 24)
    for k in (2, 3, 7, 15, 21):
        fk_lo, fk_hi = eval_fk_series_bounds(k, Fraction(1), 36)
        pk_val = sum(P_tab[k])
        qk_val = sum(Q_tab[k])
        poly_lo = (pk_val * s1_lo if pk_val >= 0 else pk_val * s1_hi) + (qk_val * c1_lo if qk_val >= 0 else qk_val * c1_hi)
        poly_hi = (pk_val * s1_hi if pk_val >= 0 else pk_val * s1_lo) + (qk_val * c1_hi if qk_val >= 0 else qk_val * c1_lo)
        assert poly_lo <= fk_hi and fk_lo <= poly_hi

    # 3) Exact spherical Sonin-Polya upper bound on int_0^infty |k'(t)| dt.
    sp_cache: dict[tuple[int, int], Fraction] = {}

    def fk_env_ub(q: int, a_int: int) -> Fraction:
        key = (q, a_int)
        if key in sp_cache:
            return sp_cache[key]
        assert a_int * a_int > q * (q + 1)
        a_f = Fraction(a_int)
        m_terms = max(40, 2 * a_int + 16)
        if m_terms % 2 == 1:
            m_terms += 1
        fq_lo, fq_hi = eval_fk_series_bounds(q, a_f, m_terms)
        fqm_lo, fqm_hi = eval_fk_series_bounds(q - 1, a_f, m_terms) if q >= 1 else (Fraction(0), Fraction(0))
        if q == 0:
            res = Fraction(1)
        else:
            fp_lo = fqm_lo - Fraction(q, a_int) * fq_hi
            fp_hi = fqm_hi - Fraction(q, a_int) * fq_lo
            fq_abs = max(abs(fq_lo), abs(fq_hi))
            fp_abs = max(abs(fp_lo), abs(fp_hi))
            den_q = Fraction(1) - Fraction(q * (q + 1), a_int * a_int)
            E_ub = fq_abs * fq_abs + (fp_abs * fp_abs) / den_q
            sc = 1 << 40
            rt_int = isqrt_ceil(E_ub.numerator * sc * sc, E_ub.denominator)
            res = Fraction(rt_int, sc)
            assert res * res >= E_ub
        sp_cache[key] = res
        return res

    def l1_fk_tp_ub(q: int, r: int) -> Fraction:
        df = double_factorial(2 * q + 1)
        best: Fraction | None = None
        for a_int in (q + 2, q + 4, q + 6, q + 8, q + 12, q + 18):
            if a_int * a_int <= q * (q + 1):
                continue
            head = Fraction(a_int ** (q + 2 - r), (q + 2 - r) * df)
            env = fk_env_ub(q, a_int)
            tail = env / Fraction((r - 1) * (a_int ** (r - 1)))
            val = head + tail
            if best is None or val < best:
                best = val
        assert best is not None
        return best

    kp_l1_ub = Fraction(0)
    for k, p, c_num in terms:
        c_abs = abs(c_num) * scale_c
        kp_l1_ub += c_abs * (l1_fk_tp_ub(k - 1, p) + (k + p) * l1_fk_tp_ub(k, p + 1))
    assert kp_l1_ub < Fraction(20)
    cell_err = kp_l1_ub * d / Fraction(8 * H * H)

    # 4) Exact midpoint quadrature debit on [t_split, T] = [48, 512].
    kpp_int_ub = Fraction(0)
    for r in range(2, Rmax + 1):
        coef_r = abs(pr[r]) + abs(qr[r])
        if coef_r == 0:
            continue
        kpp_int_ub += coef_r * (
            Fraction(1, (r - 1) * (t_split ** (r - 1)))
            + Fraction(2, t_split ** r)
            + Fraction(r, t_split ** (r + 1))
        )
    quad_err = kpp_int_ub / Fraction(8 * H * H)

    # 5) Exact collected tail debit on [T, infty) = [512, infty).
    tail_debit = Fraction(0)
    for r in range(2, Rmax + 1):
        coef_r = abs(pr[r]) + abs(qr[r])
        if coef_r == 0:
            continue
        dir_b = Fraction(2) / (pi_lo * (r - 1) * (T ** (r - 1))) + Fraction(1, 2 * (T ** r))
        ibp_b = (
            (Fraction(2) * d) / (pi_lo * (r - 1) * (T ** (r - 1)))
            + (Fraction(1) + d / 2 + Fraction(2) / pi_lo) / (T ** r)
            + Fraction(r, 2 * (T ** (r + 1)))
        )
        tail_debit += coef_r * min(dir_b, ibp_b)

    # 6) Exact integer cell weights w_i at scale Q = 2^60.
    #    Part A: [0, 48] via combined even power series of K(t) = int_0^t k(s) ds.
    M_ser = 100
    S_max = max(M_ser + (k + 2 - p) // 2 for k, p, _ in terms)
    alpha = [Fraction(0)] * (S_max + 1)
    omit_sum = Fraction(0)
    t_sp_f = Fraction(t_split)
    for k, p, c_num in terms:
        c = c_num * scale_c
        assert (k + 2 - p) % 2 == 0
        s0 = (k + 2 - p) // 2
        assert t_split * t_split < 2 * (M_ser + 1) * (2 * M_ser + 2 * k + 3)
        den_part = double_factorial(2 * k + 1)
        for m in range(M_ser):
            s_idx = s0 + m
            alpha[s_idx] += c * Fraction((-1) ** m, (2 * s_idx) * den_part)
            den_part *= 2 * (m + 1) * (2 * m + 2 * k + 3)
        s_om = s0 + M_ser
        omit_sum += abs(c) * (t_sp_f ** (2 * s_om)) / Fraction(2 * s_om * den_part)
    assert omit_sum < Fraction(1, Q)

    scaled_alpha = [alpha[s] / Fraction(H ** (2 * s)) for s in range(1, S_max + 1)]
    D_poly = 1
    for fr in scaled_alpha:
        D_poly = math.lcm(D_poly, fr.denominator)
    coeff_int = [(fr.numerator * (D_poly // fr.denominator)) * Q for fr in scaled_alpha]
    coeff_rev = list(reversed(coeff_int))
    K_floor = [0] * (M_sp + 1)
    for i in range(1, M_sp + 1):
        u = i * i
        acc = 0
        for ci in coeff_rev:
            acc = acc * u + ci
        K_floor[i] = (acc * u) // D_poly

    w_int = [0] * M
    for i in range(M_sp):
        w_int[i] = K_floor[i + 1] - K_floor[i]

    #    Part B: [48, 512] via midpoint rule with tracked rotation stepping at scale Q_ROT = 2^100.
    c_h_lo, c_h_hi, s_h_lo, s_h_hi = cos_sin_exact_bounds(Fraction(1, 2 * H), 16)
    assert c_h_hi - c_h_lo < Fraction(1, Q_ROT) and s_h_hi - s_h_lo < Fraction(1, Q_ROT)
    c_half = frac_floor_scale(c_h_lo, Q_ROT)
    s_half = frac_floor_scale(s_h_lo, Q_ROT)
    # Initial Euclidean error <= sqrt(2^2 + 2^2)/Q_ROT < 3/Q_ROT.
    err_half = Fraction(3, Q_ROT)
    c_step, s_step = rot_mul_scale(c_half, s_half, c_half, s_half, Q_ROT)
    err_step = 2 * err_half + err_half * err_half + Fraction(2, Q_ROT)
    c_cur, s_cur, err_start = rot_pow_with_error(c_half, s_half, 2 * M_sp + 1, Q_ROT, err_half)

    # Track worst-case Euclidean error across all N_steps = M - M_sp linear steps:
    # e_{k+1} <= (1 + err_step) * e_k + err_step + 2/Q_ROT.
    # For (1 + err_step)^N_steps <= 1 + 2 * N_steps * err_step (valid when N_steps * err_step < 1/4):
    N_steps = M - M_sp
    assert N_steps * err_step < Fraction(1, 4)
    err_rot_max = (1 + 2 * N_steps * err_step) * (err_start + N_steps * (err_step + Fraction(2, Q_ROT)))
    assert err_rot_max < Fraction(1, 1 << 75)

    D_pq = 1
    p_sc = [Fraction(0)] * (Rmax + 1)
    q_sc = [Fraction(0)] * (Rmax + 1)
    for r in range(2, Rmax + 1):
        p_sc[r] = pr[r] * Fraction((2 * H) ** r, H)
        q_sc[r] = qr[r] * Fraction((2 * H) ** r, H)
        D_pq = math.lcm(D_pq, p_sc[r].denominator)
        D_pq = math.lcm(D_pq, q_sc[r].denominator)
    P_int = [p_sc[r].numerator * (D_pq // p_sc[r].denominator) for r in range(Rmax + 1)]
    Q_int = [q_sc[r].numerator * (D_pq // q_sc[r].denominator) for r in range(Rmax + 1)]

    pq_amp_ub = sum((abs(pr[r]) + abs(qr[r])) / Fraction(H * (t_split ** r)) for r in range(2, Rmax + 1))
    assert pq_amp_ub * err_rot_max < Fraction(1, Q)

    Q_over_rot_den_shift = 40
    assert Q_ROT == (Q << Q_over_rot_den_shift)
    for i in range(M_sp, M):
        m_odd = 2 * i + 1
        ap = 0
        aq = 0
        for r in range(2, Rmax + 1):
            ap = ap * m_odd + P_int[r]
            aq = aq * m_odd + Q_int[r]
        num_i = ap * s_cur + aq * c_cur
        den_i = (D_pq * (m_odd ** Rmax)) << Q_over_rot_den_shift
        w_int[i] = num_i // den_i
        c_cur, s_cur = rot_mul_scale(c_cur, s_cur, c_step, s_step, Q_ROT)

    l1_w_int = sum(abs(x) for x in w_int)
    l1_w_ub = Fraction(l1_w_int + 4 * M, Q)

    # 7) Exact integer cosine table c_j at scale Q.
    eta = d * a_step
    Jmax = int(Fraction(4) / eta) + 2
    assert Jmax * eta < Fraction(5)
    cos_int = [0] * (Jmax + 1)
    for j in range(Jmax + 1):
        c_lo, c_hi, _, _ = cos_sin_exact_bounds(j * eta, 22)
        assert c_hi - c_lo < Fraction(1, Q)
        cos_int[j] = frac_floor_scale(c_lo, Q)

    # 8) Exact integer backward DP.
    INF = 1 << 200
    V = [0] * (Jmax + 1)
    for i in range(M - 1, -1, -1):
        wi = w_int[i]
        V_left = [INF] + V[:-1]
        V_right = V[1:] + [INF]
        V = [
            wi * cj + (a if a <= b and a <= c else (b if b <= c else c))
            for cj, a, b, c in zip(cos_int, V_left, V, V_right)
        ]

    dp_lb = Fraction(V[0] + min(V[0], V[1]), 2 * Q * Q)
    round_err = Fraction(4 * M, Q)
    cos_err = l1_w_ub * (eta * eta / 8 + Fraction(2, Q))
    surplus = dp_lb - cell_err - quad_err - round_err - cos_err - tail_debit
    assert surplus > Fraction(5, 10000)

    return {
        "C": C,
        "T": T,
        "H": H,
        "Jmax": Jmax,
        "kp_l1_ub": kp_l1_ub,
        "l1_w_ub": l1_w_ub,
        "dp_lb": dp_lb,
        "cell_err": cell_err,
        "quad_err": quad_err,
        "cos_err": cos_err,
        "tail_debit": tail_debit,
        "surplus": surplus,
        "err_rot_max": err_rot_max,
    }


def eval_j0_j1_bounds(x: Fraction, m_terms: int = 390) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Exact rational enclosure of (J_0(x), J_1(x)) for x >= 0 via alternating Maclaurin series."""
    assert x >= 0 and m_terms % 2 == 0
    xh = x / 2
    xh2 = xh * xh
    assert xh2 < (m_terms + 1) * (m_terms + 1)
    s0 = Fraction(0)
    t0 = Fraction(1)
    s1 = Fraction(0)
    t1 = xh
    for m in range(m_terms):
        if m % 2 == 0:
            s0 += t0
            s1 += t1
        else:
            s0 -= t0
            s1 -= t1
        t0 = t0 * xh2 / ((m + 1) * (m + 1))
        t1 = t1 * xh2 / ((m + 1) * (m + 2))
    return s0, s0 + t0, s1, s1 + t1


def verify_barrier(
    name: str,
    D: Fraction,
    pairs: list[tuple[Fraction, Fraction]],
    planar: bool,
    s0: Fraction,
) -> dict[str, object]:
    """Certify f(t)^2 + (f'(t)/D)^2 < 1 for all t > 0 via 4-tier Sonin-Polya exact arithmetic."""
    assert sum(a for _, a in pairs) == 1
    assert all(r >= 1 for r, _ in pairs)
    r_max = max(r for r, _ in pairs)
    assert r_max <= 15

    M = [sum(abs(a) * (r ** p) for r, a in pairs) for p in range(7)]
    c2 = sum(a * r * r for r, a in pairs) / 4
    c4 = -sum(a * (r ** 4) for r, a in pairs) / 64
    e6 = M[6] / 2304

    # Tier 0: (0, s0]
    assert (r_max * s0) ** 2 < 64
    if planar:
        assert c2 == 0
        assert c4 > e6 * s0 * s0
        assert (c4 + e6 * s0 * s0) * (s0 ** 4) < 1
        lhs0 = ((4 * c4 + 6 * e6 * s0 * s0) ** 2) * (s0 * s0) / (D * D)
        rhs0 = (c4 - e6 * s0 * s0) * (2 - (c4 + e6 * s0 * s0) * (s0 ** 4))
        assert lhs0 < rhs0
    else:
        assert 0 < 2 * c2 < D * D
        u_lo = c2 - abs(c4) * s0 * s0 - e6 * (s0 ** 4)
        u_hi = c2 + abs(c4) * s0 * s0 + e6 * (s0 ** 4)
        v_hi = 2 * c2 + 4 * abs(c4) * s0 * s0 + 6 * e6 * (s0 ** 4)
        assert u_lo > 0 and u_hi * s0 * s0 < 1
        assert (v_hi * v_hi) / (D * D) < u_lo * (2 - u_hi * s0 * s0)

    # Exact Sonin-Polya reference envelopes at x = 16 * r_j <= 240.
    C0_16: list[Fraction] = []
    C1_16: list[Fraction] = []
    sc_sp = 1 << 40
    for r, a in pairs:
        if a == 0:
            C0_16.append(Fraction(0))
            C1_16.append(Fraction(0))
            continue
        x = 16 * r
        assert 16 <= x <= 240
        j0_lo, j0_hi, j1_lo, j1_hi = eval_j0_j1_bounds(x, 390)
        assert j0_hi - j0_lo < Fraction(1, Q) and j1_hi - j1_lo < Fraction(1, Q)
        j0_sq_hi = max(j0_lo * j0_lo, j0_hi * j0_hi)
        j1_sq_hi = max(j1_lo * j1_lo, j1_hi * j1_hi)
        prod_lo = min(j0_lo * j1_lo, j0_lo * j1_hi, j0_hi * j1_lo, j0_hi * j1_hi)
        E0_hi = (x + Fraction(1, 2) / x) * j0_sq_hi - prod_lo + x * j1_sq_hi
        q1_x = 1 - Fraction(3, 4) / (x * x)
        E1_hi = x * j1_sq_hi + (x * j0_sq_hi - prod_lo + j1_sq_hi / (4 * x)) / q1_x
        c0_sq = E0_hi / r
        c1_sq = E1_hi / r
        c0_int = isqrt_ceil(c0_sq.numerator * sc_sp * sc_sp, c0_sq.denominator)
        c1_int = isqrt_ceil(c1_sq.numerator * sc_sp * sc_sp, c1_sq.denominator)
        c0_f = Fraction(c0_int, sc_sp)
        c1_f = Fraction(c1_int, sc_sp)
        assert c0_f * c0_f >= c0_sq and c1_f * c1_f >= c1_sq
        C0_16.append(c0_f)
        C1_16.append(c1_f)

    def check_grid_tier(
        subset: list[tuple[Fraction, Fraction]],
        t_start: Fraction,
        t_end: int,
        H_grid: int,
        m_ser: int,
        env0: Fraction,
        env1: Fraction,
    ) -> Fraction:
        r_sub_max = max(r for r, _ in subset)
        M0_sub = sum(abs(a) for _, a in subset)
        M1_sub = sum(abs(a) * r for r, a in subset)
        M2_sub = sum(abs(a) * r * r for r, a in subset)
        M3_sub = sum(abs(a) * (r ** 3) for r, a in subset)

        x_end = r_sub_max * t_end / 2
        assert x_end * x_end < (m_ser + 1) * (m_ser + 1)
        f_m = math.factorial(m_ser)
        f_mp1 = f_m * (m_ser + 1)
        err0 = M0_sub * (x_end ** (2 * (m_ser + 1))) / Fraction(f_mp1 * f_mp1)
        err1 = (M1_sub / D) * (x_end ** (2 * m_ser + 1)) / Fraction(f_m * f_mp1)

        Q_in = 1 << 90
        shift_out = 30
        assert Q_in == (Q << shift_out)
        # Combined truncation + Horner rounding error per coordinate is strictly below 2/Q.
        assert err0 + err1 + Fraction(2 * (2 * m_ser + 2), Q_in) < Fraction(2, Q)

        interp_err = (M2_sub + M3_sub / D) / Fraction(8 * H_grid * H_grid)
        poly_err = Fraction(4, Q)
        limit = 1 - interp_err - poly_err
        assert limit > 0
        limit_q = frac_floor_scale(limit, Q)
        limit_sq = limit_q * limit_q

        inv_D = Fraction(1) / D
        c0_fracs = [Fraction(0)] * (m_ser + 1)
        c1_fracs = [Fraction(0)] * m_ser
        r_pows = [Fraction(1) for _ in subset]
        r_sqs = [r * r for r, _ in subset]
        a_vals = [a for _, a in subset]
        denom_base = 1
        H2 = H_grid * H_grid
        for m in range(m_ser + 1):
            Sm = sum(av * rp for av, rp in zip(a_vals, r_pows))
            sgn = 1 if (m % 2 == 0) else -1
            c0_fracs[m] = Fraction(sgn) * Sm / denom_base
            if m >= 1:
                c1_fracs[m - 1] = Fraction(sgn * 2 * m) * inv_D * Sm / (denom_base // H_grid)
            for idx in range(len(subset)):
                r_pows[idx] *= r_sqs[idx]
            denom_base *= 4 * (m + 1) * (m + 1) * H2

        N_end = t_end * H_grid
        N_end2 = N_end * N_end
        C0_int = [frac_floor_scale(c0_fracs[m] * (N_end2 ** m), Q_in) for m in range(m_ser, -1, -1)]
        C1_int = [frac_floor_scale(c1_fracs[m] * N_end * (N_end2 ** m), Q_in) for m in range(m_ser - 1, -1, -1)]

        e0_q = frac_ceil_scale(env0, Q)
        e1_q = frac_ceil_scale(env1, Q)

        i_start = int(t_start * H_grid)
        assert Fraction(i_start, H_grid) == t_start
        max_sq = 0
        for i in range(i_start, N_end + 1):
            i2 = i * i
            acc0 = 0
            for c_val in C0_int:
                acc0 = c_val + (acc0 * i2) // N_end2
            acc1 = 0
            for c_val in C1_int:
                acc1 = c_val + (acc1 * i2) // N_end2
            acc1 = (acc1 * i) // N_end
            # Conservative outward rounding by +2 units of 1/Q per coordinate.
            v0 = abs(acc0 >> shift_out) + 2 + e0_q
            v1 = abs(acc1 >> shift_out) + 2 + e1_q
            sq = v0 * v0 + v1 * v1
            assert sq < limit_sq
            if sq > max_sq:
                max_sq = sq
        return Fraction(isqrt_ceil(max_sq, 1), Q) + interp_err + poly_err

    nz_all = [(r, a) for r, a in pairs if a != 0]
    t1_ub = check_grid_tier(nz_all, s0, 16, 512, 390, Fraction(0), Fraction(0))

    low_sub = [(r, a) for r, a in pairs if a != 0 and r <= Fraction(7, 2)]
    e2_0 = sum(abs(a) * C0_16[idx] / 4 for idx, (r, a) in enumerate(pairs) if a != 0 and r > Fraction(7, 2))
    e2_1 = sum(abs(a) * (r / D) * C1_16[idx] / 4 for idx, (r, a) in enumerate(pairs) if a != 0 and r > Fraction(7, 2))
    t2_ub = check_grid_tier(low_sub, Fraction(16), 64, 128, 370, e2_0, e2_1)

    vlow_sub = [(r, a) for r, a in pairs if a != 0 and r <= Fraction(3, 2)]
    e3_0 = sum(abs(a) * C0_16[idx] / 8 for idx, (r, a) in enumerate(pairs) if a != 0 and r > Fraction(3, 2))
    e3_1 = sum(abs(a) * (r / D) * C1_16[idx] / 8 for idx, (r, a) in enumerate(pairs) if a != 0 and r > Fraction(3, 2))
    t3_ub = check_grid_tier(vlow_sub, Fraction(64), 160, 32, 390, e3_0, e3_1)

    S0_all = sum(abs(a) * C0_16[idx] for idx, (_, a) in enumerate(pairs))
    S1_all = sum(abs(a) * (r / D) * C1_16[idx] for idx, (r, a) in enumerate(pairs))
    t4_sq = (S0_all * S0_all + S1_all * S1_all) / 160
    assert t4_sq < 1

    return {
        "name": name,
        "C": Fraction(1) / D,
        "D": D,
        "atoms": len(nz_all),
        "M0": M[0],
        "c2": c2,
        "c4": c4,
        "t1_ub": t1_ub,
        "t2_ub": t2_ub,
        "t3_ub": t3_ub,
        "t4_sq": t4_sq,
    }


def verify_2x2_cw() -> None:
    """Exact algebraic verification of Theorem 4: C_w >= sqrt(2) in dimension 2."""
    def cmul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def cadd(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        return (a[0] + b[0], a[1] + b[1])

    def csub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        return (a[0] - b[0], a[1] - b[1])

    def cconj(a: tuple[int, int]) -> tuple[int, int]:
        return (a[0], -a[1])

    def mmul(X, Y):
        return [
            [cadd(cmul(X[i][0], Y[0][j]), cmul(X[i][1], Y[1][j])) for j in range(2)]
            for i in range(2)
        ]

    def madj(X):
        return [[cconj(X[j][i]) for j in range(2)] for i in range(2)]

    Z0 = (0, 0)
    P1 = (1, 0)
    M1 = (-1, 0)
    PI = (0, 1)
    I2 = [[P1, Z0], [Z0, P1]]
    A = [[P1, Z0], [Z0, M1]]
    B = [[Z0, PI], [PI, Z0]]
    E = [[csub(A[i][j], B[i][j]) for j in range(2)] for i in range(2)]
    assert mmul(A, madj(A)) == I2 and mmul(madj(A), A) == I2
    assert mmul(B, madj(B)) == I2 and mmul(madj(B), B) == I2
    assert mmul(E, E) == [[Z0, Z0], [Z0, Z0]]
    EE = mmul(madj(E), E)
    assert cadd(EE[0][0], EE[1][1]) == (4, 0)
    assert csub(cmul(EE[0][0], EE[1][1]), cmul(EE[0][1], EE[1][0])) == Z0
    Y = [[Z0, M1], [M1, Z0]]
    assert mmul(A, A) == I2 and mmul(Y, Y) == I2
    anti = [[cadd(mmul(A, Y)[i][j], mmul(Y, A)[i][j]) for j in range(2)] for i in range(2)]
    assert anti == [[Z0, Z0], [Z0, Z0]]
    for a_ev in ((1, 0), (-1, 0)):
        for b_ev in ((0, 1), (0, -1)):
            diff = csub(a_ev, b_ev)
            assert diff[0] * diff[0] + diff[1] * diff[1] == 2


def planar_witness_data() -> list[tuple[Fraction, Fraction]]:
    raw = [
        ("1", "59330357113/15600000000"),
        ("103/100", "-19024/15625"),
        ("107/100", "-946223/1000000"),
        ("28/25", "-10599/250000"),
        ("117/100", "-111677/500000"),
        ("61/50", "-209607/1000000"),
        ("32/25", "-62371/1000000"),
        ("27/20", "-2937/125000"),
        ("71/50", "-2021/25000"),
        ("8/5", "-289239913/15600000000"),
        ("7/4", "-1661/200000"),
        ("21/10", "8001/500000"),
        ("47/20", "39029/1000000"),
        ("13/5", "17177/500000"),
        ("14/5", "42277/1000000"),
        ("3", "-177079/1000000"),
        ("77/25", "3977/500000"),
        ("13/4", "65727/1000000"),
        ("7/2", "14999/1000000"),
        ("23/5", "-339/15625"),
        ("5", "10773/1000000"),
        ("103/20", "37/2500"),
        ("27/5", "-14571/1000000"),
        ("34/5", "827/1000000"),
        ("7", "-483/500000"),
        ("29/4", "-801/1000000"),
        ("9", "-761/1000000"),
        ("54/5", "-303/1000000"),
        ("11", "-91/500000"),
        ("13", "-41/125000"),
        ("15", "-307/500000"),
    ]
    return [(Fraction(r), Fraction(a)) for r, a in raw]


def angular_witness_data() -> list[tuple[Fraction, Fraction]]:
    raw = [
        ("1", "3799431/1000000"),
        ("103/100", "-1386249/1000000"),
        ("107/100", "-816181/1000000"),
        ("28/25", "-63883/1000000"),
        ("117/100", "-196699/1000000"),
        ("61/50", "-203263/1000000"),
        ("32/25", "-61429/1000000"),
        ("27/20", "-17527/1000000"),
        ("71/50", "-81477/1000000"),
        ("8/5", "-4727/250000"),
        ("7/4", "53/125000"),
        ("21/10", "489/25000"),
        ("47/20", "7099/200000"),
        ("13/5", "41941/1000000"),
        ("14/5", "17313/500000"),
        ("3", "-170031/1000000"),
        ("77/25", "15867/1000000"),
        ("13/4", "57107/1000000"),
        ("7/2", "9077/500000"),
        ("23/5", "-3869/200000"),
        ("5", "6807/500000"),
        ("103/20", "5179/500000"),
        ("27/5", "-12121/1000000"),
        ("33/5", "981/1000000"),
        ("34/5", "1703/1000000"),
        ("7", "-2687/1000000"),
        ("29/4", "547/1000000"),
        ("44/5", "131/1000000"),
        ("9", "-187/1000000"),
        ("54/5", "-13/1000000"),
        ("13", "19/1000000"),
        ("15", "21/500000"),
    ]
    return [(Fraction(r), Fraction(a)) for r, a in raw]


def fmt_dec_down(x: Fraction, digits: int = 12) -> str:
    sc = 10 ** digits
    n = (x.numerator * sc) // x.denominator
    return f"{n // sc}.{n % sc:0{digits}d}"


def fmt_dec_up(x: Fraction, digits: int = 12) -> str:
    sc = 10 ** digits
    n = -((-x.numerator * sc) // x.denominator)
    return f"{n // sc}.{n % sc:0{digits}d}"


def main() -> None:
    pi_lo, pi_hi = pi_bounds()
    up = verify_upper_bound(pi_lo, pi_hi)
    pl = verify_barrier("planar_175", Fraction(4, 7), planar_witness_data(), planar=True, s0=Fraction(1, 8))
    an = verify_barrier("angular_1825", Fraction(40, 73), angular_witness_data(), planar=False, s0=Fraction(1, 16))
    verify_2x2_cw()

    print("SP-07 TIGHT SANDWICH AND ELEMENTARY KERNEL VERIFICATION")
    print(f"pi_lo          >= {fmt_dec_down(pi_lo, 18)}")
    print(f"upper_bound     : C_normal <= C_w <= {up['C']} ({float(up['C']):.3f}), strict for d_inf > 0")
    print(f"upper_params    : T={up['T']}, H={up['H']}, Jmax={up['Jmax']}, terms=11 (m=3/2,5/2)")
    print(f"upper_kp_l1_ub <= {fmt_dec_up(up['kp_l1_ub'], 9)}")
    print(f"upper_l1_w_ub  <= {fmt_dec_up(up['l1_w_ub'], 9)}")
    print(f"upper_dp_lb    >= {fmt_dec_down(up['dp_lb'], 12)}")
    print(f"upper_cell_err <= {fmt_dec_up(up['cell_err'], 12)}")
    print(f"upper_quad_err <= {fmt_dec_up(up['quad_err'], 12)}")
    print(f"upper_cos_err  <= {fmt_dec_up(up['cos_err'], 12)}")
    print(f"upper_tail_deb <= {fmt_dec_up(up['tail_debit'], 12)}")
    print(f"upper_surplus  >= {fmt_dec_down(up['surplus'], 12)} (10^-12 floor: {(up['surplus'].numerator * 10**12) // up['surplus'].denominator}/10^12)")
    print(f"planar_barrier  : C_planar >= {pl['C']} ({float(pl['C']):.4f}), D={pl['D']}, atoms={pl['atoms']}, c4={fmt_dec_down(pl['c4'], 9)}")
    print(f"planar_tiers   <= T1:{fmt_dec_up(pl['t1_ub'], 9)} T2:{fmt_dec_up(pl['t2_ub'], 9)} T3:{fmt_dec_up(pl['t3_ub'], 9)} T4_sq:{fmt_dec_up(pl['t4_sq'], 9)}")
    print(f"angular_barrier : C_angular >= {an['C']} ({float(an['C']):.4f}), D={an['D']}, atoms={an['atoms']}, -f''(0)={fmt_dec_down(2*an['c2'], 9)} < D^2={fmt_dec_down(an['D']*an['D'], 9)}")
    print(f"angular_tiers  <= T1:{fmt_dec_up(an['t1_ub'], 9)} T2:{fmt_dec_up(an['t2_ub'], 9)} T3:{fmt_dec_up(an['t3_ub'], 9)} T4_sq:{fmt_dec_up(an['t4_sq'], 9)}")
    print("cw_2x2_exact    : A=diag(1,-1), B=[[0,i],[i,0]], (A-B)^2=0, w(A-B)=1, d_inf=sqrt(2) -> C_w >= sqrt(2)")
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
