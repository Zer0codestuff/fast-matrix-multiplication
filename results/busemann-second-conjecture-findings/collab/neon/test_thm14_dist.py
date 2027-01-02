"""High-precision (mpmath, 28 dps) test of Opus-2's expansion (2) in Theorem 14
(collab/opus2/good-points.md), including the TRUE two-point distances
d(w^S, a) and d(w^S, b = R_m a) and their gradients in (nu_1, nu_2, e).

Uses Gragg-Bulirsch-Stoer (modified midpoint + Neville h^2 extrapolation)
splitting exactly at bump boundaries so every segment is C^infinity.
True unit-speed geodesic equations of g = N(x,y)^2 dx^2 + |dy|^2:
  dy/dx = sigma * N * p / c,
  dp/dx = sigma * N_y * c,
  dc/dx = -sigma * (p . N_y),
  ds/dx = sigma * N / c,
where c = sqrt(1 - |p|^2), sigma = sgn(dx/ds).
"""
import time
import mpmath as mp

mp.mp.dps = 32


def gbs_step(rhs, x0, x1, y0, tol=mp.mpf('1e-27'), nseq=(2, 4, 6, 8, 12, 16, 24, 32)):
    """Gragg-Bulirsch-Stoer single macro-step on [x0, x1]."""
    H = x1 - x0
    dim = len(y0)
    T = []  # Neville tableau rows
    h2 = []
    f0 = rhs(x0, y0)
    for k, n in enumerate(nseq):
        h = H / n
        z_prev = y0[:]
        z_curr = [y0[m] + h * f0[m] for m in range(dim)]
        for step in range(1, n):
            fm = rhs(x0 + step * h, z_curr)
            z_next = [z_prev[m] + 2 * h * fm[m] for m in range(dim)]
            z_prev, z_curr = z_curr, z_next
        fn = rhs(x1, z_curr)
        Sn = [(z_curr[m] + z_prev[m] + h * fn[m]) * mp.mpf('0.5') for m in range(dim)]
        row = [Sn]
        h2.append(h * h)
        for j in range(1, k + 1):
            ratio = h2[k - j] / h2[k]
            denom = ratio - 1
            prev_col = row[j - 1]
            upper_col = T[k - 1][j - 1]
            extrap = [prev_col[m] + (prev_col[m] - upper_col[m]) / denom for m in range(dim)]
            row.append(extrap)
        T.append(row)
        if k >= 2:
            err = max(abs(row[k][m] - T[k - 1][k - 1][m]) for m in range(dim))
            scale = max(mp.mpf(1), max(abs(row[k][m]) for m in range(dim)))
            if err <= tol * scale:
                return row[k]
    return T[-1][-1]


def gbs_integrate(rhs, x0, x1, y0, nsub=1, tol=mp.mpf('1e-27')):
    if x0 == x1:
        return y0[:]
    dx = (x1 - x0) / nsub
    x = x0
    y = y0[:]
    for _ in range(nsub):
        y = gbs_step(rhs, x, x + dx, y, tol=tol)
        x += dx
    return y


class WidgetSpace:
    def __init__(self, delta, theta, D=None, n0_const=mp.mpf('1.0'),
                 g0=(mp.mpf('0.3'), mp.mpf('0.2')),
                 nx_coeff=mp.mpf('0.1'), quad_coeff=mp.mpf('0.5'),
                 h=mp.mpf('0.05'), lam=mp.mpf('25'),
                 mu=(mp.mpf('-0.19'), mp.mpf('-0.17'))):
        self.delta = mp.mpf(delta)
        self.w = self.delta ** mp.mpf('1.5')
        self.theta = mp.mpf(theta)
        self.D = None if D is None else mp.mpf(D)
        self.n0_const = mp.mpf(n0_const)
        self.g0 = (mp.mpf(g0[0]), mp.mpf(g0[1]))
        self.nx_coeff = mp.mpf(nx_coeff)
        self.quad_coeff = mp.mpf(quad_coeff)
        self.h = mp.mpf(h)
        self.lam = mp.mpf(lam)
        self.mu = (mp.mpf(mu[0]), mp.mpf(mu[1]))
        self.qs = {
            1: (mp.mpf('0.6'), mp.mpf('0.8')),
            -2: (mp.mpf('0.6'), mp.mpf('0.8')),
            2: (mp.mpf('0.6'), mp.mpf('-0.8')),
            -1: (mp.mpf('0.6'), mp.mpf('-0.8')),
        }
        self._precompute_axis()

    def N0_and_grad(self, x, y1, y2):
        n = (self.n0_const + self.g0[0] * y1 + self.g0[1] * y2
             + self.nx_coeff * x + self.quad_coeff * (y1 * y1 + y2 * y2))
        ny1 = self.g0[0] + 2 * self.quad_coeff * y1
        ny2 = self.g0[1] + 2 * self.quad_coeff * y2
        return n, ny1, ny2

    def psi(self, tau):
        r = tau / self.h
        if abs(r) >= 1:
            return mp.mpf(0)
        t = 1 - r * r
        return (mp.mpf(15) / 16) * t * t / self.h

    def f_and_grad_k(self, k, x, y1, y2, gx1, gx2):
        tau = x / self.delta - k
        c_psi = self.psi(tau)
        if c_psi == 0:
            return mp.mpf(0), mp.mpf(0), mp.mpf(0)
        wd = self.w * self.delta
        eta1 = (y1 - gx1) / wd
        eta2 = (y2 - gx2) / wd
        q1, q2 = self.qs[k]
        u = q1 * eta1 + q2 * eta2
        if self.D is None:
            r = mp.sqrt(1 + u * u)
            phi = u * u / (1 + r)
            df_deta1 = (u / r) * q1
            df_deta2 = (u / r) * q2
        else:
            qp1, qp2 = -q2, q1
            v = qp1 * eta1 + qp2 * eta2
            invD2 = 1 / (self.D * self.D)
            arg = u * u + invD2 * v * v
            r = mp.sqrt(1 + arg)
            phi = arg / (1 + r)
            df_deta1 = (u * q1 + invD2 * v * qp1) / r
            df_deta2 = (u * q2 + invD2 * v * qp2) / r
        pref = c_psi * self.lam * self.w * self.w
        fval = pref * phi
        fy1 = (pref / wd) * df_deta1
        fy2 = (pref / wd) * df_deta2
        return fval, fy1, fy2

    def _axis_rhs(self, x, z):
        y1, y2, p1, p2, c = z
        n, ny1, ny2 = self.N0_and_grad(x, y1, y2)
        return [n * p1 / c, n * p2 / c, ny1 * c, ny2 * c, -(p1 * ny1 + p2 * ny2)]

    def _precompute_axis(self):
        wd = self.w * self.delta
        y1_0 = -wd * self.mu[0]
        y2_0 = -wd * self.mu[1]
        n0, _, _ = self.N0_and_grad(mp.mpf(0), y1_0, y2_0)
        sl = self.theta / n0
        c0 = 1 / mp.sqrt(1 + sl * sl)
        z0 = [y1_0, y2_0, mp.mpf(0), sl * c0, c0]
        self.axis_at = {mp.mpf(0): z0}
        d, h = self.delta, self.h
        for pts in ([(1 - h) * d, (1 + h) * d, (2 - h) * d, (2 + h) * d],
                    [(-1 + h) * d, (-1 - h) * d, (-2 + h) * d, (-2 - h) * d]):
            x_cur, z_cur = mp.mpf(0), z0[:]
            for xp in pts:
                z_cur = gbs_integrate(self._axis_rhs, x_cur, xp, z_cur, nsub=1)
                self.axis_at[xp] = z_cur
                x_cur = xp

    def integrate_x_piece(self, x0, x1, z_geo, sigma, k_bump=None, z_ax0=None, nsub=1):
        if k_bump is None:
            def rhs(x, z):
                y1, y2, p1, p2, c, _ = z
                n, ny1, ny2 = self.N0_and_grad(x, y1, y2)
                return [sigma * n * p1 / c, sigma * n * p2 / c,
                        sigma * ny1 * c, sigma * ny2 * c,
                        -sigma * (p1 * ny1 + p2 * ny2), sigma * n / c]
            return gbs_integrate(rhs, x0, x1, z_geo, nsub=nsub)
        else:
            def rhs_joint(x, z):
                y1, y2, p1, p2, c, _, ay1, ay2, ap1, ap2, ac = z
                n0, ny1, ny2 = self.N0_and_grad(x, y1, y2)
                fv, fy1, fy2 = self.f_and_grad_k(k_bump, x, y1, y2, ay1, ay2)
                n = n0 + fv
                gy1 = ny1 + fy1
                gy2 = ny2 + fy2
                an, any1, any2 = self.N0_and_grad(x, ay1, ay2)
                return [sigma * n * p1 / c, sigma * n * p2 / c,
                        sigma * gy1 * c, sigma * gy2 * c,
                        -sigma * (p1 * gy1 + p2 * gy2), sigma * n / c,
                        an * ap1 / ac, an * ap2 / ac,
                        any1 * ac, any2 * ac, -(ap1 * any1 + ap2 * any2)]
            z_out = gbs_integrate(rhs_joint, x0, x1, z_geo + z_ax0, nsub=nsub)
            return z_out[:6]

    def integrate_geodesic_x(self, x_start, x_end, z_start, nsub_flat=2, nsub_bump=2):
        sigma = mp.mpf(1) if x_end >= x_start else mp.mpf(-1)
        d, h = self.delta, self.h
        z = z_start[:]
        x = x_start
        if sigma > 0:
            bumps = [(1, (1 - h) * d, (1 + h) * d), (2, (2 - h) * d, (2 + h) * d)]
            for k, b0, b1 in bumps:
                if x_end <= b0:
                    return self.integrate_x_piece(x, x_end, z, sigma, None, None, nsub_flat)
                if x < b0:
                    z = self.integrate_x_piece(x, b0, z, sigma, None, None, nsub_flat)
                    x = b0
                if x_end <= b1:
                    return self.integrate_x_piece(x, x_end, z, sigma, k, self.axis_at[b0], nsub_bump)
                z = self.integrate_x_piece(b0, b1, z, sigma, k, self.axis_at[b0], nsub_bump)
                x = b1
            return self.integrate_x_piece(x, x_end, z, sigma, None, None, nsub_flat)
        else:
            bumps = [(-1, (-1 + h) * d, (-1 - h) * d), (-2, (-2 + h) * d, (-2 - h) * d)]
            for k, b0, b1 in bumps:
                if x_end >= b0:
                    return self.integrate_x_piece(x, x_end, z, sigma, None, None, nsub_flat)
                if x > b0:
                    z = self.integrate_x_piece(x, b0, z, sigma, None, None, nsub_flat)
                    x = b0
                if x_end >= b1:
                    return self.integrate_x_piece(x, x_end, z, sigma, k, self.axis_at[b0], nsub_bump)
                z = self.integrate_x_piece(b0, b1, z, sigma, k, self.axis_at[b0], nsub_bump)
                x = b1
            return self.integrate_x_piece(x, x_end, z, sigma, None, None, nsub_flat)

    def exp_from_m(self, nu, e_val, sg):
        n0, _, _ = self.N0_and_grad(mp.mpf(0), mp.mpf(0), mp.mpf(0))
        sl1 = self.w * nu[0]
        sl2 = self.theta + self.w * nu[1]
        q1, q2 = sl1 / n0, sl2 / n0
        c0 = 1 / mp.sqrt(1 + q1 * q1 + q2 * q2)
        sigma = mp.mpf(sg)
        p1_0 = sigma * q1 * c0
        p2_0 = sigma * q2 * c0
        target_s = e_val * self.delta
        x_cut = sigma * (2 + self.h) * self.delta
        z0 = [mp.mpf(0), mp.mpf(0), p1_0, p2_0, c0, mp.mpf(0)]
        z_cut = self.integrate_geodesic_x(mp.mpf(0), x_cut, z0, nsub_flat=1, nsub_bump=2)
        if z_cut[5] <= target_s:
            ds_rem = target_s - z_cut[5]
            def rhs_s(s, z):
                x, y1, y2, p1, p2, c = z
                n, ny1, ny2 = self.N0_and_grad(x, y1, y2)
                return [sigma * c / n, p1, p2, (ny1 / n) * c * c, (ny2 / n) * c * c,
                        -(p1 * ny1 + p2 * ny2) * c / n]
            return gbs_integrate(rhs_s, mp.mpf(0), ds_rem, [x_cut] + z_cut[:5], nsub=1)
        else:
            x_cur = sigma * target_s / (n0 / c0)
            for _ in range(10):
                z_try = self.integrate_geodesic_x(mp.mpf(0), x_cur, z0, nsub_flat=1, nsub_bump=2)
                err = z_try[5] - target_s
                if abs(err) < mp.mpf('1e-24'):
                    return [x_cur] + z_try[:5]
                n_cur, _, _ = self.N0_and_grad(x_cur, z_try[0], z_try[1])
                x_cur -= err / (sigma * n_cur / z_try[4])
            return [x_cur] + z_try[:5]

    def base_point_wS(self, S):
        n0, _, _ = self.N0_and_grad(mp.mpf(0), mp.mpf(0), mp.mpf(0))
        vx = self.w * S
        vy1 = mp.mpf(-1)
        nrm = mp.sqrt(n0 * n0 * vx * vx + vy1 * vy1)
        vx /= nrm
        vy1 /= nrm
        c0 = n0 * abs(vx)
        sigma_w = mp.mpf(1) if vx >= 0 else mp.mpf(-1)
        def rhs_s(s, z):
            x, y1, y2, p1, p2, c = z
            n, ny1, ny2 = self.N0_and_grad(x, y1, y2)
            return [sigma_w * c / n, p1, p2, (ny1 / n) * c * c, (ny2 / n) * c * c,
                    -(p1 * ny1 + p2 * ny2) * c / n]
        z = gbs_integrate(rhs_s, mp.mpf(0), mp.mpf(1),
                          [mp.mpf(0), mp.mpf(0), mp.mpf(0), vy1, mp.mpf(0), c0], nsub=2)
        return z[0], z[1], z[2]

    def shoot_distance(self, w_pt, target_pt, guess=None, J_cache=None):
        xw, yw1, yw2 = w_pt
        xt, yt1, yt2 = target_pt
        sigma = mp.mpf(1) if xt >= xw else mp.mpf(-1)
        if guess is None:
            I1 = mp.quad(lambda s: 1 / (self.N0_and_grad(0, s - 1, 0)[0] ** 2), [0, 1])
            nw, _, _ = self.N0_and_grad(xw, yw1, yw2)
            c0 = abs(xt - xw) / (nw * I1)
            phi = mp.atan2(yt2 - yw2, yt1 - yw1)
        else:
            c0, phi = guess

        def shoot(c_val, ph_val):
            s_val = mp.sqrt(1 - c_val * c_val)
            p1_0 = s_val * mp.cos(ph_val)
            p2_0 = s_val * mp.sin(ph_val)
            z0 = [yw1, yw2, p1_0, p2_0, c_val, mp.mpf(0)]
            return self.integrate_geodesic_x(xw, xt, z0, nsub_flat=4, nsub_bump=2)

        J = J_cache
        prev_res = mp.mpf('1e100')
        z = shoot(c0, phi)
        for it in range(25):
            r1 = z[0] - yt1
            r2 = z[1] - yt2
            res = mp.hypot(r1, r2)
            if res < mp.mpf('1e-24'):
                break
            if J is None or it == 1 or res > prev_res * mp.mpf('0.05'):
                dc = c0 * mp.mpf('1e-12')
                dph = mp.mpf('1e-12')
                zc = shoot(c0 + dc, phi)
                zp = shoot(c0, phi + dph)
                J = mp.matrix([
                    [(zc[0] - z[0]) / dc, (zp[0] - z[0]) / dph],
                    [(zc[1] - z[1]) / dc, (zp[1] - z[1]) / dph],
                ])
            step = mp.lu_solve(J, mp.matrix([-r1, -r2]))
            c0 += step[0]
            phi += step[1]
            prev_res = res
            z = shoot(c0, phi)
        res = mp.hypot(z[0] - yt1, z[1] - yt2)
        assert res < mp.mpf('1e-19'), f"shoot resid {res}"
        nt, _, _ = self.N0_and_grad(xt, z[0], z[1])
        cov = (sigma * nt * z[4], z[2], z[3])
        return z[5], cov, (c0, phi), J


def flat_kicked_model(nu, e_val, h=mp.mpf('0.05'), lam=mp.mpf('25'),
                      mu=(mp.mpf('-0.19'), mp.mpf('-0.17'))):
    qs = {
        1: (mp.mpf('0.6'), mp.mpf('0.8')),
        -2: (mp.mpf('0.6'), mp.mpf('0.8')),
        2: (mp.mpf('0.6'), mp.mpf('-0.8')),
        -1: (mp.mpf('0.6'), mp.mpf('-0.8')),
    }
    def psi(tau):
        r = tau / h
        if abs(r) >= 1:
            return mp.mpf(0)
        t = 1 - r * r
        return (mp.mpf(15) / 16) * t * t / h
    out = []
    for sg in (-1, 1):
        def rhs_k(k):
            def r(t, z):
                y1, y2, v1, v2 = z
                c_psi = psi(sg * t - k)
                if c_psi == 0:
                    return [v1, v2, mp.mpf(0), mp.mpf(0)]
                q1, q2 = qs[k]
                u = q1 * y1 + q2 * y2
                fac = lam * c_psi * u / mp.sqrt(1 + u * u)
                return [v1, v2, fac * q1, fac * q2]
            return r
        z = [mu[0], mu[1], sg * nu[0], sg * nu[1]]
        z = [z[0] + (1 - h) * z[2], z[1] + (1 - h) * z[3], z[2], z[3]]
        z = gbs_integrate(rhs_k(sg * 1), 1 - h, 1 + h, z, nsub=2)
        dt = (2 - h) - (1 + h)
        z = [z[0] + dt * z[2], z[1] + dt * z[3], z[2], z[3]]
        z = gbs_integrate(rhs_k(sg * 2), 2 - h, 2 + h, z, nsub=2)
        dt = e_val - (2 + h)
        z = [z[0] + dt * z[2], z[1] + dt * z[3], z[2], z[3]]
        out.append(z)
    return out[0][0] - out[1][0]


def test_case(label, delta, theta, S, D=None, n0_const=mp.mpf('1.0'), do_fd=True):
    t0 = time.time()
    nu0 = (mp.mpf('0.37914'), mp.mpf('0.09768'))
    e0 = mp.mpf('2.3192')
    sp = WidgetSpace(delta=delta, theta=theta, D=D, n0_const=n0_const)
    w_pt = sp.base_point_wS(mp.mpf(S))
    wd = sp.w * sp.delta

    za0 = sp.exp_from_m(nu0, e0, -1)
    zb0 = sp.exp_from_m(nu0, e0, +1)
    da0, cova0, ga0, Ja0 = sp.shoot_distance(w_pt, za0[:3])
    db0, covb0, gb0, Jb0 = sp.shoot_distance(w_pt, zb0[:3])
    phi0 = (da0 - db0) / wd
    rc0 = (za0[1] - zb0[1]) / wd

    # Gradients via Gauss's Lemma (exact arrival covectors) and optionally direct FD of distances
    eps_fd = mp.mpf('1e-6')
    grad_gauss = []
    grad_rc = []
    grad_fd = []
    for idx in range(3):
        nu_p = list(nu0); e_p = e0
        nu_m = list(nu0); e_m = e0
        if idx < 2:
            nu_p[idx] += eps_fd; nu_m[idx] -= eps_fd
        else:
            e_p += eps_fd; e_m -= eps_fd
        zap = sp.exp_from_m(tuple(nu_p), e_p, -1)
        zbp = sp.exp_from_m(tuple(nu_p), e_p, +1)
        zam = sp.exp_from_m(tuple(nu_m), e_m, -1)
        zbm = sp.exp_from_m(tuple(nu_m), e_m, +1)
        da_vec = [(zap[j] - zam[j]) / (2 * eps_fd) for j in range(3)]
        db_vec = [(zbp[j] - zbm[j]) / (2 * eps_fd) for j in range(3)]
        grad_rc.append((da_vec[1] - db_vec[1]) / wd)
        g_val = (sum(cova0[j] * da_vec[j] for j in range(3))
                 - sum(covb0[j] * db_vec[j] for j in range(3))) / wd
        grad_gauss.append(g_val)
        if do_fd:
            dap, _, _, _ = sp.shoot_distance(w_pt, zap[:3], ga0, Ja0)
            dbp, _, _, _ = sp.shoot_distance(w_pt, zbp[:3], gb0, Jb0)
            dam, _, _, _ = sp.shoot_distance(w_pt, zam[:3], ga0, Ja0)
            dbm, _, _, _ = sp.shoot_distance(w_pt, zbm[:3], gb0, Jb0)
            grad_fd.append(((dap - dbp) - (dam - dbm)) / (2 * eps_fd * wd))

    # Also test pure background distance difference d_g0(w^S, a0) - d_g0(w^S, b0) by zeroing lam!
    sp0 = WidgetSpace(delta=delta, theta=theta, D=D, n0_const=n0_const, lam=mp.mpf('0'))
    da_bg, _, _, _ = sp0.shoot_distance(w_pt, za0[:3], ga0)
    db_bg, _, _, _ = sp0.shoot_distance(w_pt, zb0[:3], gb0)
    bg_phi0 = (da_bg - db_bg) / wd
    extra_f_diff = ((da0 - da_bg) - (db0 - db_bg)) / wd
    extra_fa = (da0 - da_bg) / wd
    extra_fb = (db0 - db_bg) / wd

    dt = time.time() - t0
    S_val = mp.mpf(S)
    print(f"=== {label} ({dt:.2f}s) ===", flush=True)
    print(f"  Phi/(w*d)          = {mp.nstr(phi0, 12)}")
    print(f"  Rc + 2eS           = {mp.nstr(rc0 + 2*e0*S_val, 12)}   (Rc = {mp.nstr(rc0, 10)})")
    print(f"  Phi - (Rc + 2eS)   = {mp.nstr(phi0 - (rc0 + 2*e0*S_val), 10)}")
    print(f"  d_g0_diff/(w*d)    = {mp.nstr(bg_phi0, 12)}   |  extra_f: a={mp.nstr(extra_fa, 8)}, b={mp.nstr(extra_fb, 8)}, diff={mp.nstr(extra_f_diff, 8)}")
    print(f"  grad_Phi (Gauss)   = ({mp.nstr(grad_gauss[0], 10)}, {mp.nstr(grad_gauss[1], 10)}, {mp.nstr(grad_gauss[2], 10)})")
    print(f"  grad_Rc + (0,0,2S) = ({mp.nstr(grad_rc[0], 10)}, {mp.nstr(grad_rc[1], 10)}, {mp.nstr(grad_rc[2] + 2*S_val, 10)})")
    print(f"  diff grad          = ({mp.nstr(grad_gauss[0] - grad_rc[0], 8)}, {mp.nstr(grad_gauss[1] - grad_rc[1], 8)}, {mp.nstr(grad_gauss[2] - (grad_rc[2] + 2*S_val), 8)})")
    if do_fd:
        fd_err = max(abs(grad_fd[j] - grad_gauss[j]) for j in range(3))
        print(f"  |FD - Gauss|       = {mp.nstr(fd_err, 5)}")


if __name__ == '__main__':
    nu0 = (mp.mpf('0.37914'), mp.mpf('0.09768'))
    e0 = mp.mpf('2.3192')
    Sstar = mp.mpf('1.0611')
    eps_fd = mp.mpf('1e-6')
    f0 = flat_kicked_model(nu0, e0)
    gf0 = [
        (flat_kicked_model((nu0[0] + eps_fd, nu0[1]), e0) - flat_kicked_model((nu0[0] - eps_fd, nu0[1]), e0)) / (2 * eps_fd),
        (flat_kicked_model((nu0[0], nu0[1] + eps_fd), e0) - flat_kicked_model((nu0[0], nu0[1] - eps_fd), e0)) / (2 * eps_fd),
        (flat_kicked_model(nu0, e0 + eps_fd) - flat_kicked_model(nu0, e0 - eps_fd)) / (2 * eps_fd),
    ]
    print(f"FLAT MODEL (h=0.05): F = {mp.nstr(f0, 12)}, F + 2eS* = {mp.nstr(f0 + 2*e0*Sstar, 12)}", flush=True)
    print(f"  grad F          = ({mp.nstr(gf0[0], 10)}, {mp.nstr(gf0[1], 10)}, {mp.nstr(gf0[2], 10)})", flush=True)
    print(f"  grad (F + 2eS*) = ({mp.nstr(gf0[0], 10)}, {mp.nstr(gf0[1], 10)}, {mp.nstr(gf0[2] + 2*Sstar, 10)})\n", flush=True)

    for delta in ('1e-2', '1e-3', '1e-4'):
        test_case(f"theta=0, S=S*, delta={delta}, D=inf", delta, '0', '1.0611', D=None, do_fd=(delta == '1e-3'))
    print()
    for delta in ('1e-2', '1e-3', '1e-4'):
        test_case(f"theta=0.05, S=S*, delta={delta}, D=inf", delta, '0.05', '1.0611', D=None, do_fd=(delta == '1e-3'))
    print()
    test_case("theta=0.05, S=S*, delta=1e-4, D=20", '1e-4', '0.05', '1.0611', D='20', do_fd=False)
    test_case("theta=0, S=S*, delta=1e-4, N0(0)=1.05", '1e-4', '0', '1.0611', D=None, n0_const='1.05', do_fd=False)
