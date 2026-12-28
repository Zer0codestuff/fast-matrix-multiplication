#!/usr/bin/env python3
"""Verifier for PROOF.md (MI-09, arithmetic symmetric modulus).

Pure standard library, deterministic, no wall-clock output.  Exact claims use
fractions.Fraction; analytic inequalities use outward rounded interval
arithmetic on IEEE doubles (every +,-,*,/,sqrt is widened by one ulp).
Section numbers refer to PROOF.md.
"""
import sys

if sys.flags.optimize:
    sys.stderr.write("refusing to run with -O or -OO\n")
    sys.exit(2)

from fractions import Fraction as Fr
from math import floor, inf, isqrt, nextafter, sqrt

COUNT = 0


def need(ok, what):
    """hard check, independent of the assert statement"""
    global COUNT
    COUNT += 1
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


# ---------------------------------------------------------------- intervals
class I:
    __slots__ = ("a", "b")

    def __init__(s, a, b=None):
        s.a = a
        s.b = a if b is None else b

    def __add__(s, o):
        if o.__class__ is not I:
            o = K(o)
        return I(nextafter(s.a + o.a, -inf), nextafter(s.b + o.b, inf))

    __radd__ = __add__

    def __neg__(s):
        return I(-s.b, -s.a)

    def __sub__(s, o):
        if o.__class__ is not I:
            o = K(o)
        return I(nextafter(s.a - o.b, -inf), nextafter(s.b - o.a, inf))

    def __rsub__(s, o):
        return K(o) - s

    def __mul__(s, o):
        if o.__class__ is not I:
            o = K(o)
        a, b, c, d = s.a, s.b, o.a, o.b
        if a >= 0 and c >= 0:
            lo = a * c
            hi = b * d
        else:
            w = (a * c, a * d, b * c, b * d)
            lo = min(w)
            hi = max(w)
        return I(nextafter(lo, -inf), nextafter(hi, inf))

    __rmul__ = __mul__

    def inv(s):
        if s.a <= 0 <= s.b:
            raise ZeroDivisionError("interval contains zero")
        return I(nextafter(1.0 / s.b, -inf), nextafter(1.0 / s.a, inf))

    def __truediv__(s, o):
        if o.__class__ is not I:
            o = K(o)
        return s * o.inv()

    def __rtruediv__(s, o):
        return K(o) * s.inv()

    def sq(s):
        a, b = s.a, s.b
        if a >= 0:
            lo, hi = a * a, b * b
        elif b <= 0:
            lo, hi = b * b, a * a
        else:
            lo, hi = 0.0, max(a * a, b * b)
        return I(max(0.0, nextafter(lo, -inf)), nextafter(hi, inf))

    def rt(s):
        need(s.a >= 0, "sqrt of a possibly negative interval")
        return I(max(0.0, nextafter(sqrt(s.a), -inf)), nextafter(sqrt(s.b), inf))


def K(x):
    """integers (small) and floats, exact"""
    return x if x.__class__ is I else I(float(x))


def hull(*L):
    return I(min(x.a for x in L), max(x.b for x in L))


def meet(x, y):
    a = max(x.a, y.a)
    b = min(x.b, y.b)
    need(a <= b, "inconsistent enclosures")
    return I(a, b)


def milli(n):
    return I(float(n)) / I(1000.0)


# ------------------------------------------------ section 4: Bellman function
N = 64  # cells in xi
LAM = I(1.0870251577, 1.0870251578)


class ZF:
    """v[j] encloses f(j/N); d[j], e[j] enclose f', f'' on cell j."""

    def __init__(s, z, d, e):
        s.v = [z] * (N + 1)
        s.d = [d] * N
        s.e = [e] * N
        s.g = z

    def jet(s, X):
        i = max(0, min(N - 1, int(X.a * N)))
        k = max(0, min(N - 1, int(X.b * N)))
        d = hull(*s.d[i:k + 1])
        e = hull(*s.e[i:k + 1])
        z = None
        for j in range(i, k + 1):
            a = max(X.a, j / N) if j > 0 else X.a
            b = min(X.b, (j + 1) / N) if j < N - 1 else X.b
            if a > b:
                continue
            Y = I(a, b)
            t = meet(s.v[j] + s.d[j] * (Y - j / N), s.v[j + 1] + s.d[j] * (Y - (j + 1) / N))
            z = t if z is None else hull(z, t)
        return meet(z, s.g), d, e


def den(zf, s, lam):
    """D(s) = lam - 2s + lam s^2 - s^2 f(s) with two derivatives"""
    z, d, e = zf.jet(s)
    s2 = s.sq()
    return (lam * (1 + s2) - 2 * s - s2 * z,
            2 * (lam * s) - 2 - 2 * (s * z) - s2 * d,
            2 * lam - 2 * z - 4 * (s * d) - s2 * e)


def crit(zf, X, r, lam):
    """has the sign of d/drho log Phi(xi,rho)"""
    s = X * r.sq()
    D, D1, _ = den(zf, s, lam)
    return (1 - 2 * (lam * r)) * D - r.sq() * (1 - lam * r) * X * D1


def locate(zf, X, lam):
    """interval holding every critical point in (0,1/lam)"""
    a = (1 / (2 * lam)).a
    st = 1 / 256
    while st > 1e-7:
        if a + st < 1 / lam.b and crit(zf, X, I(a, a + st), lam).a > 0:
            a += st
        else:
            st /= 2
    b = (1 / lam).b
    st = 1 / 256
    while st > 1e-7:
        if b - st > a and crit(zf, X, I(b - st, b), lam).b < 0:
            b -= st
        else:
            st /= 2
    return I(a, b)


def bell(zf, X, lam):
    """enclosures of rho*, (Tf), (Tf)', (Tf)'' on X and of L_rhorho"""
    R = locate(zf, X, lam)
    s = X * R.sq()
    D, D1, D2 = den(zf, s, lam)
    E1 = D1 / D
    E2 = D2 / D - E1.sq()
    r2 = R.sq()
    Lx = -(E1 * r2)
    Lxx = -(E2 * r2.sq())
    Lxr = -(2 * (E2 * X * R * r2) + 2 * (E1 * R))
    Lrr = -(2 / r2) - 2 * (lam / (1 - lam * R)).sq() - 4 * (E2 * X.sq() * r2) - 2 * (E1 * X)
    need(Lrr.b < 0, "strict concavity of log Phi at critical points")
    c = I((R.a + R.b) / 2)

    def phi(r):
        return (r * (1 - lam * r)).sq() / den(zf, X * r.sq(), lam)[0]

    pc = phi(c)
    Dc, D1c, _ = den(zf, X * c.sq(), lam)
    Fc = 2 / c - 2 * (lam / (1 - lam * c)) - 2 * (X * c * D1c / Dc)
    u = I(0.0, (Fc.sq() / (2 * I(-Lrr.b))).b)
    need(u.b < 1, "exponent range")
    z = I(pc.a, min((pc * (1 + u + u.sq())).b, phi(R).b))
    return R, z, z * Lx, z * (Lx.sq() + Lxx - Lxr.sq() / Lrr), Lrr


def build_Z(lam):
    zf = ZF(I(0.045, 0.095), I(0.0, 0.12), I(-0.6, 0.6))
    for j in range(64):
        D, D1, _ = den(zf, I(0.85 * (j / 64), nextafter(0.85 * ((j + 1) / 64), inf)), lam)
        need(D.a > 0 and D1.b < 0, "D>0, D'<0 on [0,0.85]")
    need((1 / lam.sq()).b < 0.85, "1/lam^2 < 0.85")
    k = 0.0  # contraction constant of T on the class
    for j in range(256):
        r = I(j / 256 * 0.93, nextafter((j + 1) / 256 * 0.93, inf))
        s = r.sq()
        s = I(s.a, min(s.b, 0.85))
        if (1 - lam * r).b <= 0:
            continue
        D = lam * (1 + s.sq()) - 2 * s - s.sq() * I(0.095)
        need(D.a > 0, "D>0 for contraction")
        k = max(k, ((r * (1 - lam * r)).sq() * s.sq() / D.sq()).b)
    need((I(0.93) * lam).a > 1, "rho range covered")
    need(k < 0.2, "contraction constant below 1/5")
    for it in range(4):
        rows = [bell(zf, I(j / N, (j + 1) / N), lam) for j in range(N)]
        if it == 0:
            for _, z, d, e, _ in rows:
                need(0.045 < z.a and z.b < 0.095, "class: values")
                need(d.a >= 0 and d.b < 0.12, "class: first derivative")
                need(-0.6 < e.a and e.b < 0.6, "class: second derivative")
        v = [bell(zf, I(j / N), lam)[1] for j in range(N + 1)]
        zf.d = [r[2] for r in rows]
        zf.e = [r[3] for r in rows]
        zf.v = v
        zf.r = [r[0] for r in rows]
        zf.l = [r[4] for r in rows]
    return zf


# ------------------------------- section 4.4: lambda* to 45 digits, Fractions
BITS = 240
ONE = 1 << BITS


class J:
    """interval with rational endpoints on the grid 2^-BITS"""
    __slots__ = ("a", "b")

    def __init__(s, a, b):
        s.a = Fr(floor(a * ONE), ONE)
        s.b = Fr(-floor(-b * ONE), ONE)

    def __add__(s, o):
        o = jj(o)
        return J(s.a + o.a, s.b + o.b)

    __radd__ = __add__

    def __neg__(s):
        return J(-s.b, -s.a)

    def __sub__(s, o):
        return s + (-jj(o))

    def __rsub__(s, o):
        return jj(o) - s

    def __mul__(s, o):
        o = jj(o)
        w = (s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b)
        return J(min(w), max(w))

    __rmul__ = __mul__

    def __truediv__(s, o):
        o = jj(o)
        need(o.a > 0 or o.b < 0, "rational interval division")
        return s * J(1 / o.b, 1 / o.a)

    def __rtruediv__(s, o):
        return jj(o) / s

    def mag(s):
        return max(abs(s.a), abs(s.b))


def jj(x):
    return x if isinstance(x, J) else J(Fr(x), Fr(x))


# approximate maximisers rho_1, rho_2, ... (only accuracy depends on them)
RHO = [Fr(x) for x in (
    "0.606342681813509462867665821064829795140127657",
    "0.498127906884676356096313634545842434145967023",
    "0.468420547111325197570202438185614021657671595",
    "0.461776147443798107603218485579391667800893288",
    "0.460353674389241810674015449275845506186267509",
    "0.460051963625017426950198048717702512852675121",
    "0.459988095902653591683531215840228771616494616",
    "0.459974581686228668361848141121378760599229239",
    "0.459971722371409816908164118615779797721349110",
    "0.459971117413764580196584388410538085589567565",
    "0.459970989420755895595891702798688568074430694",
    "0.459970962340849218524722508413934885542300652",
    "0.459970956611464282045116003933566377881857952",
    "0.459970955399279509276325656736562281697039767")]
LLO = Fr("1.087025157750600980408103297244641849564746")
LHI = Fr("1.087025157750600980408103297244641849564747")


def Z_at_one(lam, zf):
    """rigorous enclosure of Z_lam(1), lam a Fraction inside LAM"""
    xs = [Fr(1)]
    for r in RHO:
        xs.append(Fr(floor(xs[-1] * r * r * ONE), ONE))
    z0 = Fr(1) / (16 * lam ** 3)
    x = xs[-1]
    z = J(z0, z0 + Fr(12, 100) * x)
    d0 = z0 / (2 * lam ** 3)
    d = J(d0 - Fr(6, 10) * x, d0 + Fr(6, 10) * x)
    for k in range(len(RHO) - 1, -1, -1):
        x, r, node = xs[k], RHO[k], xs[k + 1]
        cell = max(0, min(N - 1, int(x * N)))
        # x may be a cell endpoint (x=1); cells are closed
        R, Lrr = zf.r[cell], zf.l[cell]
        need(Fr(R.a) <= r <= Fr(R.b), "node inside critical interval")
        m = -Fr(Lrr.b)

        def f_at(s):  # Z and Z' at an interval s close to node
            dev = (s - node).mag()
            zz = z + J(Fr(0) - Fr(12, 100) * dev, Fr(12, 100) * dev)
            dd = d + J(-Fr(6, 10) * dev, Fr(6, 10) * dev)
            s2 = s * s
            D = lam * (1 + s2) - 2 * s - s2 * zz
            return D, 2 * lam * s - 2 - 2 * s * zz - s2 * dd

        rj = jj(r)
        D, D1 = f_at(jj(x) * rj * rj)
        F = 2 / rj - 2 * lam / (1 - lam * rj) - 2 * x * rj * D1 / D
        val = rj * rj * (1 - lam * rj) * (1 - lam * rj) / D
        u = F.mag() ** 2 / (2 * m)
        need(u < 1, "small exponent")
        new = J(val.a, val.b * (1 + u + u * u))
        h = F.mag() / m
        rr = J(r - h, r + h)
        D, D1 = f_at(jj(x) * rr * rr)
        d = -(new * D1 / D * rr * rr)
        z = new
    return z


# ------------------------------------------- section 5: the certificate at lam*
lam = LAM
TAU = 1330 / 2048  # 665/1024, exact
Zr = I(0.0)
U1 = I(1.0)


def pieces(nodes):
    return [(x0, y0, x1, y1, (y1 - y0) / (x1 - x0)) for (x0, y0), (x1, y1) in zip(nodes, nodes[1:])]


def setup(zf):
    global Zf, E1, SIG, KP, KM, Q2, Q3, Q4, K0
    Zf = zf
    top = bell(zf, I(1.0), lam)
    E1 = top[0]
    SIG = 2 * top[2]
    Q2, Q3, Q4 = milli(490), milli(-265), milli(-285)
    K0 = milli(423)
    ki = milli(896)
    KP = pieces([(I(0.0), ki), (milli(650), ki), (milli(700), milli(985)), (milli(780), milli(822)),
                 (milli(860), milli(649)), (milli(930), milli(602)), (I(1.0), K0)])
    KM = pieces([(I(0.0), -ki), (milli(330), -ki), (milli(468), milli(-734)), (E1, -K0),
                 (milli(700), milli(-367)), (milli(800), milli(-232)), (milli(900), milli(-22)), (I(1.0), K0)])


def kap(PC, X):
    """hull of values and of slopes of a piecewise linear function on X"""
    v = s = None
    for x0, y0, x1, y1, m in PC:
        if X.b < x0.a or X.a > x1.b:
            continue
        Y = I(max(X.a, x0.a), min(X.b, x1.b))
        t = y0 + m * (Y - x0) if Y.b - x0.a < x1.b - Y.a else y1 + m * (Y - x1)
        v = t if v is None else hull(v, t)
        s = m if s is None else hull(s, m)
    return v, s


def Zjet(X):
    z, d, e = Zf.jet(X)
    j = int(X.a * N)
    if j < N and X.b <= (j + 1) / N:
        y = X - j / N
        w = I((j + 1) / N) - X
        lin = Zf.v[j] + (Zf.v[j + 1] - Zf.v[j]) * y * float(N)
        z = meet(z, lin - Zf.e[j] * y * w / 2)
    return z, d, e


def Pjet(X, center):
    """W(t) at eta=e^{-t}, with two eta-derivatives"""
    if center:
        u = 1 - X
        return (lam - 1 - SIG * u + u.sq() * (Q2 + u * (Q3 + u * Q4)),
                SIG - u * (2 * Q2 + u * (3 * Q3 + 4 * (u * Q4))),
                2 * Q2 + u * (6 * Q3 + 12 * (u * Q4)))
    x2 = X.sq()
    z, d, e = Zjet(I(x2.a, min(1.0, x2.b)))
    return z, 2 * (X * d), 2 * d + 4 * (x2 * e)


def Vjet(X, center):
    """W(-t) = lam - 2 eta^2 + lam eta^4 - eta^4 P(eta)"""
    P, P1, P2 = Pjet(X, center)
    x2 = X.sq()
    x3 = X * x2
    x4 = x2.sq()
    return (lam - 2 * x2 + lam * x4 - x4 * P,
            -4 * X + 4 * (lam * x3) - 4 * (x3 * P) - x4 * P1,
            -4 + 12 * (lam * x2) - 12 * (x2 * P) - 8 * (x3 * P1) - x4 * P2)


def mul(f, g):
    return (f[0] * g[0], f[1] * g[0] + f[0] * g[1], f[2] * g[0] + f[0] * g[2],
            f[3] * g[0] + 2 * (f[1] * g[1]) + f[0] * g[3],
            f[4] * g[0] + f[1] * g[2] + f[2] * g[1] + f[0] * g[4],
            f[5] * g[0] + 2 * (f[2] * g[2]) + f[0] * g[5])


def sub(f, g):
    return tuple(a - b for a, b in zip(f, g))


def add(f, g):
    return tuple(a + b for a, b in zip(f, g))


def scl(f, c):
    return tuple(a * c for a in f)


def inx(t):
    return (t[0], t[1], Zr, t[2], Zr, Zr)


def iny(t):
    return (t[0], Zr, t[1], Zr, Zr, t[2])


ONEJ = (U1, Zr, Zr, Zr, Zr, Zr)


def R1(X, Y, ka, kb, cx, cy):
    """P(x)V(y)(1-ab)^2 x^4 - y^2(x-lam y)^2(1+a^2)(1+b^2), a=k+(x), b=k-(y)"""
    a = inx((ka[0], ka[1], Zr))
    b = iny((kb[0], kb[1], Zr))
    x = (X, U1, Zr, Zr, Zr, Zr)
    y = (Y, Zr, U1, Zr, Zr, Zr)
    c = mul(sub(ONEJ, mul(a, b)), mul(x, x))
    A = mul(mul(inx(Pjet(X, cx)), iny(Vjet(Y, cy))), mul(c, c))
    w = mul(y, sub(x, scl(y, lam)))
    return sub(A, mul(mul(w, w), mul(add(ONEJ, mul(a, a)), add(ONEJ, mul(b, b)))))


def R2(X, Y, ka, kb, cx, cy):
    """V(x)V(y)(1-ab)^2 - x^2y^2(1-lam xy)^2(1+a^2)(1+b^2), a=k-(x), b=k-(y)"""
    a = inx((ka[0], ka[1], Zr))
    b = iny((kb[0], kb[1], Zr))
    xy = mul((X, U1, Zr, Zr, Zr, Zr), (Y, Zr, U1, Zr, Zr, Zr))
    c = sub(ONEJ, mul(a, b))
    A = mul(mul(inx(Vjet(X, cx)), iny(Vjet(Y, cy))), mul(c, c))
    w = mul(xy, sub(ONEJ, scl(xy, lam)))
    return sub(A, mul(mul(w, w), mul(add(ONEJ, mul(a, a)), add(ONEJ, mul(b, b)))))


def pick(X):
    return True if X.a >= TAU else False if X.b <= TAU else None


def positive(R, KX, X, Y):
    cx, cy = pick(X), pick(Y)
    if cx is None or cy is None:
        return False
    G = R(X, Y, kap(KX, X), kap(KM, Y), cx, cy)
    if G[0].a > 0:
        return True
    mx, my = (X.a + X.b) / 2, (Y.a + Y.b) / 2
    x, y = I(mx), I(my)
    c = R(x, y, kap(KX, x), kap(KM, y), cx, cy)[0]
    return (c + G[1] * (X - mx) + G[2] * (Y - my)).a > 0


H = 0.03


def contact(R, KX):
    """second order condition on (1-[0,H]) x (rho*(1)+[-H,H]), each quadrant"""
    n = 0
    st = [(0.0, H, s, 0.0, H) for s in (1, -1)]
    while st:
        u0, u1, s, d0, d1 = st.pop()
        n += 1
        d = I(d0, d1) if s > 0 else I(-d1, -d0)
        X = 1 - I(u0, u1)
        X = I(X.a, min(1.0, X.b))
        m = KM[3][4] if s > 0 else KM[2][4]
        G = R(X, E1 + d, kap(KX, X), (-K0 + m * d, m), True, False)
        cr = G[4] if s < 0 else -G[4]
        if G[3].a > 0 and G[5].a > 0 and (cr.a >= 0 or (G[3] * G[5] - I(cr.a).sq()).a > 0):
            continue
        need(u1 - u0 > 2e-5, "contact second order condition")
        um, dm = (u0 + u1) / 2, (d0 + d1) / 2
        st += [(a, b, s, c, e) for a, b in ((u0, um), (um, u1)) for c, e in ((d0, dm), (dm, d1))]
    return n


def sweep(R, KX, box, skip):
    n = 0
    st = [box]
    while st:
        X, Y = st.pop()
        n += 1
        if skip(X, Y) or positive(R, KX, X, Y):
            continue
        wx, wy = X.b - X.a, Y.b - Y.a
        need(max(wx, wy) > 1e-5, "C1 sweep")
        if X.a < TAU < X.b:
            st += [(I(X.a, TAU), Y), (I(TAU, X.b), Y)]
        elif Y.a < TAU < Y.b:
            st += [(X, I(Y.a, TAU)), (X, I(TAU, Y.b))]
        elif wx >= wy:
            m = (X.a + X.b) / 2
            st += [(I(X.a, m), Y), (I(m, X.b), Y)]
        else:
            m = (Y.a + Y.b) / 2
            st += [(X, I(Y.a, m)), (X, I(m, Y.b))]
    return n


def in_contact(X, Y):
    return X.a >= 1 - H + 1e-12 and Y.a >= E1.b - H + 1e-12 and Y.b <= E1.a + H - 1e-12


def check_C1():
    ca, cb = contact(R1, KP), contact(R2, KM)

    def ska(X, Y):
        return (X - lam * Y).b <= 0 or in_contact(X, Y)

    a = sweep(R1, KP, (I(TAU, 1.0), I(0.0, 1.0)), ska)
    need((lam * I(nextafter(0.33, 0))).a > 0.355, "region with both ends in the tail")
    b = sweep(R1, KP, (I(0.355, TAU), I(nextafter(0.33, 0), 1.0)), ska)

    def skb(X, Y):
        return X.b < Y.a or (1 - lam * (X * Y)).b <= 0 or in_contact(X, Y)

    c = sweep(R2, KM, (I(0.0, 1.0), I(0.0, 1.0)), skb)
    for PC in (KP, KM):
        for p in PC:
            need(max(abs(p[1].a), abs(p[1].b), abs(p[3].a), abs(p[3].b)) < 1, "|kappa|<1")
    for j in range(256):
        X = I(j / 256, (j + 1) / 256)
        for c0 in ((True, False) if X.a < TAU < X.b else (pick(X),)):
            Y = I(max(X.a, TAU), X.b) if c0 and X.a < TAU else X
            need(Pjet(Y, c0)[0].a > 0 and Vjet(Y, c0)[0].a > 0, "W positive")
    return ca, cb, a, b, c


def Fjet(X, center):
    P, V = Pjet(X, center), Vjet(X, center)
    a, a1 = kap(KP, X)
    b, b1 = kap(KM, X)
    x2 = X.sq()
    qa, qb = 1 + a.sq(), 1 + b.sq()
    p, v = (P[0] / qa).rt(), (V[0] / qb).rt()
    lp = P[1] / (2 * P[0]) - a * a1 / qa
    lv = V[1] / (2 * V[0]) - b * b1 / qb
    return ((x2 * p, x2 * p * a, v, v * b),
            (2 * X * p + x2 * p * lp, x2 * p * (2 / X * a + lp * a + a1), v * lv, v * (lv * b + b1)))


def nsq(v):
    return v[0].sq() + v[1].sq() + v[2].sq() + v[3].sq()


Z4 = (Zr, Zr, Zr, Zr)
MM = 2048
G0, GT = 532, 1330


def mean(S, n, ends):
    """hull of (S + sum th_i ends_i)/(n + sum th_i), 0<=th_i<=1 (extremes at vertices)"""
    c = []
    for mask in range(1 << len(ends)):
        k = n + bin(mask).count("1")
        if k:
            t = S
            for i, w in enumerate(ends):
                if mask >> i & 1:
                    t = add(t, w)
            c.append(tuple(x / float(k) for x in t))
    return tuple(hull(*[q[i] for q in c]) for i in range(4))


def check_C2_same():
    C = [None] * MM
    for j in range(G0, MM):
        X = I(j / MM, (j + 1) / MM)
        C[j] = (X,) + Fjet(X, j >= GT)
    need((lam * I(1 + G0 / MM).sq() - 2).b <= 0, "small eta is trivial")
    n = 0
    for k in range(G0, MM):
        S = Z4
        Xk, Fk, dk = C[k]
        for i in range(k, G0 - 1, -1):
            Xi, Fi, di = C[i]
            rhs = lam * (Xi + Xk).sq() - 2
            if rhs.b <= 0:
                break
            n += 1
            ok = False
            if (i < GT) == (k < GT):
                if i < k - 1:
                    S = add(S, C[i + 1][2])
                m = di if i == k else mean(S, k - i - 1, (di, dk))
                ok = nsq(m).a >= rhs.b
            if not ok:
                g = Xk - Xi
                ok = g.a >= 0 and (nsq(sub(Fk, Fi)) - rhs * g.sq()).a >= 0
            need(ok, "C2 same sign cell")
    return n


def val(X, center):
    P, V = Pjet(X, center)[0], Vjet(X, center)[0]
    a, b = kap(KP, X)[0], kap(KM, X)[0]
    if P.a < 0 or V.a < 0:
        return None
    return (P / (1 + a.sq())).rt(), (V / (1 + b.sq())).rt(), a, b


def product(X, Y, vx, vy):
    if vx is None or vy is None:
        return False
    p, v, a, b = vx
    p2, v2, a2, b2 = vy
    A = lam - p * v2 * (1 + a * b2)
    B = lam - v * p2 * (1 + b * a2)
    if A.a > 0 and B.a > 0 and (A * B).a >= 1:
        return True
    return (A * X.sq() + B * Y.sq() - 2 * (X * Y)).a >= 0


def check_C2_opposite():
    us = [0.0, 2e-5]
    while us[-1] < 0.35:
        us.append(us[-1] * (1.03 if us[-1] < 0.01 else 1.01))
    pts = [1.0 - u for u in us if 1.0 - u > TAU] + [TAU]
    S = Z4
    M, Cx = [], []
    for j in range(len(pts) - 1):
        X = I(pts[j + 1], pts[j])
        d = Fjet(X, True)[1]
        L = I(pts[j]) - I(pts[j + 1])
        S2 = tuple(a + L * b for a, b in zip(S, d))
        if j == 0:
            m = d
        else:
            hi = tuple(a / (1 - I(pts[j + 1])) for a in S2)
            lo = tuple(a / (1 - I(pts[j])) for a in S)
            m = tuple(hull(a, b) for a, b in zip(lo, hi))
        M.append(m)
        Cx.append(X)
        S = S2
    vals = [val(X, True) for X in Cx]
    Q = [nsq(m) - lam * (1 + x).sq() + 2 for m, x in zip(M, Cx)]
    n = 0
    for i in range(len(M)):
        A = M[i]
        B = (A[2], A[3], A[0], A[1])
        for k in range(i, len(M)):
            n += 1
            C = M[k]
            q12 = -(B[0] * C[0] + B[1] * C[1] + B[2] * C[2] + B[3] * C[3]) - 2
            ok = Q[i].a > 0 and Q[k].a > 0 and (q12.a >= 0 or (Q[i] * Q[k] - I(q12.a).sq()).a >= 0)
            need(ok or product(Cx[k], Cx[i], vals[k], vals[i]), "C2 opposite sign cell")
    far = 0
    st = [(I(0.0, 1.0), I(0.0, TAU))]
    while st:
        X, Y = st.pop()
        far += 1
        if X.b < Y.a:
            continue
        cx, cy = pick(X), pick(Y)
        if cx is not None and cy is not None and product(X, Y, val(X, cx), val(Y, cy)):
            continue
        wx, wy = X.b - X.a, Y.b - Y.a
        need(max(wx, wy) > 1e-4, "C2 opposite sign, far region")
        if X.a < TAU < X.b:
            st += [(I(X.a, TAU), Y), (I(TAU, X.b), Y)]
        elif wx >= wy:
            m = (X.a + X.b) / 2
            st += [(I(X.a, m), Y), (I(m, X.b), Y)]
        else:
            m = (Y.a + Y.b) / 2
            st += [(X, I(Y.a, m)), (X, I(m, Y.b))]
    return n, far


# ------------------------------------------------- section 3: exact witnesses
def matmul(A, B):
    BT = list(zip(*B))
    return [[sum(x * y for x, y in zip(r, c)) for c in BT] for r in A]


def tr(A):
    return [list(r) for r in zip(*A)]


def witness(x):
    """two explicit rational matrices, moduli verified by squaring; returns ratio^2"""
    k = len(x)
    n = k + 1
    U = [[Fr(x[i]) if j == i else Fr(0) for j in range(k)] for i in range(n)]
    V = [[Fr(x[k - 1 - j]) if i == j + 1 else Fr(0) for j in range(k)] for i in range(n)]
    tot = [[Fr(0)] * n for _ in range(n)]
    dsum = [[Fr(0)] * n for _ in range(n)]
    for s in (1, -1):
        E = [[Fr((i == j) + s * (i + j == k - 1), 2) for j in range(k)] for i in range(k)]
        need(matmul(E, E) == E and tr(E) == E, "projection")
        A = matmul(matmul(U, E), tr(V))
        L = matmul(matmul(U, E), tr(U))  # psd by construction
        R = matmul(matmul(V, E), tr(V))
        need(matmul(L, L) == matmul(A, tr(A)), "|A*|")
        need(matmul(R, R) == matmul(tr(A), A), "|A|")
        tot = [[a + b for a, b in zip(r, q)] for r, q in zip(tot, A)]
        dsum = [[a + b + c for a, b, c in zip(r, q, w)] for r, q, w in zip(dsum, L, R)]
    t = [Fr(x[i] * x[k - 1 - i]) for i in range(k)]
    need(tot == [[t[i] if j == i + 1 else Fr(0) for j in range(n)] for i in range(n)], "weighted shift")
    # |T*| = diag(t,0), |T| = diag(0,t)
    num = sum(((t[i] if i < k else 0) + (t[i - 1] if i else 0)) ** 2 for i in range(n))
    return num / sum(v * v for r in dsum for v in r)


def rsqrt(q, digits):
    """floor of sqrt(q) to the given number of digits, as string"""
    s = isqrt(q.numerator * 10 ** (2 * digits) // q.denominator)
    t = str(s).rjust(digits + 1, "0")
    return t[:-digits] + "." + t[-digits:]


def main():
    print("MI-09 verifier (exact rationals and outward rounded intervals)")
    # Section 3
    w4 = witness([5, 8, 3])
    w6 = witness([10, 33, 51, 20, 3])
    w8 = witness([5633, 39813, 131292, 202340, 79608, 12025, 796])
    need(w4 == Fr(3233, 2977), "n=4 witness")
    need(w6 == Fr(11111121, 10221605), "n=6 witness")
    need(w8 > Fr("1.08702515774"), "n=8 witness")
    need(w8 > Fr("1.0426049864353") ** 2 and Fr("1.0426049864406") ** 2 > LHI, "n>=8 bracket")
    print("[3] m=2 witnesses: n=4", w4, " n=6", w6, " n=8 ratio^2 >", "1.08702515774")

    # Section 4
    zf = build_Z(LAM)
    print("[4] Bellman class is invariant, contraction < 1/5, cells", N)
    top = bell(zf, I(1.0), LAM)
    need(0.6063 < top[0].a and top[0].b < 0.6064, "rho*(1)")
    need(0.0812 < top[2].a and top[2].b < 0.0813, "Z'(1)")
    need(Fr(LAM.a) < LLO < LHI < Fr(LAM.b), "bracket inside LAM")
    a, b = Z_at_one(LLO, zf), Z_at_one(LHI, zf)
    need(a.a > LLO - 1, "Z(1) > lam-1 at lower end")
    need(b.b < LHI - 1, "Z(1) < lam-1 at upper end")
    need(w8 < LLO, "finite witness below lambda*")
    print("[4] lambda* in (1.087025157750600980408103297244641849564746,")
    print("               1.087025157750600980408103297244641849564747)")
    lo, hi = rsqrt(LLO, 38), rsqrt(LHI, 38)
    need(lo == hi, "digits of sqrt")
    print("[4] sqrt(lambda*) =", lo, "...")
    need(LHI < Fr(419, 400) ** 2, "improves 419/400")

    # Section 5
    setup(zf)
    print("[5] C1 boxes (contact a, contact b, a, b, c):", *check_C1())
    print("[5] C2 same-sign cell pairs:", check_C2_same())
    print("[5] C2 opposite-sign cell pairs, far boxes:", *check_C2_opposite())

    # Section 6 and 7: small exact facts behind the all-p statements
    # four-vertex path 1/7,1,1/7: N=(1,8,8,1)/7, coefficient (1/8) sum t log^2(N'/N)/sum t
    t = [Fr(1, 7), Fr(1), Fr(1, 7)]
    Nv = [t[0], t[0] + t[1], t[1] + t[2], t[2]]
    need([Nv[1] / Nv[0], Nv[2] / Nv[1], Nv[3] / Nv[2]] == [8, 1, Fr(1, 8)], "vertex ratios")
    need((t[0] + t[2]) / sum(t) * Fr(9, 8) == Fr(1, 4), "coefficient (log 2)^2/4")
    # three-vertex path in Theorem C at p=2 gives 3/(2 sqrt 2): (L_2^2)^2 = 9/8
    # L_2^2 = 2^{-1/2}+2^{-3/2} = 2^{-1/2}(3/2)
    need((Fr(3, 2) ** 2) * Fr(1, 2) == Fr(9, 8), "L_2")
    # comparison with earlier integer-exponent bounds: c_4 <= 2^{3/8} < 1.320219, c_5 <= 2^{2/5} < 1.385484
    need(Fr("1.2969") ** 8 > 8 and Fr("1.2969") < Fr("1.320219"), "p=4")
    need(Fr("1.3196") ** 5 > 4 and Fr("1.3196") < Fr("1.385484"), "p=5")
    print("[6,7] all-p side facts verified")
    print("ALL CHECKS PASSED:", COUNT)


if __name__ == "__main__":
    main()
