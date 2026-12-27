#!/usr/bin/env python3
"""Exact checker for PROOF.md: the sharp Kreiss matrix theorem in every dimension.

Standard library only. Run:  python3 -I -B verify.py

What "exact" means here. Every accepted comparison is between rationals
(fractions.Fraction) or Gaussian rationals. Square roots, pi and e enter only
through rational enclosures that are computed and justified in this file.
Floating point is used in one place, to propose sample points and scalings; it
never accepts anything.

What is a proof and what is a test.
  PROOF  symbolic identities (sections 2, 4, 6, 7, 9), because they are verified
         as polynomial identities, and the polynomial inequalities used for all n.
  TEST   everything evaluated on explicit functions, matrices or finite ranges.
         These cannot replace the arguments in PROOF.md; they try to break them.
The proof in PROOF.md does not depend on this program.
"""

import cmath
import math
import random
import sys
import time
from fractions import Fraction as F
from math import comb, factorial, isqrt


class Failure(Exception):
    """Raised by need(); works under python -O, unlike assert."""


def need(condition, message):
    if not condition:
        raise Failure(message)


RESULTS = []


def section(title, kind, function):
    start = time.time()
    count = function()
    RESULTS.append(kind)
    print("ok  %-5s %-66s %7d items %6.2fs" % (kind, title, count, time.time() - start), flush=True)


# ----------------------------------------------------------------------------
# Constants: C*(n), and rational enclosures of e, pi and square roots
# ----------------------------------------------------------------------------

def cstar(n):
    return F(1) if n == 1 else F(n**n, (n - 1)**(n - 1))


def e_enclosure(terms=30):
    low = sum(F(1, factorial(i)) for i in range(terms + 1))
    return low, low + F(1, factorial(terms) * terms)


def arctan_inverse(m, terms):
    """Enclosure of arctan(1/m) by the alternating series, m >= 2."""
    s = F(0)
    bounds = []
    for i in range(terms):
        s += F((-1)**i, (2 * i + 1) * m**(2 * i + 1))
        bounds.append(s)
    return min(bounds[-1], bounds[-2]), max(bounds[-1], bounds[-2])


def pi_enclosure():
    """Machin: pi/4 = 4 arctan(1/5) - arctan(1/239)."""
    a, b = arctan_inverse(5, 30)
    c, d = arctan_inverse(239, 10)
    return 4 * (4 * a - d), 4 * (4 * b - c)


def arctan_enclosure(t):
    """Enclosure of arctan(t) for rational t > 0, by argument reduction."""
    if t > 1:
        low, high = arctan_enclosure(1 / t)
        return PI_LO / 2 - high, PI_HI / 2 - low
    low = high = F(0)
    while t > F(1, 2):
        a, b = arctan_inverse(2, 60)
        low, high = low + a, high + b
        t = (t - F(1, 2)) / (1 + t / 2)
    if t < 0:
        a, b = arctan_enclosure(-t)
        return low - b, high - a
    if t == 0:
        return low, high
    total, bounds = F(0), []
    for i in range(60):
        total += F((-1)**i, 2 * i + 1) * t**(2 * i + 1)
        bounds.append(total)
    return low + min(bounds[-2:]), high + max(bounds[-2:])


E_LO, E_HI = e_enclosure()
PI_LO, PI_HI = pi_enclosure()
ROOT_SCALE = 10**15


def sqrt_lo(q):
    return F(isqrt(q.numerator * ROOT_SCALE**2 // q.denominator), ROOT_SCALE)


def sqrt_hi(q):
    return F(isqrt(q.numerator * ROOT_SCALE**2 // q.denominator) + 1, ROOT_SCALE)


# ----------------------------------------------------------------------------
# Sparse polynomials over Q, for symbolic identities
# ----------------------------------------------------------------------------

class Poly:
    """Polynomial over Q in named commuting variables."""

    __slots__ = ("terms",)

    def __init__(self, terms=None):
        self.terms = {k: v for k, v in (terms or {}).items() if v}

    @staticmethod
    def var(name):
        return Poly({((name, 1),): F(1)})

    @staticmethod
    def lift(value):
        return value if isinstance(value, Poly) else Poly({(): F(value)})

    def __add__(self, other):
        other = Poly.lift(other)
        out = dict(self.terms)
        for k, v in other.terms.items():
            out[k] = out.get(k, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + (-Poly.lift(other))

    def __rsub__(self, other):
        return Poly.lift(other) - self

    def __mul__(self, other):
        other = Poly.lift(other)
        out = {}
        for k1, v1 in self.terms.items():
            for k2, v2 in other.terms.items():
                powers = dict(k1)
                for name, exponent in k2:
                    powers[name] = powers.get(name, 0) + exponent
                key = tuple(sorted(powers.items()))
                out[key] = out.get(key, 0) + v1 * v2
        return Poly(out)

    __rmul__ = __mul__

    def on_circle(self, u, v):
        """Reduce modulo u^2 + v^2 = 1 by eliminating even powers of v."""
        result = self
        while True:
            out = Poly()
            changed = False
            for key, coefficient in result.terms.items():
                powers = dict(key)
                exponent = powers.get(v, 0)
                if exponent >= 2:
                    changed = True
                    powers[v] = exponent - 2
                    base = Poly({tuple(sorted((k, e) for k, e in powers.items() if e)): coefficient})
                    out = out + base * (1 - Poly.var(u) * Poly.var(u))
                else:
                    out = out + Poly({key: coefficient})
            result = out
            if not changed:
                return result

    def is_zero(self):
        return not self.terms


class Cx:
    """Complex number with real and imaginary part in any commutative ring."""

    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re, self.im = re, im

    @staticmethod
    def lift(value):
        return value if isinstance(value, Cx) else Cx(value, 0)

    def __add__(self, other):
        other = Cx.lift(other)
        return Cx(self.re + other.re, self.im + other.im)

    __radd__ = __add__

    def __neg__(self):
        return Cx(-self.re, -self.im)

    def __sub__(self, other):
        return self + (-Cx.lift(other))

    def __rsub__(self, other):
        return Cx.lift(other) - self

    def __mul__(self, other):
        other = Cx.lift(other)
        return Cx(self.re * other.re - self.im * other.im, self.re * other.im + self.im * other.re)

    __rmul__ = __mul__

    def conj(self):
        return Cx(self.re, -self.im)

    def abs2(self):
        return self.re * self.re + self.im * self.im

    def inverse(self):
        n = self.abs2()
        return Cx(self.re / n, -self.im / n)

    def __truediv__(self, other):
        return self * Cx.lift(other).inverse()

    def __eq__(self, other):
        other = Cx.lift(other)
        return self.re == other.re and self.im == other.im

    __hash__ = None


def gauss(x, y=0):
    return Cx(F(x), F(y))


def symbolic(name):
    return Cx(Poly.var(name + "1"), Poly.var(name + "2"))


# ----------------------------------------------------------------------------
# Univariate polynomials with Gaussian rational coefficients, low degree first
# ----------------------------------------------------------------------------

ZERO, ONE, I = gauss(0), gauss(1), gauss(0, 1)


def trim(p):
    p = list(p)
    while p and p[-1] == ZERO:
        p.pop()
    return p


def degree(p):
    return len(trim(p)) - 1


def padd(p, q):
    return [(p[i] if i < len(p) else ZERO) + (q[i] if i < len(q) else ZERO)
            for i in range(max(len(p), len(q)))]


def pmul(p, q):
    if not p or not q:
        return []
    out = [ZERO] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] = out[i + j] + a * b
    return out


def pscale(p, c):
    return [a * c for a in p]


def peval(p, w):
    value = ZERO
    for a in reversed(p):
        value = value * w + a
    return value


def pderiv(p):
    """D = w d/dw."""
    return [a * j for j, a in enumerate(p)]


def from_roots(roots):
    p = [ONE]
    for r in roots:
        p = pmul(p, [-r, ONE])
    return p


def series(p, q, count):
    """First Taylor coefficients of p/q at 0; q(0) != 0."""
    inverse = q[0].inverse()
    out = []
    for j in range(count):
        value = p[j] if j < len(p) else ZERO
        for i in range(1, min(j, len(q) - 1) + 1):
            value = value - q[i] * out[j - i]
        out.append(value * inverse)
    return out


def all_zeros_inside(p):
    """Schur-Cohn: are all zeros of p in the open unit disc?"""
    p = trim(p)
    while len(p) > 1:
        lead, last = p[-1], p[0]
        if not last.abs2() < lead.abs2():
            return False
        star = [c.conj() for c in reversed(p)]
        reduced = [lead.conj() * a - last * b for a, b in zip(p, star)]
        need(reduced[0] == ZERO, "Schur-Cohn step")
        p = reduced[1:]
    return True


def zero_free_on_closed_disc(p):
    """All zeros of p outside the closed disc, via the reversed polynomial."""
    return p[0].abs2() > 0 and all_zeros_inside([c.conj() for c in reversed(trim(p))])


def circle_point(t):
    """Rational point w = (1 + i t)/(1 - i t) of the unit circle."""
    t = F(t)
    return Cx((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))


# ----------------------------------------------------------------------------
# Certified sup norm on the circle by Sturm's theorem
# ----------------------------------------------------------------------------

def real_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def real_remainder(a, b):
    a = list(a)
    while len(a) >= len(b) and a:
        c = a[-1] / b[-1]
        shift = len(a) - len(b)
        for i, x in enumerate(b):
            a[shift + i] -= c * x
        a = real_trim(a[:-1])
    return a


def positive_on_line(p):
    """Is the real polynomial p positive on all of R? (Sturm, exact)"""
    p = real_trim(p)
    if not p:
        return False
    if len(p) == 1:
        return p[0] > 0
    if len(p) % 2 == 0 or p[-1] <= 0 or p[0] <= 0:
        return False
    chain = [p, real_trim([j * a for j, a in enumerate(p)][1:])]
    while len(chain[-1]) > 1:
        r = real_remainder(chain[-2], chain[-1])
        if not r:
            break
        size = abs(r[-1])
        chain.append([-a / size for a in r])

    def changes(signs):
        signs = [s for s in signs if s]
        return sum(1 for a, b in zip(signs, signs[1:]) if a != b)

    right = changes([1 if q[-1] > 0 else -1 for q in chain])
    left = changes([(1 if q[-1] > 0 else -1) * (-1)**(len(q) - 1) for q in chain])
    return left == right


def modulus_squared_on_line(p, n):
    """|p(w)|^2 (1+t^2)^n as a real polynomial in t, for w = (1+it)/(1-it)."""
    plus, minus = [ONE, I], [ONE, -I]
    powers_plus, powers_minus = [[ONE]], [[ONE]]
    for _ in range(n):
        powers_plus.append(pmul(powers_plus[-1], plus))
        powers_minus.append(pmul(powers_minus[-1], minus))
    total = []
    for j, a in enumerate(p):
        total = padd(total, pscale(pmul(powers_plus[j], powers_minus[n - j]), a))
    square = pmul(total, [c.conj() for c in total])
    need(all(c.im == 0 for c in square), "|p|^2 is real on the line")
    return [c.re for c in square]


def dominated(p, q, n):
    """Certify |p| < |q| on the whole unit circle, deg p, deg q <= n."""
    a, b = modulus_squared_on_line(q, n), modulus_squared_on_line(p, n)
    size = max(len(a), len(b))
    a += [F(0)] * (size - len(a))
    b += [F(0)] * (size - len(b))
    minus_one = gauss(-1)
    return (peval(q, minus_one).abs2() > peval(p, minus_one).abs2()
            and positive_on_line([x - y for x, y in zip(a, b)]))


def float_sup(p, q):
    """Heuristic sup of |p/q| on the circle and a maximising angle (proposal only)."""
    a = [complex(float(c.re), float(c.im)) for c in p]
    b = [complex(float(c.re), float(c.im)) for c in q]

    def value(theta):
        w = cmath.exp(1j * theta)
        x = y = 0j
        for c in reversed(a):
            x = x * w + c
        for c in reversed(b):
            y = y * w + c
        return abs(x / y)

    size = 720
    best = max(range(size), key=lambda j: value(2 * math.pi * j / size))
    lo, hi = 2 * math.pi * (best - 1) / size, 2 * math.pi * (best + 1) / size
    for _ in range(80):
        m1, m2 = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if value(m1) < value(m2):
            lo = m1
        else:
            hi = m2
    return value((lo + hi) / 2), (lo + hi) / 2


# ----------------------------------------------------------------------------
# Section 2: the constants
# ----------------------------------------------------------------------------

def lambda_star(n, big_n):
    return F(2 * n - 1, 2) - F(2 * big_n - 1, 2) * cstar(n) / cstar(big_n)


def n_zero(n):
    return F(11, 4) * (n - 1) * (2 * n - 1) - n + 1


def check_constants():
    items = 0
    need(E_LO < E_HI < E_LO + F(1, 10**30), "e enclosure")
    need(PI_LO < PI_HI < PI_LO + F(1, 10**12) and F(314, 100) < PI_LO and PI_HI < F(22, 7), "pi enclosure")
    for n in range(1, 160):
        need(cstar(n) < cstar(n + 1), "C* increasing")
        if n >= 2:
            need(cstar(n) > E_HI * (n - 1), "C*(n) > e(n-1)")
            need(cstar(n) < E_LO * F(2 * n - 1, 2), "C*(n) < e(n-1/2)")
        items += 3
    # Power series identity behind Lemma 5(b), coefficient by coefficient.
    size = 60
    log_plus = [F(0)] + [F((-1)**(j + 1), j) for j in range(1, size)]
    log_minus = [F(0)] + [F(-1, j) for j in range(1, size)]
    for j in range(size):
        left = log_plus[j] - log_minus[j]
        if j:
            left += log_plus[j - 1] + log_minus[j - 1]
        right = F(2) if j == 1 else F(0)
        if j >= 3 and j % 2:
            i = (j - 1) // 2
            right = -F(1, i * (2 * i + 1))
        need(left == right, "log F series")
        items += 1
    need(F(1, 3) + F(1, 5) * F(1, 9) / (1 - F(1, 9)) == F(43, 120) and F(43, 480) < F(1, 11), "constant 1/11")
    # Lemma 5(d) on a finite range.
    for n in range(2, 13):
        yn = F(1, 2 * n - 1)
        for big_n in list(range(n + 1, 700, 1 if n < 5 else 3)) + [1000]:
            y = F(1, 2 * big_n - 1)
            value = lambda_star(n, big_n)
            need(0 < value < (yn * yn - y * y) / (11 * yn) < yn / 11, "Lemma 5(d)")
            items += 1
    return items


# ----------------------------------------------------------------------------
# Sections 4, 6, 7: symbolic identities
# ----------------------------------------------------------------------------

def check_identities():
    items = 0

    def zero(p, name, circle=()):
        nonlocal items
        p = Poly.lift(p)
        for u, v in circle:
            p = p.on_circle(u, v)
        need(p.is_zero(), "identity " + name)
        items += 1

    w, r, g, x, zeta, z = (symbolic(s) for s in ("w", "r", "g", "x", "s", "z"))
    a, b, d, tau = (Poly.var(s) for s in ("a", "b", "d", "tau"))
    half = F(1, 2)
    # (4.1): 2 Re(w/(w-r)) = 1 - (|r|^2-1)/|w-r|^2 on |w| = 1.
    zero((w * (w - r).conj()).re * 2 - ((w - r).abs2() + 1 - r.abs2()), "(4.1)", [("w1", "w2")])
    # The Poisson kernel at 1/conj(r) = r/|r|^2 is (|r|^2-1)/|w-r|^2.
    s = r.abs2()
    zero(s * (w - r).abs2() - (w * s - r).abs2(), "reflected Poisson kernel", [("w1", "w2")])
    # Pencil expansion in Lemma 6, |zeta| = 1.
    one_plus = zeta * g + 1
    zero(b * one_plus.abs2() - 2 * (zeta * x * one_plus.conj()).re
         - (b * (1 + g.abs2()) + 2 * (zeta * (g * b - x)).re - 2 * (g.conj() * x).re),
         "pencil expansion", [("s1", "s2")])
    # |X|^2 = |X-bg|^2 + 2b Re(conj(g)X) - b^2|g|^2.
    q = (g.conj() * x).re
    zero(x.abs2() - (x - g * b).abs2() - 2 * b * q + b * b * g.abs2(), "polarisation")
    # Squared ellipse inequality gives (4.4) and (4.5); d stands for the modulus.
    zero((b * b - 2 * b * d + x.abs2()) - (x - g * b).abs2() - 2 * b * (half * b * (1 - g.abs2()) + q - d), "(4.4)")
    zero((b * b - 2 * b * d + (x - g * b).abs2()) - x.abs2() - 2 * b * (half * b * (1 + g.abs2()) - q - d), "(4.5)")
    # Section 6: X = g (mu + i tau), mu = (a+b)/2.
    mu = half * (a + b)
    xx = g * Cx(mu, tau)
    zero((g.conj() * xx).re - mu * g.abs2(), "(6.1)")
    zero(half * b * (1 - g.abs2()) + mu * g.abs2() - half * (b + a * g.abs2()), "(6.2) first")
    zero(half * b * (1 + g.abs2()) - mu * g.abs2() - half * (b - a * g.abs2()), "(6.2) second")
    zero((xx - g * a).abs2() - (xx - g * b).abs2(), "(6.3) equidistance")
    # Lemma 9.
    zero(mu - (half * (b - a * z.abs2()) + a * z.re) - half * a * (1 - z).abs2(), "Lemma 9 first bound")
    zero(mu - half * (b + a * z.abs2()) - half * a * (1 - z.abs2()), "Lemma 9 second bound")
    zero(half * ((1 - z).abs2() + 1 - z.abs2()) - (1 - z.re), "Lemma 9 mean")
    # Schur step used to build certified examples: |A+conj(c)B|^2-|cA+B|^2 = (1-|c|^2)(|A|^2-|B|^2).
    zero((w + x.conj() * r).abs2() - (x * w + r).abs2() - (1 - x.abs2()) * (w.abs2() - r.abs2()), "Schur step")
    # Harmonic measure antiderivative, t = tan(theta/2), rho = |p|.
    rho, t = Poly.var("rho"), Poly.var("t")
    zero((1 + t * t) * (1 + rho * rho) - 2 * rho * (1 - t * t)
         - ((1 - rho) * (1 - rho) + (1 + rho) * (1 + rho) * t * t), "harmonic measure")
    # Final comparison.
    n, m = Poly.var("n"), Poly.var("m")
    zero((2 * m - 1) * (2 * m - 1) - (2 * n - 1) * (2 * n - 1) - 4 * (m - n) * (m + n - 1), "difference of squares")
    zero(4 * (F(11, 4) * (n - 1) * (2 * n - 1) - n + 1) - (22 * n * n - 37 * n + 15), "N0")
    # (7.2) on monomials: Z - nu z = (j-k) z for g = w^j.
    for j in range(12):
        for k in range(12):
            need(F(2 * j + 1, 2) - F(2 * k + 1, 2) == j - k, "(7.2)")
            items += 1
    return items


# ----------------------------------------------------------------------------
# Sections 4 to 8 on certified functions
# ----------------------------------------------------------------------------

UNITS = [ONE, -ONE, I, -I] + [Cx(F(p, c) * sx, F(q, c) * sy)
                             for p, q, c in ((3, 4, 5), (4, 3, 5), (5, 12, 13), (12, 5, 13), (8, 15, 17),
                                             (15, 8, 17), (20, 21, 29), (21, 20, 29))
                             for sx in (1, -1) for sy in (1, -1)]


def sum_of_roots_at_most(a2, b2, bound):
    """sqrt(a2) + sqrt(b2) <= bound, exactly."""
    if bound < 0:
        return False
    rest = bound * bound - a2 - b2
    return rest >= 0 and 4 * a2 * b2 <= rest * rest


def pointwise(p, q, n, m, w, zeros=None):
    """Check Lemmas 6 and 7 and (5.1) at one circle point; return local data."""
    pw, qw = peval(p, w), peval(q, w)
    g = pw / qw
    log_q = peval(pderiv(q), w) / qw
    dg = peval(pderiv(p), w) / qw - g * log_q
    b = n - 2 * log_q.re
    r2 = g.abs2()
    need(r2 <= 1 and b > 0, "normalisation at a sample point")
    need(sum_of_roots_at_most(dg.abs2(), (dg - g * b).abs2(), b), "Lemma 6")
    x = dg + g * F(n - m, 2)
    need(sum_of_roots_at_most(x.abs2(), (x - g * b).abs2(), b), "Lemma 7")
    q0 = (g.conj() * x).re
    for value, bound in ((x.abs2(), b * (1 - r2) / 2 + q0), ((x - g * b).abs2(), b * (1 + r2) / 2 - q0)):
        need(bound >= 0 and value <= bound * bound, "(4.4) or (4.5)")
    if zeros is not None:
        inside = sum(((1 - c.abs2()) / (w - c).abs2() for c in zeros if c.abs2() < 1), F(0))
        bound = b / 2 + r2 * inside / 2
        need(x.abs2() <= bound * bound, "(5.1)")
    return g, x, b


TIGHT = {"loss": F(0), "coefficient": F(0)}


def loss(p, q, n, g, x, b, w, powers):
    """Check Lemma 9 at one circle point, all n-1 zeros of p in the disc."""
    a = 2 * (peval(pderiv(p), w) / peval(p, w)).re - (n - 1)
    need(a >= 0, "a >= 0")
    mu = (a + b) / 2
    need((g.conj() * x).re == mu * g.abs2(), "(6.1) at a point")
    items = 0
    for k in powers:
        back = ONE
        for _ in range(k):
            back = back * w.conj()
        for unit in UNITS[:12]:
            z, big_z = g * back * unit, x * back * unit
            slack = mu - big_z.re
            v = max((1 - z).abs2(), 1 - z.re)
            need(slack >= a * v / 2, "Lemma 9")
            if slack > 0:
                TIGHT["loss"] = max(TIGHT["loss"], a * v / 2 / slack)
            items += 1
    return items


def schur_function(n, rng):
    """Random g = p/q, |g| <= 1 by construction, deg p <= n-1, deg q <= n.

    Each step (p, q) -> (c(1-conj(s)w)q + (w-s)p, (1-conj(s)w)q + conj(c)(w-s)p)
    preserves |p| <= |q| on the circle (identity "Schur step") and keeps q zero
    free on the closed disc. The last c is chosen to cancel the top coefficient.
    """
    while True:
        p, q = [gauss(F(rng.randint(-9, 9), 13), F(rng.randint(-9, 9), 13))], [ONE]
        for step in range(n):
            s = rng.choice(UNITS) * F(rng.randint(1, 9), 11)
            factor, blaschke = [ONE, -s.conj()], [-s, ONE]
            if step < n - 1:
                c = rng.choice(UNITS) * F(rng.randint(0, 9), 11)
            else:
                top_p = p[n - 1] if len(p) > n - 1 else ZERO
                top_q = q[n - 1] if len(q) > n - 1 else ZERO
                if top_q == ZERO:
                    break
                c = top_p / (s.conj() * top_q)
                if not c.abs2() < 1:
                    break
            big, small = pmul(factor, q), pmul(blaschke, p)
            p, q = padd(pscale(big, c), small), padd(big, pscale(small, c.conj()))
        else:
            p, q = trim(p), trim(q)
            if len(p) <= n and len(q) <= n + 1 and p:
                return p, q


def check_schur_family():
    rng = random.Random(20261227)
    items = refined = 0
    for n in (2, 3, 4):
        for _ in range(40):
            p, q = schur_function(n, rng)
            need(degree(p) <= n - 1 and degree(q) <= n and zero_free_on_closed_disc(q), "hypotheses")
            inside = degree(p) == n - 1 and all_zeros_inside(p)
            for t in (F(rng.randint(-60, 60), 17), F(rng.randint(-9, 9), 7), F(rng.randint(-900, 900), 31)):
                w = circle_point(t)
                g, x, b = pointwise(p, q, n, n - 1, w)
                items += 1
                if inside:
                    refined += loss(p, q, n, g, x, b, w, (n, n + 1, 2 * n))
            items += coefficients(p, q, n, n - 1 if inside else None, 14)
    need(refined > 300, "enough refined samples")
    return items + refined


def coefficients(p, q, n, inside, top):
    """(5.2) and the conclusion of Proposition 4 for the Taylor coefficients of p/q."""
    bound = F(n + (n - 1 if inside is None else inside), 2)
    taylor = series(p, q, top + 1)
    for k, value in enumerate(taylor):
        need(F(2 * k + 1, 2)**2 * value.abs2() <= bound * bound, "(5.2)")
        if k >= n:
            need(value.abs2() * cstar(k + 1)**2 < cstar(n)**2, "Proposition 4")
    return len(taylor)


def explicit_function(n, m, rng, mode):
    """g = p/q with known zeros and poles, sup norm certified by Sturm's theorem.

    The scale is at most a factor 1 + 2e-6 above the true sup, so |g| really gets
    close to 1 and the tests are close to extremal ones.
    """
    poles = [rng.choice(UNITS) * (1 + F(rng.randint(2, 40), rng.choice((10, 100)))) for _ in range(rng.randint(0, n))]
    if mode == "inside":
        zeros = [rng.choice(UNITS) * F(rng.randint(0, 9), 10) for _ in range(m)]
    elif mode == "reflected":
        zeros = [c / c.abs2() * F(rng.randint(8, 10), 10) for c in poles][:m]
        zeros += [rng.choice(UNITS) * F(rng.randint(0, 3), 10) for _ in range(m - len(zeros))]
    else:
        zeros = [rng.choice(UNITS) * F(rng.randint(0, 25), 10) for _ in range(rng.randint(0, m))]
    p, q = from_roots(zeros), from_roots(poles)
    sup, angle = float_sup(p, q)
    scale = F(math.ceil(sup * (1 + 1e-6) * 10**9), 10**9)
    p = pscale(p, 1 / scale)
    need(dominated(p, q, n), "Sturm certificate for |p| < |q|")
    return p, q, zeros, angle


def check_explicit_family():
    rng = random.Random(314159)
    items = 0
    for n in (1, 2, 3, 4):
        for m in range(n + 1):
            for mode in ("inside", "reflected", "reflected", "any") * 6:
                p, q, zeros, angle = explicit_function(n, m, rng, mode)
                need(zero_free_on_closed_disc(q), "poles outside")
                # Points near the maximiser of |g| and elsewhere.
                points = []
                for shift in (0.0, 0.002, -0.01, 0.05, 0.4, 1.3, 2.6):
                    theta = math.remainder(angle + shift, 2 * math.pi)
                    if abs(abs(theta) - math.pi) > 1e-3:
                        points.append(F(round(math.tan(theta / 2) * 1000), 1000))
                inside = [c for c in zeros if c.abs2() < 1]
                refined = m == n - 1 and len(inside) == n - 1
                for t in points:
                    w = circle_point(t)
                    g, x, b = pointwise(p, q, n, m, w, zeros)
                    items += 1
                    if refined and n >= 2:
                        items += loss(p, q, n, g, x, b, w, (n, n + 2))
                # Theorem 3 through Fourier coefficients of X: (k+(n-m)/2)|g_k| <= (n+nu0)/2.
                taylor = series(p, q, 13)
                for k, value in enumerate(taylor):
                    need((k + F(n - m, 2))**2 * value.abs2() <= F(n + len(inside), 2)**2, "Theorem 3 coefficient form")
                    items += 1
                if refined and n >= 2:
                    items += check_lemma_10(taylor, n, inside)
    return items


# (n, N, numerator, denominator), coefficients times 10^4, low degree first. Found
# by numerical maximisation of the coefficient of w^(N-1); accepted only through
# the exact certificate below.
NEAR_EXTREMAL = (
    (2, 3, (-3345, 7458), (10000, -7433, 2241)),
    (2, 6, (-2860, 3981), (10000, -14055, 5386)),
    (3, 4, (2906, -6196, 8857), (10000, -8389, 4873, -918)),
    (3, 7, (3288, -7831, 5793), (10000, -18650, 13271, -3372)),
    (4, 5, (-2121, 4899, -7395, 9209), (10000, -8962, 6644, -3436, 630)),
    (5, 6, (2205, -4831, 7291, -9199, 9997), (10000, -9206, 7299, -4839, 2210, -2)),
)


def check_near_extremal():
    items = 0
    for n, big_n, top, bottom in NEAR_EXTREMAL:
        p, q = [gauss(F(c, 10**4)) for c in top], [gauss(F(c, 10**4)) for c in bottom]
        sup, angle = float_sup(p, q)
        p = pscale(p, 1 / F(math.ceil(sup * (1 + 1e-7) * 10**10), 10**10))
        need(dominated(p, q, n) and zero_free_on_closed_disc(q), "certificate for a near extremal function")
        need(degree(p) == n - 1 and all_zeros_inside(p), "zeros inside")
        items += coefficients(p, q, n, n - 1, 24)
        value = series(p, q, big_n)[big_n - 1]
        ratio = sqrt_lo(value.abs2()) * cstar(big_n) / cstar(n)
        TIGHT["coefficient"] = max(TIGHT["coefficient"], ratio)
        for j in range(24):
            w = circle_point(F(round(math.tan((angle + 0.26 * j) / 2) * 1000), 1000))
            g, x, b = pointwise(p, q, n, n - 1, w)
            items += loss(p, q, n, g, x, b, w, (n, big_n - 1, big_n))
    return items


def check_lemma_10(taylor, n, zeros):
    """Consequences of (7.1) and Lemma 10 with |p_j| rational."""
    items = 0
    radii = []
    for c in zeros:
        root = F(isqrt(c.abs2().numerator), isqrt(c.abs2().denominator))
        need(root * root == c.abs2(), "rational modulus")
        radii.append(root)
    for k in range(n, len(taylor)):
        big_n = k + 1
        total = F(0)
        for rho in radii:
            r0 = (1 - rho) / (1 + rho)
            total += max(rho**(2 * k), r0 * F(big_n - n) / F(2 * big_n - 1, 2), third_bound(r0, n, big_n))
        bound = F(2 * n - 1, 2) - total / 2
        need(bound > 0 and F(2 * k + 1, 2)**2 * taylor[k].abs2() <= bound * bound, "(7.1) with Lemma 10")
        items += 1
    return items


# ----------------------------------------------------------------------------
# Section 8: the final comparison
# ----------------------------------------------------------------------------

def shifted_coefficients(p, shift):
    """Coefficients of p(shift + s) for p given low degree first."""
    out = [F(0)] * len(p)
    for j, a in enumerate(p):
        for i in range(j + 1):
            out[i] += a * comb(j, i) * F(shift)**(j - i)
    return out


def arc_bound(r0, q, pi):
    """4 r0 q/(pi^2 + 4 r0 q), the third bound of Lemma 10."""
    return 4 * r0 * q / (pi**2 + 4 * r0 * q)


def third_bound(r0, n, big_n):
    """Rational lower bound for arc_bound at q = (N-n-1/pi)/(n-1/2+1/pi)."""
    return arc_bound(r0, (big_n - n - 1 / PI_LO) / (n - F(1, 2) + 1 / PI_LO), PI_HI)


def check_final():
    items = 0
    # For all n >= 2, written as polynomials in s = n - 2 >= 0 with positive coefficients.
    need(min(shifted_coefficients([F(11 - 32), F(-33), F(22)], 2)) > 0, "11(n-1)(2n-1) > 32")
    need(F(5) / PI_LO < F(8, 5), "5/pi < 8/5")
    # 4 (N0 - (5n - 6 + 8/5)) > 0, so N > N0 gives (N-n-1/pi)/(2N-3) > 2/5.
    need(min(shifted_coefficients([F(15) + 24 - F(32, 5), F(-37 - 20), F(22)], 2)) > 0, "N0 > 5n-6+5/pi")
    need(F(3, 2) * PI_HI**2 + PI_HI + F(8, 5) < 20, "3 pi^2/2 + pi + 8/5 < 20, so the far branch exceeds 1/25")
    items += 4
    # (1-1/k)^(2k) >= 1/16 and monotone.
    previous = F(0)
    for k in range(2, 120):
        value = F(k - 1, k)**(2 * k)
        need(value >= F(1, 16) and value > previous, "(1-1/k)^(2k)")
        previous = value
        items += 1
    # Last step of Lemma 10(iii): (2/pi) arctan(r0/tau) >= 4 r0 q/(pi^2 + 4 r0 q), where
    # tau = tan(pi e1/2) and q = (1-e1)/e1 = (pi/2)/arctan(tau) - 1.
    # The second group of points is close to equality.
    grid = [(r0, F(a, 8)) for a in range(1, 40) for r0 in (F(1, 50), F(1, 9), F(1, 3), F(1))]
    grid += [(F(1, 10**i), F(1, 10**j)) for j in (2, 3, 4) for i in (j + 2, j + 3, j + 4)]
    for r0, tau in grid:
        low, _ = arctan_enclosure(r0 / tau)
        tau_low, _ = arctan_enclosure(tau)
        need(2 / PI_HI * low >= arc_bound(r0, PI_HI / 2 / tau_low - 1, PI_LO), "Lemma 10(iii), last step")
        items += 1
    # Exact comparison Lambda > Lambda* over a finite range, all three branches.
    smallest = {}
    for n in range(2, 12):
        edge = n_zero(n)
        near = F(n - 1, 32)
        for big_n in list(range(n + 1, int(edge) + 60)) + [1500]:
            target = lambda_star(n, big_n)
            if big_n <= edge:
                other = F((n - 1) * (big_n - n), (2 * big_n - 1) * (2 * big_n - 3))
            else:
                other = F(n - 1, 2) * third_bound(F(1, 2 * big_n - 3), n, big_n)
                need(other > F(1, 25), "far branch exceeds 1/25")
            margin = min(near, other) - target
            need(margin > 0, "final comparison n=%d N=%d" % (n, big_n))
            smallest[n] = min(smallest.get(n, margin), margin)
            items += 1
    return items


# ----------------------------------------------------------------------------
# Section 9: optimality and attainment
# ----------------------------------------------------------------------------

def homogeneous(values, d):
    """Complete homogeneous symmetric polynomial h_d."""
    zero = values[0] * 0
    h = [zero + 1] + [zero] * d
    for v in values:
        for j in range(1, d + 1):
            h[j] = h[j] + v * h[j - 1]
    return h


def check_optimality():
    items = 0
    # sup_{0<u<1} (1-u)u^j = 1/C*(j+1): the difference is (u-c)^2 times a polynomial
    # with nonnegative coefficients, c = j/(j+1).
    for j in range(1, 40):
        c = F(j, j + 1)
        p = [1 / cstar(j + 1)] + [F(0)] * (j + 1)
        p[j] -= 1
        p[j + 1] += 1
        for _ in range(2):
            quotient, carry = [F(0)] * (len(p) - 1), F(0)
            for i in range(len(p) - 1, 0, -1):
                carry = p[i] + carry * c
                quotient[i - 1] = carry
            need(p[0] + carry * c == 0, "double root")
            p = quotient
        need(min(p) >= 0, "nonnegative quotient")
        need(F(1, j + 1) * c**j == 1 / cstar(j + 1), "value at the maximiser")
        items += 1
    # The nilpotent family in the row-sum norm, where all powers of J have norm 1.
    for n in range(2, 16):
        t = F(10**9)
        ratio = t**(n - 1) / sum(t**j / cstar(j + 1) for j in range(n))
        need(cstar(n) - F(1, 10**6) < ratio < cstar(n), "lower bound C*(n)")
        items += 1
    return items


def check_attainment():
    rng = random.Random(27)
    items = 0
    need(4 / E_LO < F(3, 2), "4/e < 3/2")

    def level(n, m):
        return F(n**n * comb(n + m - 2, m - 1) * m**m, (n + m - 1)**(n + m - 1))

    for n in list(range(2, 10)) + [40, 300]:
        need(level(n, 1) == 1, "L_1 = 1")
        for m in range(1, 14):
            step = F(m + 1, m)**(m + 1) * F(n + m - 1, n + m)**(n + m)
            need(level(n, m + 1) / level(n, m) == step < 4 / E_HI, "ratio of consecutive levels")
            t = F(n - 1, n + m - 1)
            need(cstar(n) * (1 - t)**m * homogeneous([t] * m, n - 1)[n - 1] == level(n, m), "value at equal arguments")
            items += 2
    # Divided difference formula and the resulting maximum.
    for _ in range(400):
        n, m = rng.randint(2, 6), rng.randint(1, 5)
        values = [F(a, 41) for a in rng.sample(range(41), m)]
        product = F(1)
        for r in values:
            product *= 1 - r
        left = product * homogeneous(values, n - 1)[n - 1]
        nodes = [1 / (1 - r) for r in values]
        right = F(0)
        for i, a in enumerate(nodes):
            term = (a - 1)**(n + m - 2) / a**n
            for j, other in enumerate(nodes):
                if j != i:
                    term /= a - other
            right += term
        need(left == right, "divided difference formula")
        need(cstar(n) * left <= level(n, m), "Lemma 11 maximum")
        items += 1
    # The functional stays bounded by 1 on the orbit that generates the unit ball, K = 3/2.
    big_k = F(3, 2)
    for _ in range(500):
        n, m = rng.randint(2, 5), rng.randint(1, 5)
        radii = [F(rng.randint(0, 20), 21) for _ in range(m)]
        values = [rng.choice(UNITS) * r for r in radii]
        h = homogeneous(values, n - 1)
        factor = 1 / big_k**m
        for r in radii:
            factor *= 1 - r
        need((cstar(n) * big_k * factor)**2 * h[n - 1].abs2() <= 1, "functional on the orbit")
        need(all(factor**2 * c.abs2() <= 1 for c in h), "orbit is bounded")
        items += 1
    # Theorem 1(d): C*(n)(1-r)r^(n-2)(r+s) = 1 + s/r at r = (n-1)/n.
    for n in range(2, 30):
        r = F(n - 1, n)
        for s in (F(1, 7), F(1), F(5)):
            need(cstar(n) * (1 - r) * r**(n - 2) * (r + s) == 1 + s / r, "corner of extremal norms")
            items += 1
    return items


# ----------------------------------------------------------------------------
# Section 3 and Theorem 2 on explicit matrices, row-sum norm
# ----------------------------------------------------------------------------

def mat_mul(a, b):
    size = len(a)
    return [[sum((a[i][k] * b[k][j] for k in range(size)), ZERO) for j in range(size)] for i in range(size)]


def mat_inverse(a):
    size = len(a)
    rows = [list(row) + [ONE if i == j else ZERO for j in range(size)] for i, row in enumerate(a)]
    for col in range(size):
        pivot = next(r for r in range(col, size) if rows[r][col].abs2() != 0)
        rows[col], rows[pivot] = rows[pivot], rows[col]
        inv = rows[col][col].inverse()
        rows[col] = [c * inv for c in rows[col]]
        for r in range(size):
            if r != col and rows[r][col].abs2() != 0:
                f = rows[r][col]
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[col])]
    return [row[size:] for row in rows]


def row_norm(a, root):
    return max(sum(root(c.abs2()) for c in row) for row in a)


def random_matrix(n, rng):
    a = [[ZERO] * n for _ in range(n)]
    small = rng.random() < 0.5
    size = rng.choice((1, 3, 12, 40))
    for i in range(n):
        a[i][i] = rng.choice(UNITS) * F(rng.randint(0, 3 if small else 9), 10)
        for j in range(i + 1, n):
            a[i][j] = rng.choice(UNITS) * F(rng.randint(0, 10) * size, 10)
    return a


def check_matrices():
    rng = random.Random(5)
    items = 0
    for n in (2, 3, 4):
        for _ in range(30):
            a = random_matrix(n, rng)
            # Structure of the reduction: phi((I-wA)^{-1}x) = P/Q with deg P <= n-1, deg Q <= n.
            q = from_det(a)
            x = [rng.choice(UNITS) for _ in range(n)]
            moments, vector = [], x
            for _ in range(2 * n + 2):
                moments.append(vector[0])
                vector = [sum((a[i][j] * vector[j] for j in range(n)), ZERO) for i in range(n)]
            product = pmul(q, moments)[:2 * n + 2]
            need(all(c == ZERO for c in product[n:]), "numerator degree at most n-1")
            # Theorem 2 with the one circle constant bounded below by sampling.
            power = [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]
            for k in range(1, 7):
                power = mat_mul(power, a)
                upper = row_norm(power, sqrt_hi)
                best = F(0)
                done = False
                for size in (4, 12, 36):
                    for j in range(size):
                        theta = 2 * math.pi * (j + 0.37) / size - math.pi
                        z = circle_point(F(round(math.tan(theta / 2) * 200), 200)) * F(k + 1, k)
                        resolvent = mat_inverse([[z - a[i][l] if i == l else -a[i][l] for l in range(n)]
                                                 for i in range(n)])
                        best = max(best, row_norm(resolvent, sqrt_lo) / k)
                        if upper <= cstar(min(n, k + 1)) * best:
                            done = True
                            break
                    if done:
                        break
                need(done, "Theorem 2 for an explicit matrix")
                items += 1
    return items


def from_det(a):
    """det(I - wA) for upper triangular A."""
    p = [ONE]
    for i in range(len(a)):
        p = pmul(p, [ONE, -a[i][i]])
    return p


# ----------------------------------------------------------------------------
# Negative controls: false variants must be rejected
# ----------------------------------------------------------------------------

def check_controls():
    items = 0
    # A smaller constant than C*(n) is violated by an explicit nilpotent matrix.
    for n in range(2, 8):
        t = F(10**7)
        need(t**(n - 1) > (cstar(n) - F(1, 1000)) * sum(t**j / cstar(j + 1) for j in range(n)),
             "control: C*(n) - 1/1000 must fail")
        items += 1
    # n = 1 gives equality for every N, so Proposition 4 needs n >= 2.
    for k in range(1, 30):
        q = F(k, k + 1)
        need((1 - q) * q**k == cstar(1) / cstar(k + 1), "control: equality for n = 1")
        items += 1
    # The half integer in Theorem 3 cannot be lowered: g = w^m has (m+(n-m)/2) = (n+m)/2.
    for n in range(1, 8):
        for m in range(n + 1):
            need(m + F(n - m, 2) == F(n + m, 2), "control: equality in Theorem 3")
            items += 1
    # The Sturm certificate rejects an insufficient scaling.
    p, q = from_roots([gauss(F(1, 2))]), from_roots([gauss(2), gauss(0, 3)])
    sup, _ = float_sup(p, q)
    need(dominated(pscale(p, 1 / F(round(sup * 1.00001 * 10**9), 10**9)), q, 2), "control: valid scale")
    need(not dominated(pscale(p, 1 / F(round(sup * 0.99999 * 10**9), 10**9)), q, 2), "control: invalid scale")
    # Schur-Cohn recognises zeros outside.
    need(all_zeros_inside(from_roots([gauss(F(1, 2)), gauss(0, F(9, 10))])), "control: inside")
    need(not all_zeros_inside(from_roots([gauss(F(1, 2)), gauss(0, F(11, 10))])), "control: outside")
    # The samples are sharp enough to reject Lemma 9 with a slightly larger constant.
    need(TIGHT["loss"] > F(95, 100), "control: Lemma 9 tested near equality, best ratio %.4f" % float(TIGHT["loss"]))
    need(TIGHT["coefficient"] > F(87, 100), "control: Proposition 4 tested on near extremal functions")
    items += 6
    return items


def main():
    start = time.time()
    print("Exact checks for PROOF.md (Python %s)" % sys.version.split()[0])
    section("2     constants, series identity, Lemma 5", "TEST", check_constants)
    section("4,6,7 symbolic identities", "PROOF", check_identities)
    section("4-8   certified Schur functions", "TEST", check_schur_family)
    section("4-8   explicit zeros and poles, Sturm-certified sup norm", "TEST", check_explicit_family)
    section("4-8   near extremal functions for Proposition 4", "TEST", check_near_extremal)
    section("8     final comparison, all branches", "TEST", check_final)
    section("9     optimality of C*(n)", "TEST", check_optimality)
    section("9     attainment for K >= 4/e", "TEST", check_attainment)
    section("3     Theorem 2 on explicit matrices", "TEST", check_matrices)
    section("      negative controls", "TEST", check_controls)
    print("Lemma 9 was tested up to %.4f of equality, Proposition 4 up to %.4f of the bound."
          % (float(TIGHT["loss"]), float(TIGHT["coefficient"])))
    print("ALL %d SECTIONS PASSED in %.1fs" % (len(RESULTS), time.time() - start))


if __name__ == "__main__":
    try:
        main()
    except Failure as error:
        print("FAILED: %s" % error)
        sys.exit(1)
