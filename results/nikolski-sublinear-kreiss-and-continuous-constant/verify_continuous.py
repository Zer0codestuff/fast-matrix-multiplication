"""Run with python3 -B verify.py. No external dependencies or file writes."""
from cmath import exp as cexp
from fractions import Fraction as Q
from math import e, exp, factorial, fsum, log, pi, sqrt, tau
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

B = 4098
rng = Random(20261231)


def box(values, width):
    out, s = [], 0
    for i in range(len(values) + width - 1):
        if i < len(values):
            s += values[i]
        if i >= width:
            s -= values[i-width]
        out.append(s)
    return out


def window(m, n):
    p = 4 * (m-1).bit_length()
    H = m*p
    L = n - p*(m-1) - 2*(H-1)
    assert L > 0
    w = [1]*L
    for width in [m]*p + [H, H]:
        w = box(w, width)
    den = m**p * H**2
    assert len(w) == n and w == w[::-1] and 0 < min(w) <= max(w) <= den
    assert sum(w) == L*den
    # Reduction modulo X^m - 1 proves cancellation at every nontrivial mth root.
    totals = [sum(w[j::m]) for j in range(m)]
    assert len(set(totals)) == 1
    assert sum(k*x for k, x in enumerate(w))*2 == (n-1)*sum(w)
    return w, den, L


def exact_constants():
    # e lies between the Taylor sum and the geometric tail bound.
    lo = sum(Q(1, factorial(j)) for j in range(24))
    hi = lo + Q(25, 24*factorial(24))
    assert 2 < lo < hi < 3 and 1 < 4/hi < 4/lo < 2
    assert Q(27, 32)*Q(11, 10) < 1
    for j in range(1, 200):
        b = Q(j**j, factorial(j-1))
        nxt = Q((j+1)**(j+1), factorial(j))
        assert nxt/b == Q(j+1, j)**(j+1) <= 4
        if j >= 2:
            assert nxt/b/4 <= Q(27, 32)
        assert b <= 4**(j-1) and (8+j)*b <= 10*4**(j-1)
        # Replacing 4/e by 7/5 already fails for j=2.
        if j == 2:
            assert b/hi > Q(7, 5)
    for m in list(range(4, 130)) + [1000, 10**6, 10**40]:
        p, t = 4*(m-1).bit_length(), Q(m-1, m)
        assert 2**p >= m**4 and 1/t**2 <= 1+Q(4, m)
        for j in (1, 2, 5, 23, 1000):
            # The estimate before (5) with log(m) <= p/4, pi < 4 and e < 3.
            upper = (1+Q(1, 2*m**3))/t**2 + (8*(j+1)+p+16)/(2*m*p*t) + Q(3, 2*m*m)
            assert upper <= 1+Q(8+j, m)
    # Exact Hilbert induction constants and the coefficient variation estimates.
    assert Q(15, 16) > Q(29, 32)**2 and B == 64**2 + 2
    assert Q(2*(3+5), 64) + Q(2, 32) == Q(5, 16)
    assert Q(22, 7)**2/4 < 3 and Q(22, 7)/2 < 2
    for K in (Q(1), Q(3, 2), Q(10), Q(100000)):
        q2 = 1-Q(1, 16)/K**2
        assert 4*K*K*(1-q2) == Q(1, 4)
    for d in range(1, 10):
        J = 2*B**(d-1)
        assert B*J-4096*J == 2*J and 32*(J-1) >= 32*B**(d-1)
    # Explicit dimension-dependent certified bounds using n = p*m^2.
    for m in (4, 8, 16, 64, 256, 4096, 65536):
        p = 4*(m-1).bit_length()
        n = p*m*m
        L = n-p*(m-1)-2*(p*m-1)
        E = Q(2, m)+Q(1, m*m*L)
        lower = (L-E) / ((1+Q(9, m))/lo+E) / n
        assert 0 < lower < hi
        if m >= 4096:
            assert lower > Q(27, 10)
        print(f"certified Euclidean M/(n K) > {int(lower*10**6)/10**6:.6f}  m={m}, n={n}")


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def similarity(c, s, diag):
    total = sum(x*y for x, y in zip(c, diag))
    return [[(diag[i] if i == j else 0)+s*c[j]*(diag[j]-diag[i]-s*total)
             for j in range(len(c))] for i in range(len(c))]


def exact_algebra():
    for m in (4, 5, 6, 8, 13):
        w, den, L = window(m, 4*(m-1).bit_length()*m*m)
        # Omitting the taper can break cancellation. A one-coefficient error always does.
        w[0] += 1
        assert sum(w[::m]) != sum(w[1::m])
    for n in range(2, 7):
        c = [Q(k+1, n) for k in range(n-1)]
        c.append(-sum(c))
        I = [[int(i == j) for j in range(n)] for i in range(n)]
        s = Q(13, 3)
        S = [[x+s*y for x, y in zip(row, c)] for row in I]
        T = [[x-s*y for x, y in zip(row, c)] for row in I]
        assert mul(S, T) == I
        assert mul(S, S) != I
        def trans(diag):
            direct = mul([[u*d for u, d in zip(row, diag)] for row in S], T)
            assert direct == similarity(c, s, diag)
            return direct
        def R(z):
            return trans([1/(z+Q(k+1, n)) for k in range(n)])
        a, b = Q(3, 7), Q(15, 11)
        ra, rb = R(a), R(b)
        assert mul(ra, rb) == [[(u-v)/(b-a) for u, v in zip(l, r)] for l, r in zip(ra, rb)]
        assert mul(ra, rb) == mul(rb, ra)
        # Feynman averaging for two real positive factors by exact antiderivative.
        assert (1/a-1/b)/(b-a) == 1/(a*b)
        assert (1/(a+2)-1/(b+2))/(b-a)*a*b == (a/(a+2))*(b/(b+2))
        # Ellipse comparison after clearing denominators, in rational Gaussian coordinates.
        for _ in range(20):
            x, y, z, t = [Q(rng.randrange(-40, 41), 13) for _ in range(4)]
            assert (b*x-z)**2+(b*y-t)**2-z*z-t*t == b*(b*(x*x+y*y)-2*(x*z+y*t))


def dot(c, d):
    terms = [z*w for z, w in zip(c, d)]
    return complex(fsum(z.real for z in terms), fsum(z.imag for z in terms))


def norms(A):
    inf = max(sum(map(abs, row)) for row in A)
    v = [1+0j] + [0j]*(len(A)-1)
    adj = [[u.conjugate() for u in col] for col in zip(*A)]
    for _ in range(6):
        w = [dot(row, v) for row in A]
        v = [dot(row, w) for row in adj]
        length = sqrt(sum(abs(x)**2 for x in v))
        v = [z/length for z in v]
    eu = sqrt(sum(abs(dot(row, v))**2 for row in A))
    return eu, inf


def small_experiments():
    print("sampled ratios at the target time, no certification of the suprema")
    print(" n    scalar   Euclidean   infinity")
    for n, t, a in [(2, .5, 0), (3, .61, .5), (4, .70, .5), (5, .78, .5), (6, .78, .5)]:
        k = range(n)
        c = [cexp(-1j*tau*t*j) for j in k]
        c = [z-sum(c)/n for z in c]
        lam = [-a+1j*tau*j for j in k]
        s = 5000
        D = [cexp(z*t) for z in lam]
        val = abs(dot(c, D))
        num = norms(similarity(c, s, D))
        def diag(x, y):
            return [x/(x+1j*y-u) for u in lam]
        def score(X, y):
            return abs(dot(c, diag(exp(X), y)))
        # Retain separated starts for a local refinement of the two-variable peak.
        samples = [(score(X, y), X, y) for X in [i/4 for i in range(-24, 25)]
                   for y in [tau*i/32 for i in range(-32, n*32+1)]]
        peaks = []
        for val0, X, y in sorted(samples, reverse=True):
            if any(abs(X-u)+abs(y-v) < .7 for _, u, v in peaks):
                continue
            step = .25
            for _ in range(46):
                best = max((score(X+i*step, y+j*step), X+i*step, y+j*step)
                           for i in (-1, 0, 1) for j in (-1, 0, 1))
                if best[0] <= val0:
                    step /= 2
                else:
                    val0, X, y = best
            peaks.append((val0, X, y))
            if len(peaks) >= 6:
                break
        K = max(p[0] for p in peaks)
        matrix_grid = peaks + samples[::47]
        vals = [norms(similarity(c, s, diag(exp(X), y))) for _, X, y in matrix_grid]
        ratios = [num[j]/max(1, max(row[j] for row in vals)) for j in (0, 1)]
        print(f"{n:2d}  {val/K:9.5f}  {ratios[0]:9.5f}  {ratios[1]:9.5f}")
        assert all(abs(z-val/K) < .08 for z in ratios)
        assert 1.9 < val/K < e*n
        # The ellipse uses the supremum along Re z = 1. Normalize instead by the
        # exact triangle bound on the full half-plane, avoiding an estimated bound.
        bound = sum(map(abs, c))
        for _ in range(64):
            y = rng.uniform(-20, n*tau+20)
            u = diag(1, y)
            g, d = dot(c, u)/bound, dot(c, [z*z for z in u])/bound
            b = 2*(1+a)*sum(abs(z)**2 for z in u)
            assert abs(d)+abs(d-b*g) <= b+1e-12
            phase = cexp(1j*y)
            assert abs(phase*g-1)**2 <= 4*(1-(phase*d).real/b)+1e-12
        if n == 2:
            # At the midpoint x=pi the scalar bound 1 is attained.
            assert abs(score(log(pi), pi)-1) < 1e-12


def stress_window():
    for m in (4, 8, 16, 32):
        p = 4*(m-1).bit_length()
        n, a, t = p*m*m, log(m), 1-1/m
        weights, den, L = window(m, n)
        c = [exp(a*t)*(u/den)*cexp(1j*tau*(k % m)/m) for k, u in enumerate(weights)]
        assert abs(sum(c)) < 1e-8
        assert abs(dot(c, [exp(-a*t)*cexp(-1j*tau*(k % m)/m) for k in range(n)])-L) < 1e-8
        measured = 0
        for j in (1, 2, 3, 7, 13):
            peak = j**j*exp(-j)/factorial(j-1)
            for rep in range(6):
                y = tau*(n//2) if rep == 0 else rng.uniform(-5, n*tau+5)
                args = [(j/t, y)]*j if rep < 4 else [(rng.uniform(.1, j*3), y+rng.uniform(-2, 2)) for _ in range(j)]
                coeff = [1+0j]*n
                for x, freq in args:
                    coeff = [z*x/(x+a+1j*(freq-tau*k)) for k, z in enumerate(coeff)]
                ratio = abs(dot(c, coeff))/peak
                assert ratio <= 1+(8+j)/m
                if j == 1:
                    measured = max(measured, ratio)
        print(f"window m={m:2d}  L/n={L/n:.6f}  sampled scalar K/B1={measured:.6f}")
    # Without cancellation at t=0 a large-x resolvent sees all of W(0).
    assert sum(weights)/den == L > 1+(8+1)/m


def stress_variation():
    # Finite quadrature is independent of the exact polynomial argument in (9).
    for n in range(2, 7):
        k = range(n)
        coeff = [cexp(1j*tau*j/n) for j in k]
        assert abs(sum(coeff)) < 1e-12
        h = .01
        mass = [0., 0., 0.]
        for i in range(-3000, 7001):
            y = h*i
            r = [1/(1.5+1j*(y-tau*j)) for j in k]
            g = dot(coeff, r)
            d = dot(coeff, [z*z for z in r])
            for l, cutoff in enumerate((.05, .2, .5)):
                if abs(g) <= cutoff:
                    mass[l] += abs(d)*h
        for obs, cutoff in zip(mass, (.05, .2, .5)):
            assert 0 < obs < tau*n*cutoff
        # The prefix-sum similarity, checked against matrix multiplication.
        C = [[int(i >= j) for j in k] for i in k]
        D = [[int(i == j)-int(i == j+1) for j in k] for i in k]
        for x, y in [(0, 0), (1, .5), (10, 4), (.05, 2)]:
            v = [x/(x+1j*(y-j)) if x else (-1)**j for j in k]
            A = mul([[u*d for u, d in zip(row, v)] for row in C], D)
            for i, row in enumerate(A):
                assert row == [v[j]-v[j+1] if j < i else v[i] if j == i else 0 for j in k]
            rowmax = max(sum(map(abs, row)) for row in A)
            if x:
                assert rowmax <= 1+pi
            else:
                assert rowmax == 2*n-1
    # Differentiate the Poisson extension numerically through the kernel.
    h = .005
    alpha = 1.5-2j
    total = sum((h/pi)*(y*y-1)/(1+y*y)**2/(alpha+1j*y)
                for y in (h*i for i in range(-40000, 40001)))
    assert abs(total+1/(1+alpha)**2) < 1e-7


def stress_selection():
    for J in (2, 3, 7):
        points = sorted(rng.uniform(-1e8, 1e8) for _ in range(B*J))
        i = min(range(len(points)-J+1), key=lambda k: points[k+J-1]-points[k])
        l, r = points[i], points[i+J-1]
        rho, center = (r-l)/2, (r+l)/2
        assert max(sum(s < center-4096*rho for s in points),
                   sum(s > center+4096*rho for s in points)) >= J
    for _ in range(50):
        h = exp(rng.uniform(-3, 4))
        R = h*exp(rng.uniform(4.5, 12))
        for u, target, limit in [([h*j/6400 for j in range(-100, 101)], 1, 3/64),
                                 ([64*h*(pi*R/(64*h))**(j/100) for j in range(101)], 0, 5/64)]:
            for arc in (True, False):
                a = [h/(h+(R*(1-cexp(1j*v/R)) if arc else -1j*v))-target for v in u]
                assert abs(a[-1])+sum(abs(x-y) for x, y in zip(a, a[1:])) <= limit+1e-9
    # A full circle would allow a far point to wrap back to the center.
    assert abs(1/(1+100*(1-cexp(1j*tau)))) > .99


if __name__ == "__main__":
    exact_constants()
    exact_algebra()
    print("exact checks passed")
    small_experiments()
    stress_window()
    stress_variation()
    stress_selection()
    print("numerical stress tests and negative controls passed")
