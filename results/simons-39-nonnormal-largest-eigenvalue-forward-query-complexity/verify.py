"""Deterministic standard-library replay. Run with python3 -B verify.py."""
import sys

if sys.flags.optimize != 0:
    raise SystemExit("Verification requires assertions. Remove -O or -OO.")

import cmath
from fractions import Fraction as F
import math
import random


def coefficients(m, s):
    # Sliding window convolution, exact even for large s.
    c = [1]
    for _ in range(s):
        acc, out = 0, []
        for j in range(len(c) + m - 1):
            if j < len(c):
                acc += c[j]
            if j >= m:
                acc -= c[j - m]
            out.append(acc)
        c = out
    assert min(c) > 0 and sum(c) == m**s and c == c[::-1]
    return c


def disk():
    assert F(10, 9)**7 > 2
    assert sum(F(7, 10)**j / math.factorial(j) for j in range(6)) > 2
    assert 1 - F(7, 20) - F(22, 7 * 128) - F(1, 64) > F(3, 5)
    assert F(1, 7) + F(1, 256) + F(22, 7*512) < F(1, 5)
    assert F(5, 17) < F(3, 10)
    assert F(17, 20)*F(10, 9) == F(17, 18)
    count = 0
    for i in range(-10, 11):
        for j in range(-10, 11):
            x, y = F(i, 10), F(j, 10)
            r2, d2 = x*x + y*y, (1-x)**2 + y*y
            if r2 > 1:
                continue
            assert 4 - ((1+x)**2 + y*y) == 2*(1-r2) + d2
            a, b, u, v = F(1), F(0), F(0), F(0)
            for m in range(1, 26):
                u, v = u + a, v + b
                a, b = a*x - b*y, a*y + b*x
                assert (u*u + v*v)*d2 == (1-a)**2 + b*b <= 4
                assert (m-u)**2 + v*v <= d2 * F(m*(m-1), 2)**2
                assert u*u + v*v <= m*m
                count += 1
    for m in (2, 8, 11):
        for s in (1, 2, 7):
            c = coefficients(m, s)
            for z in (F(-1), F(2, 5), F(1)):
                assert sum(x*z**j for j, x in enumerate(c)) == sum(
                    z**j for j in range(m))**s
    print("Exact disk and coefficient checks:", count)


def dot(a, b):
    return sum(x.conjugate()*y for x, y in zip(a, b))


def mv(A, x):
    return [sum(a*b for a, b in zip(row, x)) for row in A]


def norm(x):
    return math.hypot(*(abs(v) for v in x))


def arnoldi():
    # A rational orthogonal change of basis and an unreduced Hessenberg.
    # A Q[:, :d] has a nonzero residual in column d.
    n, d = 8, 6
    v = list(range(1, n+1))
    Q = [[int(i == j)-F(2*a*b, dot(v, v)) for j, b in enumerate(v)]
         for i, a in enumerate(v)]
    H = [[F((i+2)*(j+1), 17) if i <= j+1 else F(0)
          for j in range(n)] for i in range(n)]
    A = [mv(Q, mv(H, col)) for col in Q]
    A = list(zip(*A))
    g = list(Q[0])
    x, y = g, [1] + [0]*(d-1)
    small = [row[:d] for row in H[:d]]
    for j in range(d+1):
        lift = mv(Q, y + [0]*(n-d))
        assert (x == lift) == (j < d)
        x, y = mv(A, x), mv(small, y)

    # Construct a second basis by actual twice-reorthogonalized Arnoldi.
    A = [[complex(float(a), float(i == j)*(i+1)/7)
          for j, a in enumerate(row)] for i, row in enumerate(A)]
    g = list(map(float, g))
    cols = [g]
    h = [[0j]*d for _ in range(d)]
    for j in range(d-1):
        z = mv(A, cols[j])
        for _ in range(2):
            for i, col in enumerate(cols):
                alpha = dot(col, z)
                h[i][j] += alpha
                z = [a-alpha*b for a, b in zip(z, col)]
        h[j+1][j] = norm(z)
        assert h[j+1][j] > 1e-9
        cols.append([a/h[j+1][j] for a in z])
    x, y = g, [1] + [0]*(d-1)
    for _ in range(d):
        lift = mv(list(zip(*cols)), y)
        assert norm([a-b for a, b in zip(x, lift)]) < 1e-12*norm(x)
        x, y = mv(A, x), mv(h, y)
    print("Arnoldi exact, degree cutoff and numerical equivalence: OK")


def gram_checks():
    # Test the right inverse against an independent coordinate shift.
    # Scalar blocks suffice entrywise. Also compare the seam for all q^2
    # entries of every block on a multi-cell chain, using exact rationals.
    rng = random.Random(391)
    for q in range(1, 7):
        cell = 4*q+1
        sites = list(range(-2*q, 2*q+1))
        for k in (2, 7, 1024):
            w = {i: k if 0 <= i <= q else 1 for i in sites}
            T = [[F(rng.randrange(-50, 51), 7) for _ in range(q+1)]
                 for _ in range(q+1)]
            T[0][0] = 0
            H = {}
            for d in range(q+1):
                t = [T[i][i+d] for i in range(q+1-d)]
                c = [(b-a)/(k*k-1) for a, b in zip(t, t[1:])]
                c.insert(0, (t[0]-sum(c))/(k if d else 1))
                for l, z in enumerate(c):
                    H[-l, -l-d] = H[-l-d, -l] = z
            for i in range(q+1):
                for j in range(q+1):
                    result = sum(z*F(w[x+i]*w[y+j], w[x]*w[y])
                                 for (x, y), z in H.items()
                                 if (x+i-y-j) % cell == 0)
                    assert result == T[min(i, j)][max(i, j)]
        N = 3*cell
        rows = [[rng.randrange(-5, 6) for _ in range(q)] for _ in range(N)]
        weights = [w[x] for x in sites]*3
        tau = F(1, 4**N)

        def powers(seam):
            seq = [rows]
            for _ in range(q):
                seq.append([[F(weights[t], weights[t-1]) *
                             (seam if t == 0 else 1)*z for z in seq[-1][t-1]]
                            for t in range(N)])
            return seq

        a, b = powers(1), powers(tau)
        for i in range(q+1):
            for j in range(i, q+1):
                d = j-i
                for u in range(q):
                    for v in range(q):
                        diff = sum(a[i][t][u]*a[j][t][v] -
                                   b[i][t][u]*b[j][t][v] for t in range(N))
                        expected = (1-tau)*sum(rows[t][u]*rows[t-d][v]
                                               for t in range(d))
                        expected += (1-tau*tau)*sum(rows[-t][u]*rows[-t-d][v]
                                                    for t in range(1, i+1))
                        assert diff == expected
        for p in (q*(4*q+1), q*(q+1)):
            h = 8*q*q-p
            assert F(h+p, h*h-1) <= F(4, h)
        assert (4*q+1)*(8*q*q+4096*q**4) <= 20520*q**5
    print("Gram right inverse, broken seam and score constants: OK")


def certified_grcar(n):
    # det(zI-A) by expansion across row one. Ascending coefficients.
    polys = [[1]]
    for size in range(1, n+1):
        c = [0] + polys[-1]
        for j in range(1, min(4, size)+1):
            for l, x in enumerate(polys[-j]):
                c[l] += (-1)**j*x
        polys.append(c)
    roots = [2*cmath.exp(2j*math.pi*(j+.21)/n) for j in range(n)]
    for _ in range(120):
        new = []
        for j, z in enumerate(roots):
            value = sum(c*z**i for i, c in enumerate(polys[-1]))
            denom = math.prod(z-w for i, w in enumerate(roots) if i != j)
            new.append(z-value/denom)
        roots = new
    # Exact Gaussian integer coefficients of D^n p((X+iY+t)/D).
    # On |t|=1 the linear term dominates all other terms by Rouche.
    D = 10**10
    centers = [(round(z.real*D), round(z.imag*D)) for z in roots]
    for j, (x, y) in enumerate(centers):
        assert x*x+y*y < (3*D-1)**2
        for u, v in centers[:j]:
            assert (x-u)**2 + (y-v)**2 > (D//10+2)**2
        c = [(1, 0)]
        for t, coeff in enumerate(reversed(polys[-1][:-1]), 1):
            out = [(a*x-b*y, a*y+b*x) for a, b in c] + [(0, 0)]
            out[0] = (out[0][0]+coeff*D**t, out[0][1])
            for l, (a, b) in enumerate(c, 1):
                out[l] = (out[l][0]+a, out[l][1]+b)
            c = out
        assert max(map(abs, c[1])) > sum(abs(a)+abs(b)
                                        for i, (a, b) in enumerate(c) if i != 1)
    A = [[int(0 <= j-i <= 3)-int(j == i-1) for j in range(n)]
         for i in range(n)]
    assert sum(x*x for row in A for x in row) < 8**2
    # Projector product formula and unit eigenvectors give
    # kappa <= n max ||P_i|| <= n ((8+3)/0.1)^(n-1).
    return A, [complex(x/D, y/D) for x, y in centers], n*110**(n-1)


def fft(values):
    # Radix two, forward sign. Tests choose power-of-two grid sizes.
    n = len(values)
    assert n & (n-1) == 0
    j = 0
    for i in range(1, n):
        step = n >> 1
        while j & step:
            j ^= step
            step >>= 1
        j ^= step
        if i < j:
            values[i], values[j] = values[j], values[i]
    size = 2
    while size <= n:
        half = size//2
        for j in range(half):
            w = cmath.exp(-2j*math.pi*j/size)
            for i in range(j, n, size):
                a, b = values[i], values[i+half]*w
                values[i], values[i+half] = a+b, a-b
        size *= 2


def solve(forward, n, K, eps, delta, seed):
    rng = random.Random(seed)
    g = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(n)]
    a = math.sqrt(delta/n)
    m, s = math.ceil(8/eps), math.ceil(math.log2(8*K/a))
    T, M = (m-1)*s, 64*m
    start_norm = norm(g)
    seq = [[z/start_norm for z in g]]
    logs = [0.]
    for _ in range(T):
        x = forward(seq[-1])
        length = norm(x)
        if length == 0:
            return 0j, len(seq), 0
        logs.append(logs[-1]+math.log(length))
        seq.append([z/length for z in x])
    logR = (logs[-1]+math.log(2/a))/T
    c = coefficients(m, s)
    weights = [math.exp(math.log(num)-s*math.log(m)+logs[j]-j*logR)
               for j, num in enumerate(c)]
    scores = [0.]*M
    for coord in zip(*seq):
        row = [0j]*M
        for i, (w, z) in enumerate(zip(weights, coord)):
            row[i % M] += w*z
        fft(row)
        for j, z in enumerate(row):
            scores[j] += abs(z)**2
    best = max(range(M), key=scores.__getitem__)
    phase = cmath.exp(2j*math.pi*best/M)
    direct = [sum(w*z*phase.conjugate()**i
                  for i, (w, z) in enumerate(zip(weights, coord)))
              for coord in zip(*seq)]
    assert abs(norm(direct)-math.sqrt(scores[best])) <= 1e-9*norm(direct)
    return math.exp(logR)*phase, T, M


def cases():
    yield "zero", 6, lambda x: [0]*6, [0], 1, .25
    yield "scalar", 1, lambda x: [(-2+3j)*x[0]], [-2+3j], 1, .125
    for r in (1, 1/16):
        n = 12
        eig = [r*cmath.exp(2j*math.pi*j/n) for j in range(n)]
        # Weighted Jordan wrap, Fourier similarity via diag(1,r,...).
        yield ("circulant" if r == 1 else "Jordan+wrap"), n, (
            lambda x, r=r, n=n: x[1:]+[r**n*x[0]]), eig, r**(1-n), .125
    for scale in (2.**400, 2.**-400):
        eig = [1, -1, 1j, -1j, 1, 1, .99999, -.98]
        yield "tied scaled", len(eig), (
            lambda x, f=scale, e=eig: [f*a*b for a, b in zip(e, x)]
        ), [scale*z for z in eig], 1, .25
    # Shear eigenbasis [[1,-t],[0,1]], kappa <= 2+t^2.
    t = 2**30
    yield "sheared tie", 4, (
        lambda x: [x[0]+2*t*x[1], -x[1], 1j*x[2], .2*x[3]]
    ), [1, -1, 1j, .2], 2+t*t, .125
    # Frobenius companion of the scaled degree-seven Wilkinson polynomial.
    n = 7
    roots = [F(i, n) for i in range(1, n+1)]
    c = [F(1)]
    for a in roots:
        c = [u-a*v for u, v in zip([0]+c, c+[0])]
    coeff = list(map(float, c[:-1]))
    # Vandermonde eigenvectors have norm <= sqrt(n), inverse rows are
    # Lagrange coefficients of l1 norm <= (2n)^(n-1).
    yield "Wilkinson companion", n, (
        lambda x: x[1:]+[-dot(coeff, x)]
    ), list(map(float, roots)), n*n*(2*n)**(n-1), .125
    A, roots, K = certified_grcar(9)
    yield "Grcar", len(A), lambda x: mv(A, x), roots, K, .125
    # One peripheral scalar plus 127 nonnormal 2 by 2 blocks and a zero.
    # Each block is a shear of diag(.4,-.4) by a shear of magnitude 4.
    def block_op(x):
        y = [cmath.exp(.83j)*x[0]]
        for j in range(1, len(x)-1, 2):
            y.extend([.4*x[j]+3.2*x[j+1], -.4*x[j+1]])
        return y+[0]

    yield "large nonnormal", 256, block_op, [cmath.exp(.83j), .4, -.4, 0], 18, .5
    roots = [cmath.exp(.37j)]+[.4, -.4j]*255+[0]
    yield "large diagonal", len(roots), (
        lambda x: [a*b for a, b in zip(roots, x)]
    ), roots, 1, .5


def trials():
    total = 0
    for name, n, op, eig, K, eps in cases():
        rho, delta = max(map(abs, eig)), .01
        errors = []
        for seed in (39, 3901, 3902):
            calls = 0

            def counted(x):
                nonlocal calls
                calls += 1
                return op(x)

            ans, T, M = solve(counted, n, K, eps, delta, seed)
            assert calls == T
            if not rho:
                assert ans == 0 and T == 1
                errors.append(0)
            else:
                assert T == (math.ceil(8/eps)-1)*math.ceil(
                    math.log2(8*K*math.sqrt(n/delta)))
                assert 1-1e-10 <= abs(ans)/rho <= 10/9
                candidates = [z for z in eig if abs(z) >= (1-eps)*rho]
                err = min(abs(ans-z) for z in candidates)/rho
                assert err < (17/18)*eps - 1e-8, (name, err, eps)
                errors.append(err)
                if name.startswith("large "):
                    assert T < n
            total += 1
        print(f"{name:21} n={n:3} K={K:9.2g} T={T:4} M={M:4} "
              f"max error/rho={max(errors):.6g} eps={eps:g}")
    print("PASS:", total, "deterministic forward-only trials")


if __name__ == "__main__":
    disk()
    arnoldi()
    gram_checks()
    trials()
