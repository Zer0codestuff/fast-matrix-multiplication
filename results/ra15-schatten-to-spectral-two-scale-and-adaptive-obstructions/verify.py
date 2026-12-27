#!/usr/bin/env python3
"""Deterministic finite audits of PROOF.md. No imports from the project."""
if not __debug__:
    raise SystemExit("Refusing optimized Python. Run python3 -IB verify.py")

from collections import Counter
from fractions import Fraction as Q
from math import (acos, acosh, ceil, cos, cosh, exp, expm1, floor, fsum, hypot,
                  inf, log, log1p, pi, prod, sin, sqrt)
from random import Random

counts = Counter()
rng = Random(23152609)


def check(name, condition, *context):
    if not condition:
        raise ArithmeticError((name, context))
    counts[name] += 1


def close(x, y, tol=1e-8):
    return abs(x - y) <= tol * max(1, abs(x), abs(y))


def dot(x, y):
    return fsum(a * b for a, b in zip(x, y))


def unit(x):
    norm = sqrt(dot(x, x))
    return [t / norm for t in x]


def transpose(A):
    return list(map(list, zip(*A)))


def mv(A, x):
    return [dot(row, x) for row in A]


def gram(rows):
    return [[dot(a, b) for b in rows] for a in rows]


def fresh(x, basis):
    x = list(x)
    for _ in range(2):
        for v in basis:
            c = dot(v, x)
            x = [a - c * b for a, b in zip(x, v)]
    return unit(x)


def normal(n):
    return [rng.gauss(0, 1) for _ in range(n)]


def orthogonal(n):
    rows = []
    for _ in range(n):
        rows.append(fresh(normal(n), rows))
    return rows


def eigen(A):
    # Jacobi sweeps. The returned eigenvectors are rows.
    n = len(A)
    a = [list(row) for row in A]
    rows = [[float(i == j) for j in range(n)] for i in range(n)]
    for _ in range(80):
        changed = False
        for i in range(n):
            for j in range(i):
                if abs(a[i][j]) < 2e-15:
                    continue
                changed = True
                tau = (a[j][j] - a[i][i]) / (2 * a[i][j])
                t = (1 if tau >= 0 else -1) / (abs(tau) + hypot(1, tau))
                c = 1 / hypot(1, t)
                s = t * c
                a[i][i] -= t * a[i][j]
                a[j][j] += t * a[i][j]
                a[i][j] = a[j][i] = 0.
                for k in range(n):
                    if k != i and k != j:
                        x, y = a[i][k], a[j][k]
                        a[k][i] = a[i][k] = c * x - s * y
                        a[k][j] = a[j][k] = s * x + c * y
                    x, y = rows[i][k], rows[j][k]
                    rows[i][k], rows[j][k] = c * x - s * y, s * x + c * y
        if not changed:
            break
    else:
        raise ArithmeticError("Jacobi iteration")
    return sorted(((a[i][i], rows[i]) for i in range(n)), reverse=True)


def residual(A, v):
    image = mv(A, v)
    rows = [[a - b * c for a, b in zip(row, v)] for row, c in zip(A, image)]
    return [max(0., t) for t, _ in eigen(gram(rows))][:-1]


def matrices():
    for n in range(2, 10):
        for it in range(10):
            U, V = orthogonal(n), orthogonal(n)
            sig = [1.] + sorted([rng.uniform(.05, 1.) for _ in range(n-1)], reverse=True)
            if it == 0:
                sig[1:] = [0.] * (n - 1)
            if it == 1:
                sig[1:] = [1.] * (n - 1)
            A = [[dot([x*z for x, z in zip(u, sig)], v) for v in V] for u in U]
            AT = transpose(A)
            w = unit(normal(n))
            v = unit(mv(AT, w))
            delta = 1 - dot(mv(AT, w), mv(AT, w))
            rho = residual(A, v)
            lam = [x*x for x in sig]
            check("interlacing", all(x + 1e-9 >= y >= z - 1e-9
                                      for x, y, z in zip(lam, rho, lam[1:])))
            check("trace", sum(rho)-sum(lam[1:]) <= delta + 1e-9)
            for p in (1, 1.001, 1.5, 1.9999, 2, 3, 10, 32, 99):
                excess = sum(x**(p/2) for x in rho) - sum(x**p for x in sig[1:])
                check("pinching", -1e-8 <= excess <= 1-max(0., 1-delta)**(p/2)+2e-7
                      <= p*delta+3e-7, n, it, p, excess)
                if p >= 2:
                    check("convexity", excess <= (lam[1]+delta)**(p/2)-sig[1]**p+1e-8)
            # Actual alternating oracle, with one query per product.
            basis, images, x, queries = [], [], w, 0
            for k in range(n if it > 1 else 1):
                basis.append(fresh(x, basis))
                images.append(mv(AT, basis[-1]))
                queries += 1
                val, coeff = eigen(gram(images))[0]
                out = unit(mv(transpose(images), coeff))
                measured = residual(A, out)
                check("ritz", queries == 2*k+1 and measured[0] <= lam[1]+1-val+1e-8)
                if k+1 < n and it > 1:
                    x = mv(A, images[-1])
                    queries += 1
            check("exact-cap", (it == 0 or close(val, 1)) and close(sum(measured), sum(lam[1:])))


def cheb(m, x):
    a, b = 1, x
    for _ in range(m):
        a, b = b, 2*x*b-a
    return a


def logT(m, x):
    if abs(x) <= 1:
        return log(max(1e-300, abs(cos(m*acos(x)))))
    u = m * acosh(abs(x))
    return u + log1p(exp(-2*u)) - log(2)


def logC(m, u, v, x):
    return logT(m, (v+u-2*x)/(v-u)) - logT(m, (v+u)/(v-u))


def logJ(m, x):
    if x == 0:
        return 0.
    t = acos(1-2*x) / 2
    return 2*log(max(1e-300, abs(sin(m*t))/(m*sqrt(x))))


def polynomials():
    for m in range(1, 30):
        for i in range(1, 33):
            x = Q(i, 32)
            j = (1-cheb(m, 1-2*x))/(2*m*m*x)
            check("Fejer-rational", 0 <= j <= min(1, 1/(m*m*x)))
            for u in (Q(1, 8), Q(1, 4), Q(1, 64)):
                v = Q(1, 2)
                C = cheb(m, (v+u-2*x)/(v-u))/cheb(m, (v+u)/(v-u))
                if x < u:
                    good = abs(C) <= 1
                elif x <= v:
                    good = float(abs(C)) <= 2*exp(-2*m*sqrt(u/v))
                else:
                    good = abs(C) <= (8*x/v)**m
                check("Chebyshev-rational", good, x, m, u)
    for p in (1, 1.01, 1.7, 2, 5, 50, 500, 8192):
        for e in (.499999, .11, .01, 1e-5, 1e-10):
            for n in (2, 7, 31, 99):
                L = 1+log(n)
                a = max(1., (p*e)**(-1/3))
                H = 1+log(a)
                R = a*H**(2/3)
                b = .5/p
                for mode in range(6):
                    xs = [rng.random() for _ in range(n-1)]
                    if mode == 0:
                        xs = [1.]*(n-1)
                    if mode == 1:
                        xs = [b*rng.random() for _ in xs]
                    if mode == 2:
                        xs[0] = 0.
                    if mode == 3:
                        xs = [10**rng.uniform(-11, -.05) for _ in xs]
                    if mode == 4:
                        xs = [min(1., 2*b)]*(n-1)
                    Z = sum((1-x)**(p/2) for x in xs)
                    stages, power = [], ceil(p)
                    if p > 8*L:
                        power, u = 1, 1/p
                        while True:
                            stages.append((ceil(10*p*sqrt(u)), u))
                            if u >= L/p:
                                break
                            u *= 2
                    deg = power + sum(k for k, _ in stages)
                    check("envelope-degree", deg <= 100*min(p, sqrt(p*L)))
                    def env(x):
                        if x == 1:
                            return 0.
                        return exp(2*(power*log1p(-x)+sum(logC(k, u, 1, x)
                                                          for k, u in stages)))
                    check("envelope-mass", sum(map(env, xs)) <= 2*Z + 1-min(xs)+1e-10)
                    if Z < .25:
                        t, h, roots = 0., 1., []
                        m, M, K, u = ceil(40*sqrt(p)*H), ceil(2*sqrt(p)), 1, b
                    else:
                        z = min(1, Z/R)
                        t = b*z*R/(16*a**3)
                        h = max(b*z*z, 2*t)
                        u = t
                        m, M, K = ceil(40*H*sqrt(h/t)), ceil(8*sqrt(p)), ceil(8000*R)
                        roots = [x for x in xs if h < x <= b]
                        check("cutoff", 2*t <= h <= b and t <= e*Z/32+1e-15
                              and len(roots) <= 2*R*z and m <= 160*R*sqrt(z)+58*H)
                    deg += m + len(roots) + (M-1)*K
                    check("filter-degree", deg <= 1e5*(sqrt(p)*R+min(p, sqrt(p*L))))
                    total = 0.
                    for x in xs:
                        if x <= t or x in roots:
                            continue
                        value = logC(m, u, h, x) + K*logJ(M, x)
                        value += sum(log(abs(1-x/r)) for r in roots)
                        check("filter-suppression", log(x)+2*value <= log(1e-14/(p*a**3)),
                              p, e, n, x, Z, value)
                        total += x*exp(2*value)*env(x)
                    budget = e*(max(Z, 1-min(xs)) if p >= 2 else Z)
                    check("confidence", t+5e7*total <= budget+1e-16, p, e, n, Z)


def inverse_form(G, x):
    return sum(dot(v, x)**2 / t for t, v in eigen(gram(transpose(G))))


def interpolation():
    for q in (1, 2, 3, 5, 9, 17, 33):
        nodes = [(1+cos(pi*j/q))/2 for j in range(q+1)]
        for g in (1e-8, .0001, .01, .1, .55, 1., 1.5):
            sig, tau = exp(2*g), exp(g)
            y = 2*sig-1
            theta = acosh(y)
            ell = [prod((sig-z)/(b-z) for i, z in enumerate(nodes) if i != j)
                   for j, b in enumerate(nodes)]
            ratio = [(tau*tau-b*b)/(sig*sig-tau*tau) for b in nodes]
            check("alternation", close(sum(map(abs, ell)), cosh(q*theta), 1e-6))
            check("theta", theta <= 12*sqrt(g) and y*y-1 <= 1100*g)
            for j, w in enumerate(ell):
                check("interpolation-weight", w*w*ratio[j] <= 1e5*exp(2*q*theta)/(j+1)**2)
            for s in (1, 2, 4):
                xi = normal(s)
                P = [normal(s) for _ in nodes]
                G = [[normal(s) for _ in range(s+2+j%3)] for j in range(q+1)]
                top = dot(xi, mv(transpose(P), ell))
                pieces = [mv(block, pj) for block, pj in zip(G, P)]
                energy = sum(dot(v, v)/r for v, r in zip(pieces, ratio))
                bound = sum(w*w*r*inverse_form(block, xi)
                            for w, r, block in zip(ell, ratio, G))
                check("block-Cauchy", top*top <= energy*bound*(1+1e-8))
            if q <= 9:
                for scale in (.3, .99, 1.01, 3):
                    v = normal(q+1)
                    star = scale*sqrt(sum(z*z/r for z, r in zip(v, ratio)))
                    vector = unit([star]+v)
                    A = [[t*float(i == j) for j in range(q+2)]
                         for i, t in enumerate([sig]+nodes)]
                    val = residual(A, vector)[0]
                    check("secular-test", (val > tau*tau) == (scale < 1), q, g, scale, val)
            # Direct sum over all actual node multiplicities on modest instances.
            for s in (1, q+1):
                d = 100*(q+1)**2
                S = sum(1/(j+1) for j in range(q+1))
                mult = [s+2+floor(d/(4*S*(j+1))) for j in range(q+1)]
                val = sum(w*w*r*s/(m-s-1) for w, r, m in zip(ell, ratio, mult))
                check("multiplicity", 1+sum(mult) <= d and
                      val <= 4e5*exp(2*q*theta)*s*S*S/d)
    # Exact rational interpolation independent of the analytic cosine formula.
    for q in range(1, 11):
        x = [Q(j, q) for j in range(q+1)]
        for z in (Q(101, 100), Q(3, 2), Q(10)):
            w = [prod((z-a)/(b-a) for a in x if a != b) for b in x]
            for k in range(q+1):
                check("interpolation-rational", sum(v*b**k for v, b in zip(w, x)) == z**k)


def wishart():
    check("probability", .3*exp(-.15**2/2)/sqrt(2*pi) > .118 and
          1-exp(-2.25/2) > .67 and .118*.67*.96-.045-.001-.005 > .01)
    check("excess-constant", 1-exp(-.017/128) >= .00013 and
          .00013/6e5 >= 1e-10 and .007/128 >= .00005)
    for d in (1000, 1001, 4000, 10**5, 10**9):
        h = d-1-d//40
        check("edge-law", h >= .95*d and .0675/h < .072/d and
              2*(h-1)/(.25*h-1)**2 < .04 and 1-exp(-.045*(d-1)/d) < .045
              and log(2)+2*d*log(9)-8*d < log(.001))
        for p in (1, 1.3, 2, 13, d, d*d/2, d*d, 2*d*d, 10**6*d*d):
            u = p/d**2
            r = min(d-1, ceil(1/sqrt(u)))
            coeff = r + (9*128*200/(u*r) if r < d-1 else 0)
            check("heat", coeff <= 3e5*(1+1/sqrt(u)))
            v = p*log1p(-.072/(128*d*d))
            w = p*log1p(-.09/(128*d*d))
            lower = v + log(-expm1(w-v)) + .08*u/128 - log(coeff)
            target = log(1e-10)+min(0., 1.5*log(u))+.00005*u
            allowed = min(log(2e-30)+1.5*log(u) if u <= 1 else inf,
                          log(1e-20*u)+1e-20*u)
            check("Wishart-failure", lower >= target > allowed, d, p)
    # Verify block elimination and the output-hyperplane restriction using
    # adaptive queries on the actual Gaussian matrix, including off-span steps.
    for d in range(5, 14):
        for trial in range(5):
            X = [[t/sqrt(d) for t in normal(d-1)] for _ in range(d)]
            W = gram(X)
            V, columns, latent = [], [], []
            query = unit(normal(d))
            for step in range(1, min(5, d-1)):
                query = fresh(query, V)
                V.append(query)
                answer = mv(W, query)
                new = fresh(mv(transpose(X), query), latent)
                latent.append(new)
                vec = mv(X, new)
                innov = [a-sum(dot(query, c)*c[i] for c in columns)
                         for i, a in enumerate(answer)]
                recovered = [a/sqrt(dot(innov, query)) for a in innov]
                check("adaptive-Cholesky", all(close(x, y) for x, y in zip(recovered, vec)))
                columns.append(vec)
                out = unit([x+.1*y for x, y in zip(answer, normal(d))])
                basis = [out]
                for col in columns:
                    basis.append(fresh(col, basis))
                while len(basis) < d:
                    basis.append(fresh(normal(d), basis))
                images = [mv(transpose(X), v) for v in basis[1:]]
                sub = images[step:]
                check("fresh-restriction", all(abs(dot(v, c)) < 1e-8 for v in sub
                                               for c in latent)
                      and eigen(gram(images))[-1][0] <= eigen(gram(sub))[-1][0]+1e-9)
                query = answer if step % 2 else normal(d)
            positive = eigen(W)[-2][0]
            vals = [t for t, _ in eigen(gram(images))][::-1]
            A = [[float(i == j)-w/128 for j, w in enumerate(row)]
                 for i, row in enumerate(W)]
            check("residual-edge", residual(A, out)[0]+1e-10 >= (1-vals[0]/128)**2
                  and positive > 0)


def regimes():
    for n in (2, 3, 8, 31, 100, 10**4, 10**10, 10**44, 10**100):
        L = 1+log(n)
        for e in (.499999, .25, .01, 1e-6, 1e-20, 1e-50):
            for p in (1, 1.5, 1.9999, 2, 4, L, 1/e, L/e, 1e60, inf):
                a = max(1., (p*e)**(-1/3))
                H = 1+log(a)
                B = min(sqrt(p)*a, 1/sqrt(e))
                F = B*H**(2/3)
                D = min(p, sqrt(p*L), L/sqrt(e))
                d = n if log(n) <= p else floor(exp(p))
                g = e + log(d)/p
                check("transition", D <= 4*log(d)/sqrt(g)
                      and min(n, B) <= min(n, max(F, D)) and
                      (p*e < 1 or F <= D*(1+1e-13)))
                if p*e <= 1:
                    check("finite-branch", close(D, min(p, sqrt(p*L)))
                          and close(B, p**(1/6)*e**(-1/3)))
                if log(d) >= 100:
                    for cap in (sqrt(n), n):
                        q = floor(1e-10*min(cap, D))
                        s = q+1 if cap != n else 1
                        check("log-adversary", 1+(q+1)*(s+2)+d/4 <= d
                              and 24*q*sqrt(g) <= .001*log(d)
                              and log(4e5)-.499*log(d)+2*log1p(log(d)) < log(.01))
                if n >= 1/sqrt(e):
                    check("spectral-branch", 4*n*exp(-28*L) <= 1e-10*e)
    for a in (exp(160), exp(200), exp(225)):
        for p in (1., 2., 1e4, 1e8):
            for n in (exp(160), a, a*1e8):
                A0, H = min(a, n), 1+log(a)
                q = floor(1e-10*min(n, sqrt(p)*a*H**(2/3)))
                g = 100*(1+q/sqrt(p)+sqrt(A0))/(a**3*p)
                check("one-start", 1+4*(q+1)+2*sqrt(A0) <= n and p*g < 1
                      and 24*q*sqrt(g) <= .001*log(A0) and 3e5*A0**(-.249) < .01)



def transport(x, source, target):
    return [sum(dot(x, a)*b[i] for a, b in zip(source, target)) for i in range(len(x))]


def lifting():
    # Simulate the partial isometry in Section 6, complete it, and replay
    # every answer. Test span membership against the unprojected seeds.
    for q in range(1, 6):
        for trial in range(5):
            n = (q+1)**2+5
            diagonal = [1.2] + [((i-1) % (q+1))/q for i in range(1, n)]
            physical, hidden, seeds, transcript = [], [], [], []
            x = unit(normal(n))
            for step in range(q+1):
                g = normal(n)
                seeds.append(g)
                coeff = mv(physical, x)
                xp = [a-b for a, b in zip(x, transport(x, physical, physical))]
                z = transport(x, physical, hidden)
                if dot(xp, xp) > 1e-20:
                    w = fresh(g, hidden)
                    z = [a+sqrt(dot(xp, xp))*b for a, b in zip(z, w)]
                    hidden.append(w)
                    physical.append(unit(xp))
                check("isometry", close(dot(x, x), dot(z, z)) and
                      all(close(a, b) for a, b in zip(coeff, mv(hidden, z))))
                if step == q:
                    break
                y = [a*b for a, b in zip(z, diagonal)]
                yp = [a-b for a, b in zip(y, transport(y, hidden, hidden))]
                if dot(yp, yp) > 1e-20:
                    physical.append(fresh(normal(n), physical))
                    hidden.append(unit(yp))
                reply = transport(y, hidden, physical)
                transcript.append((x, reply))
                x = unit([a + (0. if trial == 0 else .3*b)
                          for a, b in zip(reply, normal(n))])
            span = []
            for g in seeds:
                col = g
                for _ in range(q+1):
                    span.append(fresh(col, span))
                    col = [a*b for a, b in zip(col, diagonal)]
            check("lifted-output", close(sum(dot(z, v)**2 for v in span), 1))
            while len(hidden) < n:
                physical.append(fresh(normal(n), physical))
                hidden.append(fresh(normal(n), hidden))
            for x, reply in transcript:
                z = transport(x, physical, hidden)
                y = [a*b for a, b in zip(z, diagonal)]
                check("transcript-replay", all(close(a, b) for a, b in
                                                zip(reply, transport(y, hidden, physical))))


if __name__ == "__main__":
    matrices()
    polynomials()
    interpolation()
    wishart()
    regimes()
    lifting()
    for name in sorted(counts):
        print(f"{name:26} {counts[name]:7d}")
    print(f"PASS {sum(counts.values())} finite checks in {len(counts)} groups")

