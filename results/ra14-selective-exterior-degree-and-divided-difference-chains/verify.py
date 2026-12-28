"""Deterministic finite checks for PROOF.md. No statistical claims."""
import sys
if not __debug__:
    sys.exit(2)

import math as m
import random
from fractions import Fraction as F
from itertools import permutations
from collections import Counter

rng = random.Random(331410)
checks = Counter()


def check(group, ok):
    if not ok:
        raise AssertionError((group, checks[group]))
    checks[group] += 1


def near(x, y, tol=1e-8):
    return abs(x-y) <= tol * (1+abs(x)+abs(y))


def tr(a):
    return list(map(list, zip(*a, strict=True)))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def mm(a, b):
    cols = tr(b)
    return [[dot(row, col) for col in cols] for row in a]


def mv(a, x):
    return [dot(row, x) for row in a]


def diag(v):
    return [[x if i == j else 0 for j in range(len(v))] for i, x in enumerate(v)]


def eye(n):
    return diag([1]*n)


def add(a, b, c=1):
    return [[x+c*y for x, y in zip(u, v, strict=True)] for u, v in zip(a, b, strict=True)]


def inv(a):
    n = len(a)
    w = [u[:] + v for u, v in zip(a, eye(n))]
    for j in range(n):
        i = max(range(j, n), key=lambda t: abs(w[t][j]))
        w[i], w[j] = w[j], w[i]
        w[j] = [x/w[j][j] for x in w[j]]
        for i in range(n):
            if i != j:
                w[i] = [x-w[i][j]*y for x, y in zip(w[i], w[j])]
    return [row[n:] for row in w]


def det(a):
    n = len(a)
    return sum((-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
               * m.prod(a[i][p[i]] for i in range(n)) for p in permutations(range(n)))


def gram(a):
    return mm(tr(a), a)


def gaussian(r, c):
    return [[rng.gauss(0, 1) for _ in range(c)] for _ in range(r)]


def equal(a, b, tol=1e-8):
    return all(near(x, y, tol) for u, v in zip(a, b, strict=True)
               for x, y in zip(u, v, strict=True))


def orth(cols):
    result = []
    for col in cols:
        v = col[:]
        for _ in range(2):
            for u in result:
                alpha = dot(v, u)
                v = [x-alpha*y for x, y in zip(v, u)]
        length = m.sqrt(dot(v, v))
        if length > 1e-10:
            result.append([x/length for x in v])
    return result


def eigen(a):
    """Jacobi rotations, sorted from largest to smallest."""
    a = [row[:] for row in a]
    n = len(a)
    v = eye(n)
    for _ in range(80*n*n):
        if n == 1:
            break
        i, j = max(((i, j) for i in range(n) for j in range(i)),
                   key=lambda ij: abs(a[ij[0]][ij[1]]))
        if abs(a[i][j]) < 1e-13:
            break
        t = .5*m.atan2(2*a[i][j], a[i][i]-a[j][j])
        c, s = m.cos(t), m.sin(t)
        rot = eye(n)
        rot[i][i] = rot[j][j] = c
        rot[j][i], rot[i][j] = s, -s
        a = mm(tr(rot), mm(a, rot))
        v = mm(v, rot)
    order = sorted(range(n), key=lambda j: -a[j][j])
    return [a[i][i] for i in order], tr([tr(v)[i] for i in order])


def cheb(d, x):
    a, b = 1, x
    for _ in range(d):
        a, b = b, 2*x*b-a
    return a


def fejer(l, x):
    return (1-cheb(l, 1-2*x))/(2*l*l*x) if x else 1


def polynomials():
    for l in range(1, 25):
        for i in range(-10, 81):
            x = F(i, 80)
            j = fejer(l, x)
            check("Fejer", j >= 1 if x <= 0 else 0 <= j <= min(1, 1/(l*l*x)))
            if x >= 0:
                check("warm graph", x*j*j <= F(1, l*l))
        for u in (.003, .13, .7, 1.):
            a = 1+2*u*u
            nodes = [(1+m.cos(j*m.pi/l))/2 for j in range(l+1)]
            weights = [m.prod((a-y)/(x-y) for y in nodes if y != x) for x in nodes]
            check("cardinal", near(sum(map(abs, weights)), cheb(l, 2*a-1)))
            check("growth", sum(map(abs, weights)) <= m.exp(3*l*u)*(1+1e-10))
            for j, b in enumerate(nodes):
                x = 1-b
                tau = 1+u*u
                alpha = (a*a-tau*tau)/(tau*tau-b*b)
                check("cone weight", alpha+1e-10 >= u*u/(2*(u*u+x)))
                check("node spacing", x+1e-12 >= (j/l)**2)
                h = m.ceil(1/u)
                check("weighted node", (j+1)*fejer(h, x)**4/alpha <= 8*(1+l*u))
    # Every circuit is linear in old columns with one scalar shift per query.
    for k in (1, 2, 3, 4):
        for q in range(1, 10):
            width = k+2
            coeff = [[rng.randint(-3, 3) for _ in range(width+i)] for i in range(q)]
            transform = [[rng.randint(-3, 3) for _ in range(k)] for _ in range(width+q)]
            spike = [[rng.randint(-4, 4) for _ in range(width)] for _ in range(k)]
            values = []
            for z in range(k*q+2):
                cols = eye(width)
                for c in coeff:
                    cols.append([z*x for x in mv(tr(cols), c)])
                values.append(det(mm(spike, mm(tr(cols), transform))))
            for _ in range(q+1):
                values = [b-a for a, b in zip(values, values[1:])]
            check("exterior degree", not any(values))


def wishart():
    for n in range(5, 9):
        for k in (1, 2):
            r = n-k
            x = gaussian(n, r)
            h = mm(x, tr(x))
            # Orthogonal adaptive queries and actual Schur factor removal.
            queries = []
            residual = h
            known = [[0]*n for _ in range(n)]
            direction = gaussian(1, n)[0]
            for t in range(1, min(4, r)):
                v = orth(queries+[direction])[-1]
                queries.append(v)
                response = mv(h, v)
                a = mv(residual, v)
                pivot = dot(a, v)
                col = [[z/m.sqrt(pivot)] for z in a]
                known = add(known, mm(col, tr(col)))
                residual = add(h, known, -1)
                check("Schur completion", equal(mm(known, tr(queries)), mm(h, tr(queries))))
                direction = [y+v0*v0 for y, v0 in zip(response, v)]
                frame = orth(queries+eye(n))
                hh = mm(frame, mm(h, tr(frame)))
                j = [row[:t] for row in hh[:t]]
                b = [row[:t] for row in hh[t:]]
                y = mm(b, inv(j))
                schur = add([row[t:] for row in hh[t:]], mm(y, tr(b)), -1)
                eigenvalues, basis = eigen(schur)
                q = [row[-k:] for row in basis]
                c = gram(mm(tr(y), q))
                graph = [[-a for a in row] for row in mm(tr(y), q)]+q
                check("kernel graph", equal(mm(hh, graph), [[0]*k for _ in range(n)]))
                check("graph Gram", equal(gram(graph), add(eye(k), c)))
                check("pdet", near(det(gram(x)), det(j)*m.prod(eigenvalues[:-k])*det(add(eye(k), c)), 1e-6))
                alpha = 2.75
                prior = add(eye(k), c, 1+alpha)
                update = mm(tr([q[0]]), [q[0]])
                ratio = det(add(prior, update, alpha))/det(prior)
                check("information increment", near(ratio, 1+alpha*dot(q[0], mv(inv(prior), q[0]))))
                check("shorting", equal(mm(y, j), b))
            # Inverse diagonal and actual squared column distance.
            cols = tr(x)
            proj = orth(cols[1:])
            dist = dot(cols[0], cols[0])-sum(dot(cols[0], u)**2 for u in proj)
            check("distance", near(dist, 1/inv(gram(x))[0][0]))
    for k in (1, 2, 3):
        p, nu = k+6, 9
        beta = 1+nu/k
        z = gaussian(p, k)
        weights = [rng.random()*10 for _ in range(p)]
        def form(y, b):
            return mm(tr(y), mm(diag([1+b*w for w in weights]), y))
        d, e = form(z, 1), form(z, beta)
        ei = inv(e)
        q = tr(orth(tr(z)))
        f, g = inv(form(q, beta)), inv(form(q, 1))
        for i, w in enumerate(weights):
            v = mv(ei, z[i])
            trace = sum(ei[j][j] for j in range(k))
            divergence = trace-(1+beta*w)*(dot(v, v)+dot(z[i], v)*trace)
            score = nu*(1+w)*dot(v, mv(inv(d), z[i]))
            numeric = 0.
            for j in range(k):
                def field(t):
                    y = [row[:] for row in z]
                    y[i][j] += t
                    return (det(form(y, 1))/det(d))**(nu/2)*mv(inv(form(y, beta)), y[i])[j]
                numeric += (field(1e-5)-field(-1e-5))/2e-5
            check("Gaussian divergence", near(divergence+score, numeric, 1e-6))
            check("angular score", w*dot(mv(f, q[i]), mv(g, q[i])) <= 1/beta+1e-9)


def haar_coupling():
    for n in (9, 14):
        hidden, physical, starts = [], [], []
        d = [1.4]*2+[i/n for i in range(n-2)]
        v = gaussian(1, n)[0]
        history = []
        def expose(v, source, target):
            coeff = [dot(v, x) for x in source]
            residual = [z-sum(a*x[j] for a, x in zip(coeff, source)) for j, z in enumerate(v)]
            size = m.sqrt(dot(residual, residual))
            if size > 1e-9:
                fresh = gaussian(1, n)[0]
                if source is physical:
                    starts.append(fresh)
                target.append(orth(target+[fresh])[-1])
                source.append([x/size for x in residual])
                coeff.append(size)
            return mv(tr(target), coeff)
        for t in range(4):
            x = expose(v, physical, hidden)
            y = [a*b for a, b in zip(x, d)]
            w = expose(y, hidden, physical)
            history.append((v, w))
            v = [a+b*b for a, b in zip(v, w)] if t % 2 else w
            check("Haar isometry", equal(gram(tr(hidden)), eye(len(hidden))))
            check("Haar isometry", equal(gram(tr(physical)), eye(len(physical))))
            powers = [[a*b**j for a, b in zip(g, d)] for g in starts for j in range(t+2)]
            span = orth(powers)
            for u in hidden:
                check("prefix inclusion", near(sum(dot(u, b)**2 for b in span), 1))
        rot = mm(tr(orth(physical+eye(n))), orth(hidden+eye(n)))
        actual = mm(rot, mm(diag(d), tr(rot)))
        for v, w in history:
            check("Haar replay", equal([mv(actual, v)], [w]))



def mul(a, b):
    c = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def evaluate(p, x):
    acc = F(0)
    for c in reversed(p):
        acc = acc*x+c
    return acc


def divided(p, x, order):
    for _ in range(order):
        q = [F(0)]*max(1, len(p)-1)
        for i in reversed(range(1, len(p))):
            q[i-1] = p[i]+(x*q[i] if i < len(q) else 0)
        p = q
    return p


def finite_spectrum():
    for lambdas, quotas, k in [
        ([11, 11, 11, 8, 7, 0], [3, 0, 0, 0], 3),
        ([9, 9, 7, 7, 7, 4, 3], [3, 4, 0, 0], 4),
        ([9, 8, 8, 6, 6, 6, 2, 0], [2, 3, 3, 0, 0], 5),
        ([7, 7, 6, 5, 5, 3, 1], [2, 1, 2, 0, 0], 5),
        ([5, 4, 3, 3, 2, 1], [1, 1, 1, 0, 0], 3),
    ]:
        n = len(lambdas)
        nodes = sorted(set(lambdas), reverse=True)
        r = dict(zip(nodes, quotas, strict=True))
        g = [F(rng.randint(1, 10)) for _ in lambdas]
        powers = [g]
        for _ in nodes:
            powers.append(mv(diag(lambdas), powers[-1]))
        check("distinct nodes", det(mm(powers[:-1], tr(powers[:-1]))) > 0)
        full = [F(1)]
        for x in nodes:
            full = mul(full, [-x, 1])
        check("annihilator", mv(tr(powers), full) == [0]*n)
        for x in nodes:
            p = [F(1)]
            for y in nodes:
                if x != y:
                    p = mul(p, [F(-y, x-y), F(1, x-y)])
            v = mv(tr(powers[:-1]), p)
            check("spectral weights", dot(v, v) == sum(a*a for a, b in zip(g, lambdas) if b == x))
        extras = {(x, i): [F(rng.randint(-100, 100)) for _ in lambdas]
                  for x in nodes for i in range(1, r[x])}
        polys = {}
        for x in nodes:
            p = [F(1)]
            for y in nodes:
                if y != x:
                    for _ in range(max(1, r[y])):
                        p = mul(p, [F(-y, x-y), F(1, x-y)])
            for j in range(r[x]):
                polys[x, j] = p
                p = mul(p, [-x, 1])
        degree = max(map(len, polys.values()))-1
        check("chain budget", degree <= len(nodes)+sum(quotas)-1)
        K = F(0)
        for (x, j), p in polys.items():
            for (y, i), v in extras.items():
                quotient = divided(p, y, i)
                vals = [evaluate(quotient, b) for b in nodes]
                if i <= j:
                    check("divided roots", vals == [int(i == j and x == y == b) for b in nodes])
                else:
                    K += max(map(abs, vals))*sum(map(abs, v))
                rule = divided([F(0)]+p, y, i)
                for b in nodes:
                    check("product rule", evaluate(rule, b) ==
                          b*evaluate(quotient, b)+evaluate(divided(p, y, i-1), y))
        b0 = F(1, 100000*(1+sum(quotas))**2)
        a0 = b0*F(min(x for x in nodes if x), 10000*max(nodes))
        eta = a0/(1+K)
        chain = [g]
        for t in range(degree):
            value = mv(diag(lambdas), chain[-1])
            for (y, i), v in extras.items():
                if i <= t+1:
                    factor = eta**i*m.comb(t, i-1)*y**(t-i+1)
                    value = [a+factor*b for a, b in zip(value, v)]
            chain.append(value)
        total = F(0)
        selected = []
        for (x, j), p in polys.items():
            computed = [u/eta**j for u in mv(tr(chain[:len(p)]), p)]
            target = g if not j else extras[x, j]
            target = [a if b == x else 0 for a, b in zip(target, lambdas)]
            exact = [evaluate(p, b)*a for b, a in zip(lambdas, g)]
            for (y, i), v in extras.items():
                q = divided(p, y, i)
                exact = [z+eta**i*evaluate(q, b)*a for z, b, a in zip(exact, lambdas, v)]
            check("one-chain evaluation", computed == [z/eta**j for z in exact])
            total += sum((a-b)**2 for a, b in zip(computed, target))
            if j < lambdas.count(x) and len(selected) < k:
                selected.append(computed)
        check("chain error", total <= a0*a0)
        basis = orth([[float(x) for x in v] for v in selected])
        check("chain rank", len(basis) == k)
        perp = add(eye(n), mm(tr(basis), basis), -1)
        residual = eigen(mm(perp, mm(diag(lambdas), perp)))[0][0]
        check("chain residual", residual <= lambdas[k]*(1.01**2)+1e-10)


def rectangular():
    for m0, n in [(2, 2), (3, 7), (8, 4), (7, 7)]:
        N = min(m0, n)
        for k in range(1, N):
            for rank in sorted({0, max(0, k-1), k, N}):
                left = orth(gaussian(m0, m0))
                right = orth(gaussian(n, n))
                sigmas = [N-i if i < rank else 0 for i in range(N)]
                a = mm(tr(left[:N]), mm(diag(sigmas), right[:N]))
                M = gram(a) if n <= m0 else gram(tr(a))
                starts = gaussian(min(k+1, N), N)
                cols = starts[:]
                frontier = starts
                for _ in range(N):
                    frontier = [mv(M, v) for v in frontier]
                    cols.extend(frontier)
                basis = orth(cols)
                compressed = mm(basis, mm(M, tr(basis)))
                vals, vecs = eigen(compressed)
                check("Ritz value", near(vals[k], sigmas[k]**2, 1e-6))
                z = mm(tr(vecs)[:k], basis)
                if m0 < n:
                    z = mm(z, a)
                z = orth(z+eye(n))[:k]
                check("right basis", equal(mm(z, tr(z)), eye(k)))
                res = mm(a, add(eye(n), mm(tr(z), z), -1))
                check("rectangular residual", near(eigen(gram(res))[0][0], sigmas[k]**2, 1e-6))
                for eps in (1e-12, .0001, .2, .499999):
                    s = m.sqrt(eps)
                    X = N/k
                    L = 1+m.log(X)
                    F0 = k/s*m.log1p(X*s)
                    check("polynomial rate", F0 >= m.log(2)*min(N, k/s)-1e-10)
                    check("saturation", F0 <= min(N, k*L/s)+1e-10)
                    delta = eps/4
                    check("scale conversion", (1+2*delta)/(1-delta) <= (1+eps)**2)


def scalar_limits():
    for X in (2, 20, 512, 10**5, 10**10, 10**60):
        for s in (1e-16, 1e-8, .03, .15, .55, .7071067):
            if s*X <= 1:
                continue
            delta = s*s/4
            d = m.ceil(20*(1+m.log(X))/s)
            check("Ritz filter", 4*d*m.sqrt(delta)-m.log(4) >= m.log(X/delta))
            check("Chebyshev threshold", 2*d*m.sqrt(delta)-m.log(4) >=
                  m.log((1+delta)*(2+X)/delta))
            for ratio in (1, 2, 4, 100, 10**8):
                t = ratio*delta
                # Stable even if 1+t rounds to one.
                check("surrogate majorant", 4*d*m.asinh(m.sqrt(t))-m.log(4) >=
                      m.log((1+t)*(2+X)/delta))
            check("block charges", 1024*(2*d+1)+1 <= 1e5*(1+m.log(X))/s)
    for logx in (1000, 1001, 2000, 10000, 10**9):
        check("dimension", .044+5*m.exp(-.99*logx)+4*m.exp(-.2*logx) < 1)
        check("Gram failure", 1e-4+2*m.exp(-.07*logx)+m.exp(-.99*logx) < .01)
        check("filter degree", m.log(.011*logx) <= .01*logx)
        check("near nodes", m.log(200)-.15*logx < -.10*logx)
        check("far nodes", m.log(200)+(1.01-9.5*.36)*logx < -.10*logx)
        check("det interpolation", 3*.011*logx-.10*logx < 0)
        check("selective depth", 2e-6+10/logx <= .011)
    for logR in (110, 125, 1000, 10**6):
        w = 2+1e-6*logR
        check("full block", m.log(64*(1+logR)*(1+w))+6*w-logR < m.log(.01))
    for j in (1, 5, 30, 100, 10**9):
        check("small edge", (m.log(4)-39)*(j+1)/2+4*j < m.log(.001))
        check("Haar cap", -2*j+.5*m.log(j)-m.log(2*m.sqrt(2*m.pi)) >= -4*j)
        L0 = m.ceil(64*m.log(100*j))
        check("quota probability", j*(m.exp(-.3*L0)+m.exp(-L0/4)) < .001)
        check("quota charges", 2*(2*j+2*(19+6*L0)*j) < 1e4*j*m.log(100*j))
        check("prefix failure", j**1.5*1e-5/(1+j)**2 < .001)
    check("constant accuracy", .001+4*4095*(1e-7+2*m.exp(-100)) < .25)
    check("posterior", .002+4*.006/.8 < .25)
    check("warm threshold", 400-53 > .8*401)
    check("warm charges", 2/400+2*m.exp(-700) < .006)
    check("gap", 800-50 >= m.log(4))
    check("norm net", 3*m.log(9)-16 < m.log(.001/2))
    check("sketch union", 4*m.exp(2*(m.log(17)-256/20))+4*m.exp(512*(2*m.log(17)-10)) < .001)


def promise_bounds():
    for k in (2, 4, 8, 32, 127, 4096, 10**6):
        N, D = k**3, k*k
        for s in (1/k, 1/(k*k)):
            U = min(N, k*(1+m.log(N/k))/s)
            check("promise gap", near(min(U, k*D), U))
            check("plateau scale", s <= k/D)
            if s == 1/(k*k):
                check("linear block cap", near(min(U, k*D), N))
            check("chain innovation", k+1+1+k+k <= 4*k+2)
            check("plateau charges", k+1+2*D+2*(D+k-1)+k <= 10*(D+k))
    for logR in (111, 130, 350, 600):
        for logD in (111, 150, 400, 600):
            D, R = m.exp(logD), m.exp(logR)
            for s in (.1, 1e-10, 1e-45, 1e-105, 1e-245):
                d = m.exp(-110)*min(R, D, (1+logR)/s)
                u = min(1., max(s, 100*logR/R, 100*logR/D))
                d0 = d+2*(m.ceil(1/u)-1)
                check("full promise nodes", d0 <= .002*min(D, R) and d0+2 <= D)
                check("full promise growth", d0*u <= 2+1e-6*logR)
    for logX in (1000, 1700, 3000):
        for k in (1, 10, 100, 10000):
            if m.log(1025*k) > .01*logX:
                continue
            for D in (10**7, 10**20, 10**100, 10**200):
                for s in (.6, .01, 1e-11, 1e-75, 1e-220):
                    q = 1e-6*min(D, k*(1+logX)/s)
                    u = min(1., max(s, k*logX/D))
                    d = q+10*k*(m.ceil(1/u)-1)
                    check("selective promise nodes", d <= .011*D and d+2 <= D)
                    check("selective promise growth", d*u <= .011*k*logX)


if __name__ == "__main__":
    polynomials()
    wishart()
    haar_coupling()
    finite_spectrum()
    rectangular()
    scalar_limits()
    promise_bounds()
    for group, number in sorted(checks.items()):
        print(f"{group} {number}")
    print(f"PASS {sum(checks.values())} checks in {len(checks)} groups")

