"""Exact check of the star widgets of result.md, section 1 (standard library only).

Widget j: K unit directions u_i, functions g_i(x) = clamp(((x-q).u_i - a eta)/(b eta), 0, 1),
d_j(x,y) = w * sum_i |g_i(x)-g_i(y)|.  Each g_i is monotone on every line, so d_j is additive
on affine segments.  Total d = |x-y| + sum_j d_j.  Parameters are rationals or 60-digit decimals.
"""
from decimal import Decimal as D, getcontext
import math, random
getcontext().prec = 60

def widgets(J, rng):
    out = []
    lip = D(1)             # Lipschitz constant of |x-y| + earlier widgets
    wmin = D(1)
    for j in range(1, J + 1):
        K = 4 * 2 ** j
        w = wmin / (D(16) * D(2) ** j * K)      # tail: sum_{i>j} K_i w_i <= w_j/8
        gap = 1 - math.cos(2 * math.pi / K)     # neighbours have inner product 1-gap
        a, b = D(1 - gap * 0.75), D(gap * 0.5)
        eta = w / (D(16) * lip)                 # background oscillation on the disc <= w/8
        q = (D(rng.random()), D(rng.random()))
        us = [(D(math.cos(2*math.pi*i/K)), D(math.sin(2*math.pi*i/K))) for i in range(K)]
        out.append((K, w, eta, q, us, a, b))
        lip += K * w / (b * eta)
        wmin = w
    return out

def dist(W, x, y):
    s = ((x[0]-y[0])**2 + (x[1]-y[1])**2).sqrt()
    for K, w, eta, q, us, a, b in W:
        for u in us:
            g = []
            for p in (x, y):
                t = ((p[0]-q[0])*u[0] + (p[1]-q[1])*u[1] - a*eta) / (b*eta)
                g.append(min(D(1), max(D(0), t)))
            s += w * abs(g[0]-g[1])
    return s

rng = random.Random(1)
W = widgets(4, rng)
for j, (K, w, eta, q, us, a, b) in enumerate(W, 1):
    P = [(q[0]+eta*u[0], q[1]+eta*u[1]) for u in us]
    rmax = max(dist(W, q, p) for p in P) / w
    sep = min(dist(W, P[i], P[k]) for i in range(K) for k in range(i)) / w
    print(f"j={j} K={K:3d} w={float(w):.2e} eta={float(eta):.2e}  max d(q,p_i)/w={float(rmax):.4f}  min d(p_i,p_k)/w={float(sep):.4f}")
    assert rmax <= D("1.25") and sep >= 2
# additivity on affine segments
worst = D(0)
for _ in range(300):
    K, w, eta, q, *_r = rng.choice(W)
    x, y = [tuple(c + eta*D(rng.uniform(-3, 3)) for c in q) for _ in range(2)]
    t = D(rng.random()); m = tuple(x[i]+t*(y[i]-x[i]) for i in range(2))
    dxy = dist(W, x, y)
    worst = max(worst, abs(dist(W, x, m)+dist(W, m, y)-dxy)/dxy)
print("relative additivity defect", float(worst)); assert worst < D(10)**-15
