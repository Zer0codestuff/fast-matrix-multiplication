"""Fold widget of distance-charts.md in R^3 (standard library only).

d(x,y) = |x-y| + w sum_k |g_k(x)-g_k(y)|, 12 ridge functions g_k. Affine geodesics, straight.
Finds z != z' with d(p_i,z) = d(p_i,z'), i = 1,2,3, where the distance map is a local
homeomorphism near both. Then compares with the averaged map over the faces of a cube.
"""
import math, random
p = [(1., .1, 0.), (0., 1., .1), (.1, 0., 1.)]
eta, w, sig = 1e-4, 1e-2, .05
dot = lambda a, b: sum(s*t for s, t in zip(a, b))
unit = lambda a: tuple(s/math.sqrt(dot(a, a)) for s in a)
v = unit((1, 1, 1))
ys = [(2, -1, -1), (-1, 2, -1), (-1, -1, 2)]
us = []
for y in ys:
    us.append(tuple(y[i]+.5*v[i] for i in range(3)))
    us.append(tuple(-y[i]+.1*v[i] for i in range(3)))
a, b = (0., 0., 0.), tuple(eta*c for c in v)
ridges = [(u, c) for c in (a, b) for u in us]
def g(r, z):
    u, c = r
    return min(1., max(0., .5+sum(u[i]*(z[i]-c[i]) for i in range(3))/(2*sig*eta)))
def d(x, y):
    return math.dist(x, y)+w*sum(abs(g(r, x)-g(r, y)) for r in ridges)
def f(z): return [d(q, z) for q in p]
def jac(z, h=1e-8):
    J = [[0]*3 for _ in range(3)]
    for j in range(3):
        zp = list(z); zm = list(z); zp[j] += h; zm[j] -= h
        A, B = f(zp), f(zm)
        for i in range(3): J[i][j] = (A[i]-B[i])/(2*h)
    return J
def det(M):
    return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
            + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
def solve(M, r):
    D = det(M); out = []
    for j in range(3):
        N = [row[:] for row in M]
        for i in range(3): N[i][j] = r[i]
        out.append(det(N)/D)
    return out
target, z = f(a), list(b)
for _ in range(20):
    F = f(z); s = solve(jac(z), [target[i]-F[i] for i in range(3)])
    z = [z[i]+s[i] for i in range(3)]
print("|z'-z|/eta =", math.dist(z, a)/eta, " max mismatch =", max(abs(s-t) for s, t in zip(f(z), target)))
print("Jacobian determinants:", det(jac(a)), det(jac(z)))
assert math.dist(z, a) > .5*eta and max(abs(s-t) for s, t in zip(f(z), target)) < 1e-13
assert abs(det(jac(a))) > 1 and abs(det(jac(z))) > 1
# averaged map: f(x) = int_{boundary of [-1,1]^3} d(p,x) N(p) dS(p), paired grid on opposite faces
def avg(x, m=24):
    out = []
    for i in range(3):
        s = 0.
        for A in range(m):
            for B in range(m):
                q = [-1+(2*A+1)/m, -1+(2*B+1)/m]; q.insert(i, 1.)
                r = q[:]; r[i] = -1.
                s += d(q, x)-d(r, x)
        out.append(s*4/m**2)
    return out
fa, fz = avg(a), avg(z)
print("averaged map: <f(z')-f(z), z'-z>/(|z'-z| w) =", sum((fz[i]-fa[i])*(z[i]-a[i]) for i in range(3))/math.dist(z, a)/w)
rng = random.Random(3); worst = -9
for _ in range(60):
    x = [rng.uniform(-2, 2)*eta for _ in range(3)]; y = [rng.uniform(-2, 2)*eta for _ in range(3)]
    A, B = avg(x), avg(y)
    worst = max(worst, sum((A[i]-B[i])*(x[i]-y[i]) for i in range(3))/math.dist(x, y)/w)
print("averaged map: largest normalised pairing over 60 random pairs:", worst, "(negative = monotone)")
assert worst < 0
