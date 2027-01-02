"""Restriction of Opus-3's limit function F + 2eS (multiscale.md, Lemma 1) to the sphere e = e*.
Second order jets in (nu1,nu2,e), 50-digit Decimal, Newton from the digits printed there.
Floating check, not interval arithmetic."""
from decimal import Decimal as D, getcontext
getcontext().prec = 50
C, S_ = D('.6'), D('.8')
Q = {(1,1):(C,S_), (1,2):(C,-S_), (-1,1):(C,-S_), (-1,2):(C,S_)}
LAM, MU = D(25), (D('-.19'), D('-.17'))
R3 = range(3)
class J:
    def __init__(s, c, g=None, h=None):
        s.c, s.g, s.h = D(c), g or [D(0)]*3, h or [[D(0)]*3 for _ in R3]
    def __add__(s, o):
        o = o if isinstance(o, J) else J(o)
        return J(s.c+o.c, [s.g[i]+o.g[i] for i in R3], [[s.h[i][j]+o.h[i][j] for j in R3] for i in R3])
    def __mul__(s, o):
        o = o if isinstance(o, J) else J(o)
        return J(s.c*o.c, [s.g[i]*o.c+s.c*o.g[i] for i in R3],
                 [[s.h[i][j]*o.c+s.c*o.h[i][j]+s.g[i]*o.g[j]+s.g[j]*o.g[i] for j in R3] for i in R3])
def dphi(s):
    u = 1+s.c*s.c; r = u.sqrt(); a, b = 1/(u*r), -3*s.c/(u*u*r)
    return J(s.c/r, [a*t for t in s.g], [[a*s.h[i][j]+b*s.g[i]*s.g[j] for j in R3] for i in R3])
def end(sg, n, e):
    y, v = [J(m) for m in MU], [t*sg for t in n]
    for k in (1, 2):
        y = [y[i]+v[i] for i in (0, 1)]; q = Q[sg, k]
        d = dphi(y[0]*q[0]+y[1]*q[1])*LAM; v = [v[i]+d*q[i] for i in (0, 1)]
    return y[0]+v[0]*(e+(-2))
def F(p):
    x = [J(p[i], [D(i == j) for j in R3]) for i in R3]
    return end(-1, x[:2], x[2])+end(1, x[:2], x[2])*(-1)
def solve(A, b):
    M = [r[:]+[t] for r, t in zip(A, b)]
    for i in R3:
        k = max(range(i, 3), key=lambda r: abs(M[r][i])); M[i], M[k] = M[k], M[i]
        M[i] = [t/M[i][i] for t in M[i]]
        for r in R3:
            if r != i: M[r] = [a-M[r][i]*c for a, c in zip(M[r], M[i])]
    return [r[3] for r in M]
p = [D('.37914'), D('.09768'), D('2.3192')]
for _ in range(12):
    f = F(p)
    d = solve([f.h[0], f.h[1], [-p[2]*t for t in f.h[2]]], [f.g[0], f.g[1], f.c-p[2]*f.g[2]])
    p = [a-b for a, b in zip(p, d)]
f = F(p); h = f.h
print('zero (nu1,nu2,e) =', *['%.7f' % t for t in p], ' S* = %.7f' % (-f.g[2]/2), ' last step %.1e' % max(map(abs, d)))
d2 = h[0][0]*h[1][1]-h[0][1]**2
d3 = d2*h[2][2]-h[0][0]*h[1][2]**2-h[1][1]*h[0][2]**2+2*h[0][1]*h[0][2]*h[1][2]
print('full det Hess = %.2f  F_11 = %.5f   (multiscale.md: 327696.69, -13.97883)' % (d3, h[0][0]))
print('restricted to e = e*: trace %.5f  det %.5f ->' % (h[0][0]+h[1][1], d2), 'nondegenerate,', 'definite' if d2 > 0 else 'saddle')
