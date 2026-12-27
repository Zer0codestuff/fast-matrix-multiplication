#!/usr/bin/env python3
"""Exact identities for the sharp order-three spectral matching bound."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import permutations
from math import prod
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


# Sparse polynomials over Q, with optional reductions for the example.
class Poly(dict):
    squares = {}

    def __init__(self, value=0):
        if isinstance(value, dict):
            super().__init__((k, v) for k, v in value.items() if v)
        else:
            super().__init__({(): F(value)} if value else {})

    def __add__(self, other):
        out = defaultdict(F, self)
        for k, v in Poly(other).items():
            out[k] += v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        out = defaultdict(F)
        for k, v in self.items():
            for j, w in Poly(other).items():
                mon = list(k + j)
                value = v * w
                for var, square in self.squares.items():
                    while mon.count(var) >= 2:
                        mon.remove(var)
                        mon.remove(var)
                        value *= square
                out[tuple(sorted(mon))] += value
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        return prod([self] * n, start=Poly(1))

    def sub(self, **args):
        return sum((v * prod(args.get(x, var(x)) for x in k)
                    for k, v in self.items()), Poly())

    def scalar(self):
        assert not self or set(self) == {()}
        return self.get((), F(0))


def var(name):
    return Poly({(name,): F(1)})


def variables(names):
    return tuple(map(var, names.split()))


checks = []


def identity(name, left, right):
    assert not (left - right), name
    checks.append(name)


e = F(1, 28)
h = 1 - e
p, q, a, b, c, d = variables("p q a b c d")
P = (p*(a+d) + q*(b+c))*F(1, 2)
W = (p*(a-d)**2 + q*(b-c)**2)*F(1, 4)
s, u1, u2, v1, v2 = variables("s u1 u2 v1 v2")
x = u1*v1-s*u2*v2
y = u1*v2+s*u2*v1
z = u2*v1+s*u1*v2
t = s*u1*v1-u2*v2
lengths = (u1*u1+u2*u2)*(v1*v1+v2*v2)
identity("negative determinant", x*t+y*z, s*lengths)
identity("opposite differences", (x-t)**2+(y-z)**2, (1-s)**2*lengths)
identity("common vector cofactor formula",
         (1-s*s)*(u1*v1*x*a+u1*v2*y*b+u2*v1*z*c-u2*v2*t*d),
         x*x*a+y*y*b+z*z*c+t*t*d-2*s*P.sub(p=x*t, q=y*z))
A, B, C = variables("A B C")
identity("additive gap determinant", A*(B+C-A)-B*C, -(A-B)*(A-C))
ar, ai, br, bi, cr, ci = variables("ar ai br bi cr ci")
identity("planar inner product",
         ar**2+ai**2+(br+cr-ar)**2+(bi+ci-ai)**2-br**2-bi**2-cr**2-ci**2,
         2*((ar-br)*(ar-cr)+(ai-bi)*(ai-ci)))
identity("weighted squared norm",
         (p*ar+q*br)**2+(p*ai+q*bi)**2,
         (p+q)*(p*(ar**2+ai**2)+q*(br**2+bi**2))-p*q*((ar-br)**2+(ai-bi)**2))
identity("determinant bound", (p+q)*(p*a*d+q*b*c)-p*q*(a+d-b-c)**2*F(1, 4),
         P**2-(p+q)*W)
x, t, f, g = variables("x t f g")
identity("opposite pair contribution to M",
         (x*t*(1+f+1+g)-2*x*t-x*x*f-t*t*g)*F(1, 2),
         (x-t)*(t*(g-f)-(x-t)*f)*F(1, 2))

s, u, R, z = variables("s u R z")
L = 1-s**2
B = s**2*(1-s)**2
N = u*(1+u)*(L+u)
identity("common vector threshold", 1+s*s+2*R-2*s*(s+R*(1+z))-h*L,
         e*L-2*R*(s*(1+z)-1))
identity("quadratic reduction", (1-s)**2*((s+R*(1+z))**2
         - h*(1+s*s+2*R-h))-s*z*z*R*R*(1+z),
         (1-s)**2*(-e*(h-s*s)+2*(s*(1+z)-h)*R)
         - R*R*(1+z)*(s*z*z-(1+z)*(1-s)**2))
identity("quadratic coefficient", N.sub(u=s*(1+z)-1),
         s*s*(1+z)*(s*z*z-(1+z)*(1-s)**2))
D = (27-28*s*s)*N - (1+28*u)**2*B
identity("scaled discriminant condition", D,
         784*(e*(h-s*s)*N-(e+u)**2*B))

# Collect D as a polynomial in u. Reconstruct to check the coefficients.
coef = [Poly({tuple(x for x in k if x != "u"): v
              for k, v in D.items() if k.count("u") == j}) for j in range(4)]
identity("cubic expansion", D, sum(v*u**j for j, v in enumerate(coef)))
d0, d1, d2, d3 = coef
identity("leading coefficient", d3, 27-28*s*s)
disc = d2**2*d1**2-4*d3*d1**3-4*d2**3*d0-27*d3**2*d0**2+18*d3*d2*d1*d0
Q = 945*s**4-1274*s**3-129*s**2+378*s+81
identity("cubic discriminant", disc,
         -108*s**2*(s-1)**4*(4*s-3)**2*(28*s*s-27)**2*Q)
r = var("r")
identity("quartic positivity", sum(k*r**j*(1+r)**(4-j) for j, k in
         enumerate([81, 378, -129, -1274, 945])),
         (r*r-37*r)**2+122*r*r+702*r+81)
identity("quartic coefficients", Q, sum(k*s**j for j, k in
         enumerate([81, 378, -129, -1274, 945])))
H = 28*L-2
identity("cubic at threshold, denominator cleared",
         sum(v*L**j*H**(3-j) for j, v in enumerate(coef)),
         (1-s)**4*(28*s*s-27)**2*(83*s*s+108*s+27))
identity("exceptional factorization", D.sub(s=F(3, 4)),
         F(9, 256)*(2*u-1)**2*(80*u-1))
s0, u0 = F(3, 4), F(1, 2)
assert F(1, 80) < (1-s0*s0)/(28*(1-s0*s0)-2) < u0
R0 = e*(h-s0**2)/(e+u0)
assert R0 == F(3, 112) and (1+u0)/s0-1 == 1
assert (1-s0)**2*F(3, 7) == R0

# Exact field Q(sqrt(2),sqrt(5),i sqrt(3)) in a monomial basis.
Poly.squares = {"j": -3, "v": 2, "w": 5}
j, v, w = variables("j v w")


def star(value):
    return value.sub(j=-j)


def adj(A):
    return [[star(x) for x in row] for row in zip(*A)]


def mm(A, B):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*B)] for row in A]


def eye(n):
    return [[Poly(int(i == k)) for k in range(n)] for i in range(n)]


def det(A):
    if len(A) == 1:
        return A[0][0]
    return sum((-1)**i*x*det([row[:i]+row[i+1:] for row in A[1:]])
               for i, x in enumerate(A[0]))


def charpoly(A):
    return det([[var("l")*int(i == k)-x for k, x in enumerate(row)]
                for i, row in enumerate(A)])


U = [[x*F(1, 4) for x in row] for row in
     [[Poly(2), v*w, v], [v*w, Poly(-1), -w], [v, -w, Poly(3)]]]
assert mm(U, adj(U)) == eye(3) and U == adj(U)
beta = (11+5*j)*F(1, 14)
kappa = (2-j)*F(1, 14)
lam = [Poly(F(1, 2)), beta-F(1, 2), kappa]
gaps = [[a+b for b in lam] for a in lam]
sq = [[(x*star(x)).scalar() for x in row] for row in gaps]
assert [row[:2] for row in sq[:2]] == [[1, 1], [1, F(13, 7)]]
match = [max(sq[i][k] for i, k in enumerate(perm)) for perm in permutations(range(3))]
assert min(match) == 1
E = [[x*y for x, y in zip(a, b)] for a, b in zip(U, gaps)]
C = [row[:2] for row in E[:2]]
l = var("l")
identity("full Gram polynomial", charpoly(mm(adj(E), E)), (l-h)**2*(l-F(1, 7)))
identity("compressed Gram polynomial", charpoly(mm(C, adj(C))), (l-h)*(l-F(73, 112)))
left = [[v*w*(1-j)*F(1, 4)], [Poly(1)]]
assert mm(mm(C, adj(C)), left) == [[h*x] for [x] in left]
col = [[U[i][2]*(lam[i]+var("k"))] for i in range(2)]
entry = mm(adj(left), col)[0][0]
assert entry.sub(k=1) != entry.sub(k=0)
identity("unique completion", entry, (entry.sub(k=1)-entry.sub(k=0))*(var("k")-kappa))

print(json.dumps(dict(status="PASS", polynomial_identities=len(checks),
                      cubic_discriminant_degree=max(map(len, disc)),
                      matching_permutations=len(match), matching_squared=str(min(match)),
                      gram_spectrum=["27/28", "27/28", "1/7"],
                      compressed_gram_spectrum=["27/28", "73/112"],
                      sharp_C3_squared=str(1/h)), indent=2))
