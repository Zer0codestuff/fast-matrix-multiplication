"""Checks for almost-odd-existence.md (standard library only), norm |x|_1 + eps|x|_2 in R^3."""
import math, random
rng = random.Random(5); eps = .05
N = lambda x: sum(map(abs, x)) + eps*math.sqrt(sum(t*t for t in x))
def sph(r):
    g = [rng.gauss(0, 1) for _ in range(3)]; s = r/N(g); return [s*t for t in g]
add = lambda a, b, s=1.: [p+s*q for p, q in zip(a, b)]
def odd(u, z): return N(add(z, u, -1)) + N(add(z, u)) - 2*N(z)
for lam in (.1, 1e-3, 1e-6):
    z = [0, 1/(1+eps), 0]; u = [lam/(1+eps), 0, 0]
    print(f"e/r={lam:g}: defect/e at the corner = {odd(u, z)/lam:.5f}  (2/(1+eps) = {2/(1+eps):.5f})")
    assert odd(u, z)/lam > 2/(1+eps) - 1e-6
# finitely many smooth directions z_i: keep those with all |coordinates| > 0.02 and greedily thin to a net
th, lam = .25, .01
pts = []
while len(pts) < 20000:
    z = sph(1.)
    if min(map(abs, z)) > .02: pts.append(z)
net = []
for z in pts:
    if all(N(add(z, w, -1)) > th/2 for w in net): net.append(z)
def F(z, u):
    w = [max(0., th - N(add(z, zi, -1))) for zi in net]; W = sum(w); assert W > 0
    return sum(a*N(add(zi, u, -1)) for a, zi in zip(w, net))/W
odd1 = motion = 0.
for k in range(3000):
    z = sph(1.) if k % 2 else [0, 1/(1+eps), 0]
    u = sph(lam*rng.random()); t = lam*rng.random()
    odd1 = max(odd1, abs(F(z, u)+F(z, [-a for a in u])-2*F(z, [0, 0, 0]))/lam)
    zu = add(z, u, -1); ut = add(u, zu, t/N(zu))
    motion = max(motion, (F(z, ut)-F(z, u)+t)/t)
print(f"net size {len(net)}, e/r={lam}: max oddness defect of F_z /e = {odd1:.5f}; max loss of slope towards z = {motion:.3f} (2 theta-type bound {2*th/(1-lam):.3f})")
assert odd1 < .01 and motion < 2*th/(1-lam)
