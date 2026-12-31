#!/usr/bin/env python3
"""Checks for PROOF.md (fixed-K Kreiss matrices, sublinear dimension growth).  Standard library only.

EXACT  : rational arithmetic (Fraction) with rational enclosures of pi, e, ln 3, square roots avoided.
NUMERIC: floating point experiments on actual matrices. They illustrate the lemmas, they prove nothing.
Run:  python3 verify.py
"""
import cmath, math, random
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("run without -O: assertions are the checks")
random.seed(20261231)
def ok(kind, msg): print(f"[{kind}] {msg}")

# ---------- rational enclosures ----------
PI_LO, PI_HI = F(314159265, 10**8), F(314159266, 10**8)
def atan_inv(q, terms):  # alternating series for atan(1/q): consecutive partial sums enclose
    s, out = F(0), []
    for k in range(terms):
        s += F((-1)**k, (2*k+1)*q**(2*k+1)); out.append(s)
    return min(out[-2:]), max(out[-2:])
a5, a239 = atan_inv(5, 14), atan_inv(239, 5)
assert PI_LO < 4*(4*a5[0]-a239[1]) and 4*(4*a5[1]-a239[0]) < PI_HI
e_lo = sum((F(1, math.factorial(k)) for k in range(20)), F(0)); E_HI = e_lo + F(2, math.factorial(20))
def ln_bounds(x, terms=40):           # x > 1 rational; ln x = 2 artanh((x-1)/(x+1))
    y = F(x-1)/F(x+1); s = sum((y**(2*k+1)/(2*k+1) for k in range(terms)), F(0))
    return 2*s, 2*s + 2*y**(2*terms+1)/((2*terms+1)*(1-y*y))
LN3 = ln_bounds(F(3))
def exp_hi(x):                         # 0<=x<1/2 : e^x <= 1+x+x^2
    assert 0 <= x < F(1, 2); return 1+x+x*x
ok("EXACT", "enclosures of pi, e, ln 3")

# ---------- 1. constants of Proposition 2 ----------
sig_max = F(1, 27)                     # sigma := min(delta*(27/(50K)), 1/27)
assert 288*LN3[1] < 317                # eps = sigma/317 <= (sigma/288)/ln 3
eps = sig_max/317; dlt = sig_max/288   # largest admissible values (worst case)
three_eps = exp_hi(eps*LN3[1])         # 3^eps
# near coefficient (t = 9 l, |zeta-z| <= 3l/2)
rho = F(3, 2)/9; near_e = rho/(1-rho); assert near_e == F(1, 5)
near_gap = 9*(1-rho); assert near_gap == F(15, 2)          # |z'-z| >= 7.5 l
# far coefficient (d >= 85 l, |zeta-z| >= 2d/pi)
far_e = 9/(2*85/PI_HI - 9); assert far_e < F(1, 5)
far_gap = 2/PI_HI - F(9, 85); assert far_gap > F(53, 100)   # |z'-z| >= 0.53 d
# shares
assert all(F(j//340, j) >= F(1, 510) for j in range(680, 340*60))   # and floor(x)>=2x/3 for x>=2
a1_lo = F(1, 510)/three_eps
half_p = F(1, 2)                       # (1/2)^p >= 1/2
af_lo = half_p/three_eps
c1 = 1 - dlt/a1_lo                     # u1 >= c1*A1
cf = 1 - dlt/af_lo                     # uf >= cf*Af
assert c1 > F(934, 1000) and cf > F(999, 1000)
# remainder terms with B = 4K
two_p = F(2)/exp_hi(eps*ln_bounds(F(2))[1])                      # 2^p
r_near = (F(2)/near_gap)/(c1*4*two_p)
ln680 = ln_bounds(1+F(680, 84))[1]
assert e_lo**6 > 340                   # ln 340 < 6
p340 = F(340)*(1-6*eps)                # 340^p >= 340 (1 - eps ln 340)
r_far = (2/F(53, 100))*ln680/(cf*4*p340)
Delta = near_e/c1 + F(1, 5)/cf + r_near + r_far
assert 1-Delta > F(54, 100), float(Delta)
assert 2*c1*a1_lo > F(1, 288)          # gain beats delta: contradiction
assert (F(27, 100)**2)/2/317 > F(1, 10**4)   # Hilbert: sigma >= 0.27^2/(2K^2), eps(K) >= 1e-4/K^2
assert F(27,100)**2/2 < sig_max        # so the minimum with 1/27 is harmless at K = 1 for the bound used
assert exp_hi(eps*F(7)) < 4 and e_lo**7 > 680     # base case J < 680
ok("EXACT", f"Proposition 2 constants: 1-Delta/u1 >= {float(1-Delta):.4f} > 0.54, gain {float(2*c1*a1_lo*288):.4f} > 1")

# ---------- 2. constants of Theorem 1 ----------
tv = (F(7, 6)*2+2)*12*4                # (2.334K+2)*(12K)*(4N)^p/s
assert E_HI/4*tv < 142
assert E_HI/4*(F(7, 6)*2+2)*12*2*PI_HI < 223
ok("EXACT", f"Theorem 1 constants: {float(E_HI/4*tv):.2f} <= 142,  {float(E_HI/4*tv/4*2*PI_HI):.2f} <= 223")

# ---------- 3. resolvent identity, exact over Q(i) ----------
class G:
    __slots__ = ("a", "b")
    def __init__(s, a, b=0): s.a, s.b = F(a), F(b)
    def __add__(s, o): return G(s.a+o.a, s.b+o.b)
    def __sub__(s, o): return G(s.a-o.a, s.b-o.b)
    def __mul__(s, o): return G(s.a*o.a-s.b*o.b, s.a*o.b+s.b*o.a)
    def inv(s): n = s.a**2+s.b**2; return G(s.a/n, -s.b/n)
    def zero(s): return s.a == 0 and s.b == 0
    def __eq__(s, o): return s.a == o.a and s.b == o.b
def minv(M, one, iszero, inv, mul, sub):
    n = len(M); zero = sub(one, one)
    W = [list(r)+[one if i == j else zero for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if not iszero(W[r][c])) if iszero(W[c][c]) else c
        W[c], W[piv] = W[piv], W[c]; q = inv(W[c][c]); W[c] = [mul(q, x) for x in W[c]]
        for r in range(n):
            if r != c:
                f = W[r][c]; W[r] = [sub(x, mul(f, y)) for x, y in zip(W[r], W[c])]
    return [r[n:] for r in W]
def ginv(M): return minv(M, G(1), G.zero, G.inv, lambda x, y: x*y, lambda x, y: x-y)
def gmul(A, B):
    n = len(A); out = []
    for i in range(n):
        row = []
        for j in range(n):
            t = G(0)
            for k in range(n): t = t+A[i][k]*B[k][j]
            row.append(t)
        out.append(row)
    return out
def rq(): return F(random.randint(-9, 9), random.randint(1, 7))
def unim(): q = rq(); d = 1+q*q; return G((1-q*q)/d, 2*q/d)
for _ in range(25):
    n = 3; T = [[G(rq()/9, rq()/9) for _ in range(n)] for _ in range(n)]
    zeta, w = unim(), unim(); t, s = F(random.randint(1, 9), 5), F(random.randint(1, 9), 11)
    z, z1 = w*G(1+s), zeta*G(1+t)
    if z == z1: continue
    I = [[G(int(i == j)) for j in range(n)] for i in range(n)]
    res = lambda y: ginv([[y*I[i][j]-T[i][j] for j in range(n)] for i in range(n)])
    try: Rz, R1 = res(z), res(z1)
    except StopIteration: continue
    v = [[G(s)*x for x in r] for r in Rz]; P = [[G(t)*zeta*x for x in r] for r in R1]
    c = (z1-z).inv(); rhs = [[c*(G(t)*zeta*v[i][j]-G(s)*P[i][j]) for j in range(n)] for i in range(n)]
    L = gmul(v, P); assert all(L[i][j] == rhs[i][j] for i in range(n) for j in range(n))
ok("EXACT", "v_z P = (t zeta v_z - s P)/(z'-z) on random 3x3 matrices over Q(i)")

# ---------- 4. selection lemma, exact integers ----------
def selection(E, C, s):
    """E sorted integer positions on a circle of circumference C, pairwise cyclic distance >= s, |E|=J>=680."""
    J = len(E); J1 = J//340
    l, i0 = min(((E[(i+J1-1) % J]-E[i]) % C, i) for i in range(J))
    c2 = 2*E[i0]+l                                  # twice the centre
    dist2 = lambda p: min((2*p-c2) % (2*C), (c2-2*p) % (2*C))    # twice the distance
    E1 = {E[(i0+k) % J] for k in range(J1)}
    near = [p for p in E if dist2(p) < 170*l]; far = [p for p in E if dist2(p) >= 170*l]
    assert l >= s*(J1-1) >= s and all(dist2(p) <= l for p in E1)
    assert E1 <= set(near) and len(near) <= 170*J1 and 2*len(far) >= J and 510*J1 >= J
    return l
cnt = 0
for trial in range(60):
    J = random.choice([680, 700, 1019, 1020, 2000, 3400]); s = random.randint(1, 5); kind = trial % 6
    if kind == 0: E = [k*s for k in range(J)]; C = J*s                               # full net
    elif kind == 1: C = 10**9; E = random.sample(range(0, C//s), J); E = [x*s for x in E]
    elif kind == 2: C = 2**(J+3)*s; E = [s*2**k for k in range(J)]                    # lacunary
    elif kind == 3:                                                                  # Cantor like
        C = 3**14*s; E = [s*sum(2*((k >> b) & 1)*3**b for b in range(13)) for k in range(J)]
    elif kind == 4: C = 10**12; E = [k*s for k in range(J//2)]+[C//2+k*10**6 for k in range(J-J//2)]
    else:                                                                            # clusters of clusters
        C = 10**15; E = sorted({(random.randint(0, 9)*10**13+random.randint(0, 9)*10**9+random.randint(0, 999)*s) for _ in range(6*J)})
        E = random.sample(E, J)
    E = sorted(E); selection(E, C, s); cnt += 1
ok("EXACT", f"selection lemma on {cnt} point sets (nets, random, lacunary, Cantor, clustered)")

# ---------- 5. numerics on matrices ----------
def cinv(M): return minv(M, 1+0j, lambda x: abs(x) < 1e-300, lambda x: 1/x, lambda x, y: x*y, lambda x, y: x-y)
def mul(A, B):
    Bt = list(zip(*B)); return [[sum(x*y for x, y in zip(r, c)) for c in Bt] for r in A]
def adj(A): return [[x.conjugate() for x in c] for c in zip(*A)]
def app(A, x): return [sum(a*b for a, b in zip(r, x)) for r in A]
def nv(x): return math.sqrt(sum(abs(a)**2 for a in x))
def gauss(n): x = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)]; q = nv(x); return [a/q for a in x]
def opn(A, it=60):
    x = gauss(len(A)); H = adj(A); lam = 0
    for _ in range(it):
        x = app(H, app(A, x)); lam = nv(x)
        if lam == 0: return 0.0
        x = [a/lam for a in x]
    return math.sqrt(lam)
def resolvent(A, z): n = len(A); return cinv([[(z if i == j else 0)-A[i][j] for j in range(n)] for i in range(n)])
def kreiss(A, radii=(1e-4, 1e-3, 1e-2, 0.05, 0.2, 0.7, 2, 10), m=96):
    return max(r*opn(resolvent(A, (1+r)*cmath.exp(2j*math.pi*k/m)), 25) for r in radii for k in range(m))
def test_matrix(n, kind):
    if kind == 0: d = [cmath.exp(1j*random.uniform(-.5, .5)) for _ in range(n)]
    else: d = [cmath.exp(1j*3.0**(-k)) for k in range(n)]
    S = [[(1 if i == j else 0)+(random.gauss(0, .35) if j > i else 0)+0j for j in range(n)] for i in range(n)]
    return mul(mul(S, [[d[i] if i == j else 0j for j in range(n)] for i in range(n)]), cinv(S))

# 5a. K = 1 : sharp value 2
N2 = [[0j, 2+0j], [0j, 0j]]
assert max(r*opn(resolvent(N2, (1+r)*cmath.exp(.7j*k))) for r in (1e-3, .1, 1, 10, 1e3) for k in range(9)) <= 1+1e-9
ok("NUMERIC", f"[[0,2],[0,0]] has Kreiss constant 1 and norm {opn(N2):.6f}")

# 5b. separation step: || w1/u1 - wf/uf || >= (1 - Delta/u1)/||P||, measured Delta
worst = 9.0
for trial in range(24):
    n = random.choice([3, 5, 6]); A = test_matrix(n, trial % 2); Ah = adj(A)
    s = 10**random.uniform(-4, -2.3); l = 3*s; phi = random.uniform(-.3, .3)
    near = [phi+(k-1)*s for k in range(3)]; far = [phi+sg*(85*l+k*s*random.randint(1, 3)) for sg in (1, -1) for k in range(12)]
    P = [[9*l*cmath.exp(1j*phi)*x for x in r] for r in resolvent(A, (1+9*l)*cmath.exp(1j*phi))]; Ps = adj(P); nP = opn(P)
    x = gauss(n)
    def block(angles):
        w = [0j]*n; tot = 0
        for th in angles:
            v = [[s*q for q in r] for r in resolvent(A, (1+s)*cmath.exp(1j*th))]; vx = app(v, x); q = nv(vx)
            g = app(adj(v), [a/q for a in vx]); w = [a+b for a, b in zip(w, g)]
        return w
    w1, wf = block(near), block(far); u1, uf = nv(w1), nv(wf)
    D = nv([a-b for a, b in zip(app(Ps, w1), w1)])+u1/uf*nv(app(Ps, wf))
    lhs = nv([a/u1-b/uf for a, b in zip(w1, wf)])
    assert lhs*nP >= 1-D/u1-1e-7; worst = min(worst, lhs*nP-(1-D/u1))
ok("NUMERIC", f"separation inequality on 24 matrices, smallest slack {worst:.3f}")

# 5c. critical points and variation, 5d. sum bound and power bound
for trial in range(8):
    n = random.choice([3, 4, 5]); A = test_matrix(n, trial % 2); K = kreiss(A)
    s = 1/random.choice([20, 60, 150]); x, y = gauss(n), gauss(n); M = 4000
    Q = int(2*math.pi/s); f, r = [], []
    for k in range(M):
        z = (1+s)*cmath.exp(2j*math.pi*k/M); q = app(resolvent(A, z), x); r.append(nv(q))
        f.append(sum(a*b.conjugate() for a, b in zip(q, y)))
    for al in (0.3, 1.9):
        u = [(cmath.exp(-1j*al)*c).real for c in f]; d = [u[(k+1) % M]-u[k] for k in range(M)]
        crit = [k for k in range(M) if d[k-1]*d[k] < 0]; assert len(crit) <= 4*n-2
        occ = {int(k*Q/M) for k in crit}
        bound = sum((2.34*K+2)*max(r[k] for k in range(M) if int(k*Q/M) == a) for a in occ)
        assert sum(map(abs, d)) <= bound*(1+1e-6)
    step = max(1, math.ceil(s*M/(2*math.pi))); pts = list(range(0, M-step, step))
    assert sum(s*r[k] for k in pts) <= 4*K*len(pts)**(1-1e-4/K**2)
    B, sup = A, 0
    for _ in range(300): sup = max(sup, opn(B, 20)); B = mul(B, A)
    assert sup <= 142*K*K*n**(1-1e-4/K**2)
ok("NUMERIC", "critical points <= 4N-2, occupied-arc variation bound, resolvent sums, power bound on 8 matrices")
print("ALL CHECKS PASSED")
