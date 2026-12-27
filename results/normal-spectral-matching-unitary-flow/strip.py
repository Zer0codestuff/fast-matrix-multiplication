"""Rigorous speed and interpolation checks for the four-channel transfer."""

from fractions import Fraction as F
from math import comb

from flint import acb, acb_mat, arb, ctx

if not __debug__:
    raise SystemExit("Run with assertions enabled")

N, R, M = 2400, 40, 300
GRID = 10**10
P = F(259774, 100000)
EPS = F(11, 10**6)
LOWER = F(103756, 100000)
UNIT = 10**6

# The first and last lists have frequencies 1,3,...,17. The middle starts at 0.
ALPHA = [127196, -62342, 6219, 163, 2041, -2288, 882, 76, 556]
BETA = [-33718, -31180, 15723, -2922, 1504, -1747, 1150, -382, 262, -217]
GAMMA = [-4854, -8562, 3124, 645, 194, -862, 508, -141, 35]
S, C, W = [F(x, UNIT) for x in (963520, 366643, -956230)]
HEIGHTS = [x-S/2 for x in (0, C, 2*S, -S-W)]
ONE = acb_mat([[int(i == j) for j in range(4)] for i in range(4)])


def ball(x):
    return arb(x.numerator)/x.denominator


def interpolate():
    def norm(coefficients, offset, j):
        return F(sum(abs(c)*(2*i+offset)**j for i, c in enumerate(coefficients)), UNIT)

    a0, a1, a2, a3 = [max(norm(ALPHA, 1, j), norm(BETA, 0, j))+norm(GAMMA, 1, j)
                       for j in range(4)]
    q1 = 1+2*a1
    q2 = q1**2+2*a2
    q3 = q1**3+6*a2*q1+2*a3
    radius = 2*max(map(abs, HEIGHTS))
    speed = F(81, 100)
    phi = (radius+2*F(65, 100))*q2+speed*q3
    tilt = radius+(2*F(35, 100)+speed)*q1
    taper = ((radius+speed*q1)*(2*a0)**2 + speed*8*a1*a0
             + 2*F(40, 100)*(2*a0*q1+2*a1))
    first = phi*F(22, 14*N)**2/8
    second = max(tilt*F(1, 10*R)**2, taper*F(1, M)**2)/8
    print("Interpolation bound in trillionths", (first+second)*10**12//1+1)
    assert first+second < EPS
    assert (S-C)**2+1/P**2 < 1 and abs(W) < 1
    assert S**2+1/P**2 > (LOWER*(1+EPS))**2


def angles(x):
    sine, cosine = zip(*[(k*x).sin_cos() for k in range(19)])

    def wave(coefficients, offset, f, g):
        values = [(2*i+offset, c) for i, c in enumerate(coefficients)]
        return (sum(c*f[k] for k, c in values)/UNIT,
                sum(c*k*g[k] for k, c in values)/UNIT)

    negative = [-a for a in sine]
    return (wave(ALPHA, 1, sine, cosine), wave(BETA, 0, cosine, negative),
            wave(GAMMA, 1, cosine, negative))


def frame(waves, scale, heights):
    (a, da), (b, db), (c, dc) = waves
    sa, ca = (scale*a).sin_cos()
    sb, cb = (scale*b).sin_cos()
    sc, cc = (scale*c).sin_cos()
    left = acb_mat([[cb, 0, -sb, 0], [0, ca, 0, -sa], [sb, 0, cb, 0], [0, sa, 0, ca]])
    inner = acb_mat([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, cc, -sc], [0, 0, sc, cc]])
    h = acb_mat([[0, 0, -db, 0], [0, 0, 0, -da], [db, 0, 0, 0], [0, da, 0, 0]])
    g = acb_mat([[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, -dc], [0, 0, dc, 0]])
    L = left*inner
    return L.transpose()*heights*L, (inner.transpose()*h*inner+g)*scale


def core(sine, cosine, tilt):
    d, g = tilt
    u = acb(sine, d*cosine)
    w = acb(cosine, -d*sine)
    Q = acb_mat([[g*cosine, u, 0, 0], [u.conjugate(), -g*cosine, 0, 0],
                 [0, 0, 0, 1], [0, 0, 1, 0]])
    dQ = acb_mat([[-g*sine, w, 0, 0], [w.conjugate(), g*sine, 0, 0],
                  [0, 0, 0, 0], [0, 0, 0, 0]])
    return Q, dQ


def node(data, pair):
    H, omega = data
    Q, dQ = pair
    D = Q*H+H*Q
    K = dQ+omega*Q-Q*omega
    quartic = K.det().real

    def limit(A):
        coeff = A.charpoly().coeffs()
        assert len(coeff) == 5 and all((-1)**i*c.real > 0 for i, c in enumerate(coeff))
        a = coeff[0].real
        b = a+quartic-(A+K).det().real
        assert b > 0
        # The discriminant is nonnegative, including at repeated roots.
        return (2*a/(b+abs(b*b-4*a*quartic).sqrt())).sqrt()

    speed = min(limit(ONE+D).lower(), limit(ONE-D).lower())
    value = int((speed*GRID).lower().floor().unique_fmpz())
    assert 0 < 100*value <= 81*GRID
    return value


def verify():
    ctx.prec = 100
    interpolate()
    heights = acb_mat([[ball(x) if i == j else 0 for j in range(4)]
                       for i, x in enumerate(HEIGHTS)])
    pi = arb.pi()
    assert arb(314159)/100000 < pi < arb(22)/7
    tilts = [(arb(i)/(10*R)).sin_cos() for i in range(R+1)]
    scales = [arb(M-j)/M for j in range(M+1)]
    sums = [0]*(R+M+1)
    prev = None
    for i in range(N+1):
        x = i*pi/(2*N)
        sine, cosine = x.sin_cos()
        waves = angles(x)
        initial = frame(waves, scales[0], heights)
        row = [node(initial, core(sine, cosine, t)) for t in tilts]
        last = core(sine, cosine, tilts[-1])
        row.extend(node(frame(waves, scale, heights), last) for scale in scales[1:])
        assert len(row) == len(sums)
        for j, v in enumerate(row):
            if prev:
                assert abs(v-prev[j])*200*N*100000 <= 65*GRID*314159
            if 0 < j <= R:
                assert abs(v-row[j-1])*10*R*100 <= 35*GRID
            elif j > R:
                assert abs(v-row[j-1])*M*100 <= 40*GRID
            sums[j] += (1 if i in (0, N) else 2)*((GRID**2+v-1)//v)
        prev = row
    total = F(max(sums), 2*N*GRID)
    print("Speed nodes", (N+1)*len(sums))
    print("Largest mean reciprocal, upper bound in billionths", total*10**9//1+1)
    assert total < P
    print("Strict lower bound", LOWER)


if __name__ == "__main__":
    verify()
