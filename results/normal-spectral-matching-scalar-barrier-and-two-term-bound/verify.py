"""Integer certificates for a spectral matching bound and its scalar limitation."""
from fractions import Fraction as F
from math import comb, factorial, isqrt, lcm

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def down(x):
    return x.numerator // x.denominator


def cosine(x, scale):
    return down(scale * sum((-1)**j * x**(2*j) / factorial(2*j)
                            for j in range(17)))


def kernel():
    # The polynomial P(x) on [-1,1] and integration by parts coefficients.
    p = [F(3, 16) * (F(179, 200) * (-1)**j * comb(2, j)
                    + F(7, 80) * (-1)**j * comb(3, j)) for j in range(4)]
    moment = lambda j: sum(2*c / (2*l+j+1) for l, c in enumerate(p))
    coeff = []
    for k in range(7):
        deriv = sum(c * factorial(2*l) / factorial(2*l-k)
                    for l, c in enumerate(p) if 2*l >= k)
        coeff.append(2 * (-1)**(k//2) * deriv)
    assert coeff[:2] == [0, 0]
    assert coeff[2] == -F(537, 200)
    # Absolute integral bounds for derivatives, splitting at t=5.
    mass = moment(0)
    assert 0 < mass <= F(1, 5)
    V = []
    for j in [1, 2]:
        head = (F(25, 2) + 5*j)*mass
        tail = sum(abs(coeff[k])*comb(j, a)*factorial(k+a-1)
                   / (factorial(k-1)*(k+a-1)*5**(k+a-1))
                   for k in range(2, 7) for a in range(j+1))
        V.append(head+tail)
    assert V[0] < 6 and V[1] < 8, V
    return coeff, V


def quadrature(H, T, Q, coeff):
    # t = (2i+1)/(2H). Advance sin and cos by a rounded rotation.
    R = 10**40
    D = 2*H
    N = T*H
    assert F(1, H)**33 / factorial(33) < F(1, R)
    def rotation(x):
        return (cosine(x, R), down(R * sum((-1)**j*x**(2*j+1)/factorial(2*j+1)
                                            for j in range(16))))
    c, s = rotation(F(1, D))
    a, b = rotation(F(1, H))
    # Propagated Euclidean error at most (3+8N)/R.
    assert 3+8*N < R
    assert (3+8*N)*sum(abs(coeff[k])*D**k for k in range(2, 7))*Q < R
    den = lcm(*(x.denominator for x in coeff))
    u, v, w, y, z = [int(coeff[k]*den)*D**k for k in range(2, 7)]
    weights = []
    for m in range(1, 2*N, 2):
        m2 = m*m
        num = s*((u*m2+w)*m2+z)+c*m*(v*m2+y)
        weights.append((Q*num)//(R*den*m2**3))
        c, s = (a*c-b*s)//R, (a*s+b*c)//R
    return weights


def angular_bound():
    d, H, T, Q = F(17, 32), 40, 1600, 10**14
    coeff, (v1, v2) = kernel()
    weights = quadrature(H, T, Q, coeff)
    eta = d/H
    J = -down(-F(22, 7)/eta)
    assert J*eta < F(16, 5)
    assert (F(16,5)**34 / factorial(34)) * Q < 1
    bank = [cosine(j*eta,Q) for j in range(J+1)]
    mass = F(sum(map(abs, weights)), H*Q)+F(2*T, Q)
    assert mass < F(3,2)
    # Backward costs conditional on each possible first state.
    V = [0]*(J+1)
    for weight in reversed(weights):
        V = [weight*c + min(x,y,z) for c,x,y,z in
             zip(bank,[V[0]]+V,V,V[1:]+[V[-1]])]
    # At the first midpoint the expected state is at most 1/2.
    lower = F(min(2*V[0],V[0]+V[1]), 2*H*Q**2)
    cost = (v2/8+d*v1/8)/H**2 + (eta**2/24+eta**2/8)*mass
    cost += F(4*T,Q)+2*mass/Q
    tail = abs(coeff[2])*(d/T+F(2,T*T))
    tail += sum(abs(coeff[k])/((k-1)*T**(k-1)) for k in range(3,7))
    margin = lower-cost-tail
    print("angular",J+1,len(weights),V[:2], "lower, errors, tail, margin (floor / 10^9)",
          [down(e*10**9) for e in [lower,cost,tail,margin]],flush=True)
    assert margin > F(1, 2500)
    assert [down(e*10**9) for e in [lower,cost,tail,margin]] == [
        2005946,644205,894867,466874]


# Signed coefficients of the radial obstruction with denominator 10**9.
WEIGHTS = [
    7314501481, -3981923436, -671710332, -386674612, -242324402, -174336694, -129272011,
    -106360234, -145033255, -30268107, -51424077, -35163805, -32468171, -28837336,
    -28612233, -39446602, -61091748, -7770045, -13493758, -5974119, -14762746, -27330065,
    -52365027, -3103765, -6559617, -11617836, -33829548, -561884, -1522179, -4639462,
    -22097475, -574337, 1220054, -1977407, -13043033, 163393, 1234111, -7012584, 99361,
    2137306, -1569920, -543199, 2406377, 2059923, -75885, 2776081, 4189036, 66524,
    1086097, 8058292, 14197996, 15088159, 16599746, 18432118, 19864922, 21378096,
    23235948, 22409547, -1463940, 70930, 2095455, 68267, -4200981, 87002051, -568609470,
    -190677694, 415868344, -23797058, 31084043, 18767904, 15742697, 6876473, 34742131,
    10059863, -2814532, 1400086, 4027025, 23201162, 12524298, 8115174, 5430881, 4121490,
    3071054, 1751309, 332166, 746975, 230949, -2492050, -3260408, -4072313, -5395672,
    -6982307, -8412462, -10318790, -9881881, -4240226, 11243482, -56403452, 128714683,
    94540804, -16957093, -106575366, 35769925, -16075683, -16594239, -6604231, -2996179,
    -2093608, -1518852, -1264323, -1406996, -817325, 585195, -515487, -725350, 235512,
    510308, 783550, 1118942, 2038341, 2543126, 3439549, 3452009, 3232692, -10865658,
    27607709, -25992789, -29511270, -9663422, 16805853, 19369895, -10401700, 4964116,
    1685858, 626842, 479670, 470045, 348487, 598935, 425330, -1152400
]


def frequencies():
    labels = set(range(0,560,8)) | set(range(20)) | set(range(20,50,2))
    labels |= set(range(50,90,4)) | set(range(154,173))
    labels |= set(range(317,326)) | set(range(477,486))
    return [80+i for i in sorted(labels)]


def square(p):
    z = [0]*(2*len(p)-1)
    for i, a in enumerate(p):
        for j in range(i):
            z[i+j] += 2*a*p[j]
        z[2*i] += a*a
    return z


def positive(p, depth=0):
    """Certify p(s)>0 on [0,1] via exact bisection and coefficient sums."""
    if p[0]+sum(min(x,0) for x in p[1:]) > 0:
        return 1
    assert depth < 22 and p[0] > 0 and sum(p) > 0, (depth,p[0],sum(p))
    n = len(p)-1
    left = [x << (n-j) for j,x in enumerate(p)]
    right = left.copy()
    # In-place Taylor shift by one to get 2^n p((s+1)/2).
    for i in range(n-1,-1,-1):
        for j in range(i,n):
            right[j] += right[j+1]
    return positive(left,depth+1)+positive(right,depth+1)


def tail_check(radii,T):
    # Sonin energy at 2. Bound J0(2) and J1(2) by alternating series.
    lo, hi = [], []
    for nu in [0,1]:
        partial = sum(F((-1)**k,factorial(k)*factorial(k+nu)) for k in range(10))
        lo.append(partial)
        hi.append(partial + F(1,factorial(10)*factorial(10+nu)))
    assert 0 < lo[0] < hi[0] < lo[1] < hi[1]
    assert 2*((hi[1]-lo[0]/4)**2 + F(17,16)*hi[0]**2) < F(7,10)
    # Norm bound from the energy: sqrt(x)*||(J0,J1)|| <= (1+1/(2x))*sqrt(.7).
    root = 10**8
    weighted = sum(abs(w)*(isqrt(r*root**2//80)+1)
                   for r,w in zip(radii,WEIGHTS))
    assert weighted < 19*root*10**9
    assert F(7,10)*(1+F(1,2*T))**2*19**2 < T*F(200,373)**2


def obstruction():
    radii = frequencies()
    assert len(WEIGHTS)==len(radii) and sum(WEIGHTS)==10**9
    assert min(radii)==80 and max(radii)<640
    assert sum(map(abs,WEIGHTS)) < 17*10**9
    T, D, B = 900, 36, 10**40
    tail_check(radii,T)
    # x=(i+s)/2, 0<=s<=1. Rates a=r/160. Coefficients scaled by B.
    state = [(B,0)]*len(radii)
    bins = 0
    # Residual from rounding, plus endpoint coefficients. Each component
    # of the unweighted Bessel vector has error <= 10^-12 per step.
    eps = B//10**12
    assert 10**12 * eps == B
    # For i>0 bound the Euclidean error in (h,-h'/d) at once.
    assert F(2*T*17*8,10**12)*F(373,200) < F(1,10**6)
    assert 2*F(1,10**6) + F(1,10**12) < F(1,10**5)
    # On the initial step the first error has a double zero.
    assert F(3*17,10**12) < F(1,10**9)
    assert F(17*8,10**12)*F(373,200) < F(1,10**9)
    assert 2*101*F(1,10**9)+2*F(1,10**18) < F(1,10**5)
    for i in range(2*T):
        h = [0]*(D+1)
        g = [0]*(D+1)
        for k,(r,w) in enumerate(zip(radii,WEIGHTS)):
            u,v = state[k]
            U,V = u,v
            prev = 0
            h[0] += w*u
            g[0] += w*r*v
            for n in range(1,D+1):
                un = (-r*v)//(160*n)
                if i:
                    vn = (r*(i*u+prev)-160*n*v)//(160*i*n)
                else:
                    vn = (r*u)//(160*(n+1))
                prev,u,v = u,un,vn
                U += u
                V += v
                h[n] += w*u
                g[n] += w*r*v
            # At i>0 divide the polynomial residual by i+s >= i.
            # At i=0 the recurrence is for v'+v/s directly.
            err = 3*(D+1)**2 + 4*(abs(v)+abs(u))
            if i:
                err += 4*(abs(prev)+abs(u))+(D+1)*abs(v)
            assert err < eps, (i,r,err)
            state[k] = (U,V)
        # Work with equal denominators for h and -h'/d, d=200/373.
        L = 80*200*B*10**9
        H = [c*80*200 for c in h]
        G = [c*373 for c in g]
        deficit = [-a-b for a,b in zip(square(H),square(G))]
        deficit[0] += L**2
        if not i:
            assert deficit[:2] == [0,0] and G[0] == 0
            assert sum(map(abs,G)) < 100*L
            deficit = deficit[2:]
        deficit[0] -= L**2//10**5
        bins += positive(deficit)
    assert len(radii) == 141 and bins == 3442
    print("Bessel obstruction",len(radii),"radii,",2*T,"steps,",bins,"positive cells")


if __name__ == "__main__":
    target = F(32,17)
    assert F(200,103)-target == F(104,1751)
    assert 1-target/F(200,103) == F(13,425)
    assert F(1000,527)-target == F(8,527)
    assert 1-target/F(1000,527) == F(1,125)
    assert F("2.903887")-target == F(17366079,17000000)
    assert F("2.9038872828")-target == F(43415209519,42500000000)
    assert target-F(373,200) == F(59,3400)
    assert F(22,14) < F(373,200) and F(373,200)**2 > 2
    assert 3**2 > 2 * target**2
    angular_bound()
    obstruction()
