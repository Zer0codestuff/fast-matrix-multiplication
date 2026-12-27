"""Exact upper certificates. Only the two integer lists come from the earlier proof."""

import ast
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled")

BASE = Path(__file__).resolve().parents[1] / "normal-spectral-matching-below-one-point-four-nine"
S, K, B, U = 10**11, 10**17, 10**48, 10**70
PI_LO, PI_HI = F(31415926, 10**7), F(31415927, 10**7)


def check_pi():
    def atan(x):
        terms = [(-1)**j * x**(2*j+1) / (2*j+1) for j in range(13)]
        return sum(terms[:-1]), sum(terms)

    a, b = atan(F(1, 5))
    c, d = atan(F(1, 239))
    # Machin identity via two tangent doublings followed by subtraction.
    t = F(1, 5)
    for _ in range(2):
        t = 2*t/(1-t*t)
    assert (239*t-1)/(239+t) == 1
    assert PI_LO < 16*a-4*d < 16*b-4*c < PI_HI


def cos_upper(x):
    assert 0 <= x <= 4
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(17))


def samples(H, T, D, a, half_index):
    N = H*T
    assert 0 < D < 1 and 0 <= a <= 1
    c = [0, 0, -3*(1-a), 3-18*a, -45*a, 45*a]
    for e in (-4, -2, 0):
        val = sum(c[j]*(-1)**((j+e)//2)/factorial(j+e)
                  for j in range(2, 6) if j+e >= 0)
        assert val == int(e == 0)
    d = [0]*7
    for j in range(2, 6):
        d[j] += (-1)**j*c[j]
        d[j+1] += j*c[j]
    poly = [F(0)]*7
    for m, w in [(2, 1-a), (3, a)]:
        for i in range(m+1):
            poly[2*i] += (F(3, 16) if m == 2 else F(5, 32))*w*(-1)**i*comb(m, i)
    for j in range(7):
        deriv = sum(poly[l]*factorial(l)/factorial(l-j) for l in range(j, 7))
        assert d[j] == 2*(-1)**(j//2)*deriv
    mass = sum(2*poly[j]/(j+1) for j in range(7))
    assert 0 < mass <= F(1, 5)
    v2 = F(45, 2)*mass
    for j in range(2, 7):
        for l in range(3):
            v2 += abs(d[j])*comb(2, l)*factorial(j+l-1)/(
                factorial(j-1)*(j+l-1)*5**(j+l-1))
    # Start complete sine pairs at a half-integral multiple of pi.
    assert half_index % 2 and half_index*PI_LO/2 >= T
    partial = half_index*PI_HI/2 - T
    mean = 2*D*cos_upper(D*PI_LO/2)/(PI_LO*(1-D**2))
    tail = abs(d[2])*(mean/T + (partial+2)/T**2)
    tail += sum(abs(d[j])/((j-1)*T**(j-1)) for j in range(3, 7))

    assert H**33 * factorial(33) > B and 8*N < B
    def series(start):
        return sum(F((-1)**(j//2), H**j*factorial(j)) for j in range(start, 33, 2))
    co, si = int(B*series(0)), int(B*series(1))
    den = a.denominator
    for coeff in c, d:
        assert 8*N*K*sum(abs(v)*H**j for j, v in enumerate(coeff)) < B
        assert all((v*den) % 1 == 0 for v in coeff)
    cf, df = [[int(v*den)*H**j for j, v in enumerate(coeff)] for coeff in (c, d)]
    x, y = B, 0
    prev_f, prev_k = K, 0
    weights = []
    variation = 0
    for i in range(1, N+1):
        x, y = (co*x-si*y)//B, (si*x+co*y)//B
        def value(coeff, even, odd):
            n = len(coeff)-1
            top = sum(coeff[j]*i**(n-j)*(even if j%2 == 0 else odd)
                      for j in range(2, n+1))
            return (K*top)//(den*B*i**n)
        f, k = value(cf, x, y), value(df, y, x)
        weights.append(prev_f-f)
        variation += abs(k-prev_k)
        prev_f, prev_k = f, k
    error = tail + D/H**2*(F(variation+4*N, 12*K)+v2/(12*H)) + F(4*N, K)
    print("Tail and total error, upper bounds in billionths", int(10**9*tail)+1, int(10**9*error)+1)
    return weights, error


def operator():
    H, T = 48, 900
    D = F(100000, 148975)
    k, error = samples(H, T, D, F(29, 125), 573)
    data = {}
    for node in ast.parse((BASE / "verify.py").read_text()).body:
        if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name):
            key = node.targets[0].id
            if key in ("P", "Q"):
                data[key] = list(map(int, ast.literal_eval(node.value).split()))
    p, q = data["P"], data["Q"]
    assert len(p) == len(k) == H*T and len(q) == len(p)-1 and min(q) > 0
    shift, R = F(6, 100000), F(3092, 10)
    assert (shift*S).denominator == 1
    for reverse in (False, True):
        certify(p, q, k, shift, R, reverse)
    gap = -F(sum(p), S)-shift-R*error**2-D**2*F(
        12*sum(q)+6*(q[0]+q[-1])-sum(min(0, v) for v in p), 12*S*H**2)
    print("J margin in billionths", gap*10**9//1)
    assert gap > F(4, 10**6)


def quo(a, b, den):
    """Outward interval for [a,b]/den with signed integer denominator."""
    if den < 0:
        a, b, den = -b, -a, -den
    assert den > 0 and a <= b
    return a//den, -((-b)//den)


def divide(a, b, lo, hi):
    assert lo <= hi and lo*hi > 0
    l1, u1 = quo(a, b, lo)
    l2, u2 = quo(a, b, hi)
    return min(l1, l2), max(u1, u2)


def certify(p, q, k, shift, R, reverse):
    N = len(k)
    assert len(p) == len(k) == N and len(q) == N-1 and min(q) > 0
    # Shift the constant mode only, after the angular pivot test.
    # Use S*L, K*kernel. All pivot and forward-solve intervals scaled by U.
    neg = []
    inv_upper = 0
    corr_lo = corr_hi = ang_corr = add_lo = add_hi = 0

    if reverse:
        p, q, k = p[::-1], q[::-1], k[::-1]
    for i in range(N):
        left = q[i-1] if i else 0
        right = q[i] if i+1 < N else 0
        diag = (p[i]+left+right)*U
        # Integral of (i+s)^2 against (1-s) and s, times 12.
        l, r = left or right, right or left
        j = i
        if reverse:
            j, l, r = N-1-i, r, l
        angular = (12*l*r*U)//((6*j*j+4*j+1)*r+(6*j*j+8*j+3)*l)
        ap = diag+angular-ang_corr
        assert ap > 0
        ang_corr = (right**2*U**2+ap-1)//ap
        if j == 0:
            diag += int(shift*S)*U
        lo, hi = diag-corr_hi, diag-corr_lo
        assert lo <= hi and lo*hi > 0
        if hi < 0:
            neg.append(i)
        x, y = k[i]*U+add_lo, k[i]*U+add_hi
        square_lo = 0 if x <= 0 <= y else min(x*x, y*y)
        inv_upper += divide(square_lo, max(x*x, y*y), lo, hi)[1]
        sq = right**2*U**2
        corr_lo, corr_hi = divide(sq, sq, lo, hi)
        add_lo, add_hi = divide(right*U*x, right*U*y, lo, hi)
    assert len(neg) == 1 and S*R*inv_upper < -K*K*U
    print("Reverse" if reverse else "Forward", "negative pivot", neg[0],
          "Schur sum floor in billionths", (F(1, R)+F(S*inv_upper, U*K*K))*10**9//1)


def numerical_radius():
    H, T = 110, 900
    D = F(10000, 18803)
    w, error = samples(H, T, D, F(553, 5000), 573)
    eta = D/H
    states = PI_HI//eta + 3
    assert (states-1)*eta < 4 and F(4**34, factorial(34)) < F(1, K)
    cos = [int(K*cos_upper(j*eta)) for j in range(states)]
    V = [0]*states
    for weight in reversed(w):
        V = [weight*c + (x if x <= y and x <= z else y if y <= z else z)
             for c, x, y, z in zip(cos, [V[0]]+V[:-1], V, V[1:]+[V[-1]])]
    dp = F(V[0]+min(V[0], V[1]), 2*K*K)
    loss = F(sum(map(abs, w)), K)*(eta**2/8+F(2, K))
    gap = dp-error-loss
    print("Angular margin in billionths", gap*10**9//1)
    assert gap > F(12, 10**6)


if __name__ == "__main__":
    check_pi()
    operator()
    numerical_radius()
