"""Integer angular dynamic programs, with the paired-tail sample enclosure."""

from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from math import factorial
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled")

ROOT = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("paired", ROOT / "normal-spectral-matching-paired-tails" / "verify.py")
paired = module_from_spec(spec)
spec.loader.exec_module(paired)


def angular(H, T, half, speed, mix, start):
    paired.check_pi()
    W, error = paired.samples(H, T, speed, mix, half)
    K = paired.K
    offset = H*start
    assert offset.denominator == 1
    W = W[int(offset):]
    eta = speed/H
    states = paired.PI_HI//eta + 3
    assert (states-1)*eta < 4 and F(4**34, factorial(34)) < F(1, K)
    cos = [int(K*paired.cos_upper(j*eta)) for j in range(states)]
    V = [0]*states
    loss = F(sum(map(abs, W)), K)*(eta**2/8+F(2, K))
    for weight in reversed(W):
        V = [weight*c + (x if x <= y and x <= z else y if y <= z else z)
             for c, x, y, z in zip(cos, [V[0]]+V[:-1], V, V[1:]+[V[-1]])]
    if start:
        return error + loss - F(min(V), K*K)
    return F(V[0]+min(V[0], V[1]), 2*K*K) - error - loss


def operator_tail():
    return angular(100, 900, 573, F(100, 143), F(7, 25), F(241, 50))


def numerical():
    return angular(320, 3184, 2027, F(100000, 188026), F(553, 5000), F(0))


if __name__ == "__main__":
    tail = operator_tail()
    assert tail < F(190068, 10**6)
    assert F(190068, 10**6)+F(21, 10**7)+F(1, 10000) < F(19019, 100000)
    print("Operator tail, upper bound in billionths", tail*10**9//1+1)
    margin = numerical()
    print("Numerical radius margin in billionths", margin*10**9//1)
    assert margin > F(56, 10**8)
