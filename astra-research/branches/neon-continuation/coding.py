"""Finite parameter and cancellation checks for CODING.md and TRADEOFF.md."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb

from frontier import ln_bounds


def parameters():
    logd = ln_bounds(Q(512))
    z = Q(4, 500)
    entropy_hi = z*ln_bounds(1/z)[1]+(1-z)*ln_bounds(1/(1-z))[1]
    rate = ln_bounds(Q(27, 4))[0]-6*entropy_hi
    assert rate > Q("0.261")*logd[1]
    assert Q(1, 512) < Q(1, 500)
    x = ln_bounds(Q(4, 3))
    log6 = ln_bounds(Q(6))
    assert 2*x[1] < min(ln_bounds(Q(27, 4))[0], log6[0])/3
    assert Q("0.26") < 3*x[0]/log6[1] < 3*x[1]/log6[0] < Q("0.5")
    print("Coded task rate above 0.261 log d, q=6 second endpoint passed")


def character(label, point):
    return (-1)**((label & point).bit_count())


def walsh():
    # Exhaust all labels in the actual alphabet. Each nonconstant
    # character sums to zero, so product sums reduce to label XOR.
    d = 512
    w = 1
    sums = [sum(character(i, x) for x in range(d)) for i in range(d)]
    for i, j in product(range(d), repeat=2):
        assert sums[w ^ i ^ (j ^ w)] == d*(i == j)
    for i in range(d):
        assert sums[w ^ i] == d*(i == w)
        assert sums[w ^ i ^ w] == d*(i == 0)
    assert sums[w] == 0
    print("All 262144 local pairings and both singleton tests passed")


def small_matching():
    # A finite instance with cap 1 per special letter. Use two cyclic
    # choices on successive groups of 3 coordinates. Their distance is
    # 28 and each mixed triple has 14 singleton positions.
    ell, cap, d = 14, 1, 4
    vertices = [[tuple(int(i % 3 == (leg+task) % 3) for i in range(3*ell))
                 for leg in range(3)] for task in range(2)]
    for leg in range(3):
        x, y = [v[leg] for v in vertices]
        assert sum(a != b for a, b in zip(x, y, strict=True)) == 2*ell > 4*cap
    for triple in product(range(2), repeat=3):
        sizes = [sum(vertices[t][j][pos] for j, t in enumerate(triple))
                 for pos in range(3*ell)]
        if len(set(triple)) == 1:
            assert sizes == [1]*(3*ell)
        else:
            assert sizes.count(2) == ell > 6*cap
            assert sum(v != 1 for v in sizes) > 12*cap

    @cache
    def ways(k, a, b):
        if k == 0:
            return 1
        return ((d-2)*ways(k-1, a, b)
                + (ways(k-1, a-1, b) if a else 0)
                + (ways(k-1, a, b-1) if b else 0))

    size = sum(comb(ell, i)*comb(ell-i, j)*(d-2)**(ell-i-j)
               for i, j in product(range(cap+1), repeat=2))
    assert size == ways(ell, cap, cap) > (d-2)**ell
    print("Two-task example, all eight triples and six distinct label words passed")
    print("Retained strings per index:", size)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parameters()
    walsh()
    small_matching()
