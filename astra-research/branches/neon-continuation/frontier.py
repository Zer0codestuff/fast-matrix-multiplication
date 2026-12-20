"""Exact parameter, embedding and small promotion checks for FRONTIER.md."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random


def ln_bounds(x):
    """Rational enclosure of log(x) for x >= 1."""
    assert isinstance(x, Q) and x >= 1

    def near(y):
        assert 1 <= y <= 2
        z = (y-1)/(y+1)
        lo = 2*sum(z**i/i for i in range(1, 81, 2))
        return lo, lo + 2*z**81/(81*(1-z*z))

    k = 0
    while x > 2:
        x /= 2
        k += 1
    return tuple(a+k*b for a, b in zip(near(x), near(Q(2)), strict=True))


def check_parameters():
    y = Q(51, 2500)
    pi = ((1+y)/3, 2*(1-y)/3, y/3)
    assert sum(pi) == 1
    entropy = [sum(p*ln_bounds(1/p)[i] for p in pi) for i in (0, 1)]
    a = [(1-y)*v/3 for v in ln_bounds(Q(8))]
    b = ln_bounds(Q(10))
    tau = [(b[i]-entropy[1-i])/a[1-i] for i in (0, 1)]
    theta = [entropy[i]/a[1-i] for i in (0, 1)]
    assert Q("2.391117680724") < tau[0] <= tau[1] < Q("2.391117680725")
    assert Q("0.999988990250") < theta[0] <= theta[1] < Q("0.999988990251")
    assert a[0]-entropy[1] > Q("0.00000747")
    assert 3-tau[1]-theta[1]/2 > Q("0.1088878")
    print("2.391117680724 < tau_0 < 2.391117680725")
    print("0.999988990250 < theta_0 < 0.999988990251")
    print("3 - tau_0 - theta_0/2 > 0.1088878")


def check_roundoff_parameters():
    q = 20140
    a = ln_bounds(Q(q))
    b = ln_bounds(Q(q+2))
    h = ln_bounds(Q(27, 4))
    w = [(3*b[i]-h[1-i])/a[1-i] for i in (0, 1)]
    t = [h[i]/a[1-i] for i in (0, 1)]
    target = ln_bounds(Q(7))[0]/ln_bounds(Q(2))[1]
    assert w[1] < target
    assert t[1] < 1 and w[1]+t[1]/2 < 3
    assert 3-w[0]+t[1]/2 < Q("0.289")
    assert Q("0.192") < 3-ln_bounds(Q(7))[1]/ln_bounds(Q(2))[0]
    print("q=20140, strict Strassen budget slack, Frobenius exponent < 0.289")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def check_embedding():
    # q=8. Store vectors as A + sqrt(5) B with integer coordinates.
    # Householder reflection of the fifth coordinate to the uniform vector,
    # scaled by 20. The first four columns are perpendicular to that vector.
    vectors = []
    for group, col in product(range(2), range(4)):
        real, root = [0]*10, [0]*10
        for row in range(4):
            real[5*group+row] = 20*(col == row)-5
            root[5*group+row] = -1
        root[5*group+4] = 4
        vectors.append((real, root))

    def inner(x, y):
        a, b = x
        c, e = y
        return dot(a, c)+5*dot(b, e), dot(a, e)+dot(b, c)

    one = [1]*10
    w = [1]*5+[-1]*5

    def sign(v):
        return tuple([s*x for s, x in zip(w, u, strict=True)] for u in v)

    assert sum(w) == 0 and dot(w, w) == 10
    for i, v in enumerate(vectors):
        for u in (v, sign(v)):
            for mode in (one, w):
                assert inner(u, (mode, [0]*10)) == (0, 0)
        for j, t in enumerate(vectors):
            assert inner(v, t) == inner(sign(v), sign(t)) == (400*(i == j), 0)
    rows = [tuple(zip(*[u for u in v])) for v in vectors]
    for i, j in product(range(10), repeat=2):
        x = tuple(zip(*(v[i] for v in rows)))
        y = tuple(zip(*(v[j] for v in rows)))
        assert inner(x, y) == (400*(i == j)-40*(1+w[i]*w[j]), 0)
    print("q=8 embedding, orthogonal symbols, signed pairing and full row Gram passed")


MATCHING = """
110200 101002 011020
020110 200011 002101
020101 001120 201001
001021 010201 211000
002011 120001 100210
012100 210010 000112
012001 010120 200101
001210 121000 100012
"""


def check_matching():
    edges = [tuple(tuple(map(int, word)) for word in line.split())
             for line in MATCHING.strip().splitlines()]
    assert len(edges) == 8
    for vertices in zip(*edges, strict=True):
        assert len(set(vertices)) == 8
        assert all(Counter(v) == {0: 3, 1: 2, 2: 1} for v in vertices)
    for ids in product(range(8), repeat=3):
        triple = [edges[i][leg] for leg, i in enumerate(ids)]
        valid = all(sum(t) == 2 for t in zip(*triple, strict=True))
        assert valid == (len(set(ids)) == 1)
    print("All 512 mixed word triples checked, exactly 8 edges")
    return edges


def check_promotion():
    # n=6, q=2, d=4, ell=h=1. The inner side is 2. Each word has two
    # active symbols so sqrt(2) denominators cancel. gamma=2/4^2=1/8.
    # Use the classical 2 by 2 outer formula in (ij,jk,ki) trace order.
    edges = check_matching()
    tasks = list(product(range(2), repeat=3))
    rng = Random(378458)
    rotations = [[(rng.randrange(2), [rng.choice((-1, 1)) for _ in range(2)])
                  for _ in range(3)] for _ in edges]
    weight = (1, 1, -1, -1)
    slots = []
    for e in edges:
        assert all(sorted(t) in ([0, 1, 1], [0, 0, 2]) for t in zip(*e))
        # The coordinate for row i of A is shared by legs 2 and 0,
        # column j by legs 0 and 1, and index k by legs 1 and 2.
        slots.append([next(t for t in range(6) if e[(j-1) % 3][t] == e[j][t] == 1)
                      for j in range(3)])
    grams = [Counter() for _ in range(3)]
    covariance = [[Counter(), Counter()] for _ in range(3)]
    tensor = Counter()
    for z in product(range(4), repeat=6):
        w = prod(weight[a] for a in z)
        terms = [[], [], []]
        for task, (outer, edge, where, maps) in enumerate(zip(tasks, edges, slots, rotations)):
            digits = [(z[t]//2) ^ swap for t, (swap, _) in zip(where, maps)]
            signs = [pair[z[t]//2] for t, (_, pair) in zip(where, maps)]
            for leg in range(3):
                b = (leg+1) % 3
                row, col = 2*outer[leg]+digits[leg], 2*outer[b]+digits[b]
                # Apply JE to the column factor, E to the row factor.
                sign = (signs[leg]*signs[b]*weight[z[where[b]]]
                        * (-1)**(z[where[leg]]+z[where[b]])
                        * weight[z[edge[leg].index(2)]])
                if leg == 2:
                    sign *= w
                terms[leg].append((4*task+2*digits[leg]+digits[b], row, col, sign))
        for t, leg in enumerate(terms):
            for (i, a, b, x), (j, c, e, y) in product(leg, repeat=2):
                grams[t][i, j] += x*y
                if b == e:
                    covariance[t][0][a, c] += x*y
                if a == c:
                    covariance[t][1][b, e] += x*y
        for (_, i, j, a), (_, k, l, b), (_, u, v, c) in product(*terms):
            tensor[i, j, k, l, u, v] += a*b*c

    for gram, sides in zip(grams, covariance, strict=True):
        for i, j in product(range(32), repeat=2):
            assert gram[i, j] == (4**6//4)*(i == j)
        for side in sides:
            for i, j in product(range(4), repeat=2):
                assert side[i, j] == (8*4**6//4)*(i == j)
    for key in product(range(4), repeat=6):
        i, j, k, l, u, v = key
        assert tensor[key] == 8**3*(i == v and j == k and l == u)
    print("q=2 promotion, three full task Grams and six covariances passed")
    print("All 4096 coefficients of the 4 by 4 product passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_parameters()
    check_roundoff_parameters()
    check_embedding()
    check_promotion()
