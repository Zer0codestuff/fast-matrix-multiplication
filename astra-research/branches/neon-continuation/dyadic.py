"""Small exact checks of the kernel certificate in DYADIC.md."""
from fractions import Fraction as Q
from math import lcm

import numpy as np

from schatten import orientation, ref


def psd(matrix):
    """Fraction-free symmetric elimination, allowing exact zero pivots."""
    assert np.array_equal(matrix.T, matrix)
    den = lcm(*(x.denominator for x in matrix.flat))
    a = [[int(x*den) for x in row] for row in matrix]
    prev = 1
    n = len(a)
    for k in range(n):
        pivot = a[k][k]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(a[k][k+1:]):
                return False
            continue
        for i in range(k+1, n):
            for j in range(i, n):
                x = pivot*a[i][j]-a[i][k]*a[k][j]
                q, r = divmod(x, prev)
                assert r == 0
                a[i][j] = a[j][i] = q
        prev = pivot
    return True


def projector(a):
    """Project onto the column span by exact orthogonalization."""
    n = len(a)
    p = np.zeros((n, n), dtype=object)
    for v in a.T:
        x = v-p@v
        size = x@x
        if size:
            p += np.outer(x, x)/size
    assert np.array_equal(p.T, p) and np.array_equal(p@p, p) and np.array_equal(p@a, a)
    return p


def check(m, terms, c):
    """Return both Gram sums if all identities and the term bound hold."""
    assert c >= 1
    assert ref.verify_brent(m, m, m, terms) == m**6
    grams = [np.zeros((m**3, m**3), dtype=object) for _ in range(2)]
    for weight, *forms in terms:
        u, v, w = [np.array([Q(f.get(i, 0)) for i in range(m*m)],
                            dtype=object).reshape(m, m) for f in forms]
        w *= weight
        for f in (u, v, w):
            assert any(f.flat) and all(x.denominator.bit_count() == 1 for x in f.flat)
        size = (u*u).sum()*(v*v).sum()
        if not psd(c*c*np.eye(m, dtype=object)-size*(w@w.T)):
            return None
        for gram, leg, basis in zip(grams, (u, v), (w, w.T), strict=True):
            gram += np.kron(np.outer(leg, leg)/(leg*leg).sum(), projector(basis))
    return grams


def two_levels():
    # The depth-two schedule produced by schatten.py.
    codes = [0, 26, 41, 41, 26, 51, 51]

    def tensor(x, y):
        return {(2*(a//2)+b//2)*4+2*(a % 2)+b % 2: u*v
                for a, u in x.items() for b, v in y.items()}

    terms = []
    for (p, *x), code in zip(orientation(0), codes, strict=True):
        for q, *y in orientation(code):
            terms.append((p*q, *(tensor(a, b) for a, b in zip(x, y, strict=True))))
    return terms


def replay():
    assert not psd(np.array([[0, 1], [1, 0]], dtype=object))
    assert psd(np.array([[2, 0, 1], [0, 0, 0], [1, 0, 1]], dtype=object))
    for m, terms, lower, upper in [(2, orientation(0), 2611, 2612),
                                  (4, two_levels(), 3443, 3444)]:
        assert check(m, terms, Q(m)-Q(1, 1000)) is None
        grams = check(m, terms, Q(m))
        for gram in grams:
            identity = np.eye(m**3, dtype=object)
            assert not psd(Q(lower, 1000)*identity-gram)
            assert psd(Q(upper, 1000)*identity-gram)
        print(f"side {m}, R={len(terms)}, C={m}, "
              f"{lower}/1000 < each Gram norm <= {upper}/1000")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
