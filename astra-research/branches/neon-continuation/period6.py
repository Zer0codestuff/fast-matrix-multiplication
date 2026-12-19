"""Exact period-six Strassen transfer certificate. Run with assertions enabled."""
from fractions import Fraction as Q
import gzip
import itertools
import json
from math import isqrt
from pathlib import Path
import sys

import numpy as np
from scipy.sparse import csr_matrix

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "neon-stability-theorem"))
import verify_all as ref

P = 6
S = 1 << 20
FILE = ROOT / "period6.json.gz"
DUAL = ROOT / "period6-dual.json.gz"
DUAL_WORD = (0, 0, 1, 1, 1, 1)
DEN = 1 << 24
WORDS = list(itertools.product(range(2), repeat=P))


def controller():
    terms = ref.strassen_2x2()[-1]
    orient, trans = [], []
    for level in range(P):
        for code in range(2 if level == 0 else 8):
            a, b, c = (code >> j & 1 for j in range(3))
            row = ref.apply_sym_square(terms, 2, [0, 1], [a, 1-a], [a, 1-a],
                                       [1, (-1)**b], [1, 1], [1, (-1)**c], a)
            assert ref.verify_brent(2, 2, 2, row) == 64
            assert all(wt == 1 and all(abs(x) == 1 for leg in (u, v, w) for x in leg.values())
                       for wt, u, v, w in row)
            assert max(max(len(u), len(v)) for _, u, v, w in row) == 2
            assert max(sum(g in w for _, _, _, w in row) for g in range(4)) == 4
            assert sum(len(u)+len(v)+len(w) for _, u, v, w in row) - 2*len(row) - 4 == 18
            orient.append(row)
            nxt = []
            for r in range(7):
                parity = (13, 19)[a] >> r & 1
                sb = b ^ ((108, 13)[a] >> r & 1)
                sc = c ^ ((19, 114)[a] >> r & 1)
                nxt.append(parity if level == P-1 else 2 + 8*level + parity + 2*sb + 4*sc)
            trans.append(nxt)
            # Complementing a digit sends g to g xor 3 without changing the child state.
            for r, rr in enumerate((0, 4, 3, 2, 1, 6, 5)):
                assert nxt[r] == nxt[rr]
                for x, y in zip(row[r][1:], row[rr][1:]):
                    assert any(all(x.get(i, 0) == sign*y.get(i ^ 3, 0) for i in range(4))
                               for sign in (-1, 1))
    return orient, trans


def blocks(model, word, start):
    orient, trans = model
    paths = [[], []]

    def extend(x, y):
        return [(4*i+j, a*b) for i, a in x for j, b in y.items()]

    def visit(j, state, left, right):
        if j == P:
            assert state in (0, 1)
            paths[state].append((left, right))
            return
        for r, (_, u, v, w) in enumerate(orient[state]):
            if word[j] in w:
                visit(j+1, trans[state][r], extend(left, u), extend(right, v))

    def rows(vectors):
        ids = sorted({i for vec in vectors for i, _ in vec})
        ix = {i: k for k, i in enumerate(ids)}
        indices, data, ptr = [], [], [0]
        for vec in vectors:
            for i, a in vec:
                indices.append(ix[i])
                data.append(a)
            ptr.append(len(data))
        return csr_matrix((data, indices, ptr), dtype=np.int64)

    visit(0, start, [(0, 1)], [(0, 1)])
    return [tuple(rows(vecs) for vecs in zip(*group)) for group in paths]


def integer_gram(x, weights):
    assert len(weights) == x.shape[0] and all(type(w) is int and 0 < w < 2**32 for w in weights)
    assert x.shape[0] <= 7**P and x.shape[1] <= 4**P
    assert x.has_canonical_format or all(len(set(row.indices)) == row.nnz for row in x)
    assert np.max(np.abs(x.data)) == 1
    # At most 7^6 signed summands per entry and 4^6 columns in the absolute row sum.
    assert 7**P * 4**P * 2**32 < 2**63
    weighted = x.multiply(np.array(weights, dtype=np.int64)[:, None])
    gram = (x.T @ weighted).toarray()
    absolute = abs(x).T @ np.asarray(abs(weighted).sum(axis=1)).ravel()
    assert gram.dtype == absolute.dtype == np.int64 and np.array_equal(gram.T, gram)
    return gram, absolute


def residual(gram, diag):
    """Only the proposed factor uses floating point. The residual is integral."""
    n = len(gram)
    assert len(diag) == n and all(type(d) is int and 0 < d < 2**36 for d in diag)
    gap = np.diag(diag) - gram
    assert int(np.abs(gap).max()) * S < 2**61
    proposal = gap.astype(float) * S
    proposal.flat[::n+1] -= S*S//32
    lower = np.linalg.cholesky(proposal)
    assert np.isfinite(lower).all() and np.abs(lower).max() < 2**31
    q = np.rint(lower).astype(np.int64)
    # A row norm bound controls every partial dot product, even before cancellation.
    assert int(np.abs(q).max())**2 * n < 2**63
    assert int(np.einsum("ij,ij->i", q, q).max()) < 2**61
    error = gap*S - q @ q.T
    assert int(np.abs(error).max()) * n < 2**61
    return np.abs(error).sum(axis=1) - np.abs(error.diagonal()) - error.diagonal()


def verify_block(uv, record):
    # The second weight rounds the reciprocal upward, so both Grams dominate
    # those of a single reciprocal pair. Recompute it rather than trusting it.
    left = record["w"]
    right = [(S*S + w-1)//w for w in left]
    traces, k2 = [], Q(0)
    for x, weights, diag in zip(uv, (left, right), record["d"], strict=True):
        gram, absolute = integer_gram(x, weights)
        assert max(residual(gram, diag)) < 0
        traces.append(sum(diag))
        k2 = max(k2, max(Q(int(a), d) for a, d in zip(absolute, diag)))
    return traces, k2


def lower_bound(model):
    witnesses = json.loads(gzip.decompress(DUAL.read_bytes()))
    matrix = []
    for s, row in zip(range(2), witnesses, strict=True):
        bounds = []
        for uv, vectors in zip(blocks(model, DUAL_WORD, s), row, strict=True):
            squares = []
            for x, y in zip(uv, vectors, strict=True):
                assert len(y) == x.shape[1]
                assert all(len(v) == 20 and all(type(c) is int for c in v)
                           and sum(c*c for c in v) <= DEN**2 for v in y)
                # The sparse product fits int64. Square and sum in Python integers.
                assert x.shape[1]*DEN < 2**63
                z = (x @ np.array(y, dtype=np.int64)).tolist()
                squares.append([sum(c*c for c in v) for v in z])
            total = sum(isqrt(a*b) for a, b in zip(*squares, strict=True))
            bounds.append(Q(total, DEN**2))
        matrix.append(bounds)
    (a, b), (c, d) = matrix
    target = Q("6.44342")**P
    assert min(a, b, c, d) > 0 and (target-a)*(target-d) < b*c
    print("Repeated word 001111: fixed-partition base > 6.44342")


def main():
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    model = controller()
    data = json.loads(gzip.decompress(FILE.read_bytes()))
    mats = []
    k2 = Q(0)
    for word, packet in zip(WORDS, data, strict=True):
        assert list(word) == packet["word"]
        mat = []
        for s, row in zip(range(2), packet["rows"], strict=True):
            out = []
            for uv, record in zip(blocks(model, word, s), row, strict=True):
                tr, ratio = verify_block(uv, record)
                out.append(tr)
                k2 = max(k2, ratio)
            mat.append(out)
        mats.append(mat)
    caps = [max(sum(m[s][t][side] for s in range(2)) for m in mats for t in range(2))
            for side in range(2)]
    column_base = Q(caps[0]*caps[1], S*S)
    assert column_base < Q("6.446790")**(2*P)
    rates = [ref.exact_peel2_rat([[[Q(v[side], S) for v in row] for row in m]
                                  for m in mats]) for side in range(2)]
    base = rates[0]*rates[1]
    k = Q(1 + isqrt(int(k2*10**12)), 10**6)
    assert k*k > k2
    f = Q(2049, 2048)
    effective = base * f**(4*P) * (1+k*(f**P-1))**4
    assert base < Q("6.444402")**(2*P)
    assert effective < Q("6.473303")**(2*P)
    print("Checked 256 blocks, 512 positive definite gaps, 4096 output words by symmetry")
    print("Column caps in units of 1/%d:" % S, caps, "K^2:", k2, "K upper:", k)
    print("Two-word rates:", *rates)
    print("Base < 6.444402; binary16 effective base < 6.473303")
    lower_bound(model)


if __name__ == "__main__":
    main()
