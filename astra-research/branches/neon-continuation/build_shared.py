"""Propose one common pair of vector inputs for a six-level output word."""
import argparse
import itertools

import numpy as np
from scipy.sparse import csr_matrix

from build_period6 import normalize, norms, write
from period6 import DEN, P, ROOT, WORDS, controller


def operators(model, word):
    orient, trans = model
    groups = [[], [], [], []]

    def visit(depth, start, state, left, right):
        if depth == P:
            groups[2*start + state].append((left, right))
            return
        for r, (_, u, v, w) in enumerate(orient[state]):
            if word[depth] in w:
                visit(depth+1, start, trans[state][r], left+[u], right+[v])

    for s in range(2):
        visit(0, s, s, [], [])

    def matrix(paths):
        indices, values, ptr = [], [], [0]
        for path in paths:
            for entry in itertools.product(*(leg.items() for leg in path)):
                i, a = 0, 1
                for digit, sign in entry:
                    i, a = 4*i+digit, a*sign
                indices.append(i)
                values.append(a)
            ptr.append(len(indices))
        ids, cols = np.unique(indices, return_inverse=True)
        return ids.tolist(), csr_matrix((values, cols, ptr), dtype=float)

    rows = itertools.chain.from_iterable(groups)
    ids, ops = zip(*(matrix(side) for side in zip(*rows)))
    return ids, ops, np.array(list(map(len, groups)))


def fit(model, word, steps, width):
    ids, ops, sizes = operators(model, word)
    rng = np.random.default_rng(42)
    transpose = [x.T.tocsr() for x in ops]
    vectors = [normalize(rng.normal(size=(x.shape[1], width))) for x in ops]
    for j in range(steps+1):
        forms = [x @ y for x, y in zip(ops, vectors)]
        u, v = map(norms, forms)
        a, b, c, d = np.add.reduceat(u*v, np.cumsum(sizes)-sizes)
        rho = (a+d+np.hypot(a-d, 2*np.sqrt(b*c)))/2
        if j == steps:
            break
        # The derivative of the Perron root is proportional to this outer product.
        weights = np.repeat(np.outer([rho-d, b], [rho-d, c]).ravel(), sizes)
        vectors = [normalize(t @ (z * (weights*q)[:, None]))
                   for t, z, q in zip(transpose, forms, (v/u, u/v))]
    inputs = [[idx, (y*(DEN-1)).astype(np.int64).tolist()] for idx, y in zip(ids, vectors)]
    return rho**(1/P), {"word": word, "inputs": inputs}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--word", choices=["".join(map(str, w)) for w in WORDS])
    args = parser.parse_args()
    model = controller()
    if args.scan:
        print(sorted(((fit(model, w, 100, 8)[0], w) for w in WORDS), reverse=True)[:6])
    else:
        if not args.word:
            parser.error("specify --word or --scan")
        base, packet = fit(model, tuple(map(int, args.word)), 1500, 24)
        print(packet["word"], base)
        if args.write:
            write(ROOT / "shared6.json.gz", packet)
