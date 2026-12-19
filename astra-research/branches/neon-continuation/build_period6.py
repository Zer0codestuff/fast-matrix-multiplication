"""Numerical proposals for period6.py. No floating-point value is trusted on replay."""
import gzip
import json
from time import monotonic

import numpy as np
from scipy.linalg import eigvalsh

from period6 import DEN, DUAL, DUAL_WORD, FILE, S, WORDS, blocks, controller, integer_gram


def norms(x):
    return np.sqrt(np.einsum("ij,ij->i", x, x))


def normalize(x):
    return x / norms(x)[:, None]


def optimize(uv, steps, width):
    rng = np.random.default_rng(42)
    inputs = [x.astype(float) for x in uv]
    transpose = [x.T.tocsr() for x in inputs]
    vectors = [normalize(rng.normal(size=(x.shape[1], width))) for x in inputs]
    for _ in range(steps):
        forms = [x @ v for x, v in zip(inputs, vectors)]
        ratio = norms(forms[1]) / norms(forms[0])
        gradients = [t @ (y * w[:, None]) for t, y, w in zip(transpose, forms, (ratio, 1/ratio))]
        vectors = [normalize(g) for g in gradients]
    return vectors, ratio, gradients


def fit(uv):
    _, ratio, gradients = optimize(uv, 400, 16)
    left = np.ceil(S * ratio).astype(np.int64).tolist()
    right = [(S*S + w-1)//w for w in left]
    diagonals = []
    for x, w, grad in zip(uv, (left, right), gradients):
        gram, _ = integer_gram(x, w)
        d = norms(grad)
        # Inflate the dual row multipliers to a candidate primal diagonal.
        n = len(d)
        top = eigvalsh(gram / np.sqrt(np.outer(d, d)), subset_by_index=[n-1, n-1])[0]
        diagonals.append((np.ceil(d * top).astype(np.int64) + S//16).tolist())
    return {"w": left, "d": diagonals}


def packet(model, word):
    return {"word": word, "rows": [[fit(uv) for uv in blocks(model, word, s)] for s in range(2)]}


def write(path, data):
    raw = json.dumps(data, separators=(",", ":")).encode()
    with path.open("xb") as out:
        out.write(gzip.compress(raw, mtime=0))


def dual(model):
    def one(uv):
        vectors, _, _ = optimize(uv, 850, 20)
        return [(x * (DEN-1)).astype(np.int64).tolist() for x in vectors]
    return [[one(uv) for uv in blocks(model, DUAL_WORD, s)] for s in (0, 1)]


if __name__ == "__main__":
    start = monotonic()
    model = controller()
    data = []
    for word in WORDS:
        data.append(packet(model, word))
        if len(data) % 8 == 0:
            print(len(data), "words", round(monotonic()-start, 1), "s", flush=True)
    write(FILE, data)
    write(DUAL, dual(model))
