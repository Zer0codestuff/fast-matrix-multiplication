"""Certify upper rates for already checked nonnegative Gram transfers.

Run the archive's verify_all.py and period6.py first for the local Gram tests.
This file pins their data, checks the short words of the 248-term result and
verifies the improved all-length transfer inequalities with integers.
"""

from collections import Counter
from fractions import Fraction as Q
import gzip
from hashlib import sha256
import json

import numpy as np

from prefix_witness import BRANCHES, read_scheme


CERTS = BRANCHES / "neon-stability-theorem/certs"
DIGESTS = {
    "period6": "c46369becedf7fc81a12d09b41ba274a8e443b527db019c32d0c454fe1722fd0",
    "winograd_15add_p3": "fc8f418ac81f614619af2ca625bcff959dd3c8051d2ba43483ad6fac7562bd19",
    "laderman_3state_p2": "2176db3c0796f3b03b86bcef34241a8bf3ac019816c71c29b6cb8d88fbc146dd",
    "neon248_49state_peel3": "5456de9b652bf9e2ee0594f4d35d248179be2b1562f86c317a59a77dbea0f8b4",
}


def load(name):
    folder = BRANCHES / "neon-continuation" if name == "period6" else CERTS
    data = (folder / (name + ".json.gz")).read_bytes()
    assert sha256(data).hexdigest() == DIGESTS[name]
    return json.loads(gzip.decompress(data))


def sub7(a, b):
    return 7 * ((a // 7 - b // 7) % 7) + ((a % 7 - b % 7) % 7)


def coverage(data):
    _, _, w = read_scheme()
    counts = Counter()
    assert len(data["delta"]) == len(w)
    for s in range(49):
        col, row = divmod(sub7(0, s), 7)
        for r in np.flatnonzero(w[:, col, row]):
            dr, dc = data["delta"][r]
            t = ((s // 7 + dc) % 7) * 7 + (s % 7 + dr) % 7
            counts[s, t] += 1
    assert len(counts) == len(data["blocks"]) == 486
    for b in data["blocks"]:
        assert len(b["weights"]) == counts.pop((b["s"], b["t"]))
        assert all(Q(*p) > 0 for p in b["weights"])
    assert not counts


def matrices(name, data, side):
    if name == "period6":
        assert len(data) == 64
        result = [[[sum(b["d"][side]) for b in row] for row in group["rows"]]
                  for group in data]
        return np.array(result, dtype=object), 2**20
    if name == "winograd_15add_p3":
        n, count, sub = 4, 64, lambda a, b: a ^ b
    elif name == "laderman_3state_p2":
        n, count, sub = 3, 81, lambda a, b: (a - b) % 3
    else:
        n, count, sub = 49, 49, sub7
    # The archived output words are representatives under state translations.
    words = {}
    for b in data["blocks"]:
        key = tuple(b.get("word", ()))
        if key not in words:
            words[key] = np.zeros((n, n), dtype=object)
        matrix = words[key]
        i, j = b["s"], b["t"]
        assert matrix[i, j] == 0
        matrix[i, j] = sum(b[("diag_U", "diag_V")[side]])
    arrays = []
    for shift in range(n):
        perm = [sub(i, shift) for i in range(n)]
        arrays.extend(a[np.ix_(perm, perm)] for a in words.values())
    assert len(arrays) == count
    return np.array(arrays, dtype=object), data["diag_scale"]


def check_original(data, side, mats, scale):
    # All one- and two-letter totals, including the omitted short length.
    rate = Q(*data[("peel3_U", "peel3_V")[side]])
    cols = mats.sum(axis=1)
    c1 = Q(max(cols.sum(axis=1)), scale) / rate
    c2 = Q((cols @ mats.sum(axis=2).T).max(), scale**2) / rate**2
    assert c1 <= 49 * c2
    # double[b, a] is the row of column sums of mats[a] @ mats[b].
    # Fix the third letter at zero by shifting every state and digit together.
    double = cols @ mats
    exact_max = Q(0)
    for b in range(49):
        numerator = double[b] @ mats[0]
        denominator = double[0, b]
        gap = rate.numerator * scale * denominator - rate.denominator * numerator
        assert gap.min() >= 0
        for high, low in zip(numerator.max(axis=0), denominator, strict=True):
            if low:
                exact_max = max(exact_max, Q(high, low * scale))
    assert exact_max == rate
    print(f"  Original C1 {float(c1):.9f}, C2 {float(c2):.9f}, old C {float(49*c2):.9f}")


def certify(mats, scale, rate, depth):
    """Prove (rate 1^T - 1^T M_a) M_b ... >= 0 for every long enough word."""
    n = mats.shape[1]
    assert mats.shape[2] == n and mats.min() >= 0 and scale > 0
    cap = int(mats.sum(axis=1).max())
    bound = rate * scale
    # All 49 choices of the leading letter are conjugate by translations.
    leading = mats[:1] if n == 49 else mats
    rows = bound.numerator - bound.denominator * leading.sum(axis=1)
    if n == 49:
        # Speed up the largest instance. All matrix entries are nonnegative.
        # Scaling the initial rows by an integer factor preserves signs.
        peak = int(max(abs(v) for v in rows.flat))
        factor = (2**62 - 1) // (peak * cap)
        assert factor > 0 and 1 <= cap < 2**62
        rows = np.array(rows * factor, dtype=np.int64)
        mats = np.array(mats, dtype=np.int64)
    history = []
    for length in range(1, depth + 1):
        rows = rows[rows.min(axis=1) < 0]
        history.append(len(rows))
        if not len(rows):
            break
        if n != 49:
            rows = (rows @ mats).reshape(-1, n)
            continue
        # The column cap bounds every partial dot product in absolute value.
        # Floor division gives a lower bound. Positivity proofs remain sound
        # because every later right multiplier is nonnegative.
        peak = max(abs(int(rows.min())), abs(int(rows.max())))
        assert peak * cap < 2**62
        keep = []
        for pos in range(0, len(rows), 128):
            v = (rows[pos:pos + 128] @ mats).reshape(-1, n)
            keep.append(v[v.min(axis=1) < 0] // cap)
        rows = np.concatenate(keep)
    assert history[-1] == 0, history
    # A finite prefix cap valid at all lengths j < depth, including j = 0.
    constant = n * max(Q(1), Q(cap, scale) / rate) ** (depth - 1)
    return history, constant


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the certificate checks are active.")
    cases = [
        ("period6", 6, 4, Q("6.444400609"), (Q("71632.27204"), Q("71627.80342"))),
        ("winograd_15add_p3", 3, 5, Q("12.93373"), None),
        ("laderman_3state_p2", 2, 6, Q("23.752"), None),
        ("neon248_49state_peel3", 1, 10, Q("991.75"), None),
    ]
    for name, k, depth, bound, rates in cases:
        data = load(name)
        if k == 1:
            coverage(data)
            assert Q(*data["peel3_U"]) * Q(*data["peel3_V"]) < Q("998.356748")**2
        lu, lv = rates or (bound**k, bound**k)
        assert lu * lv <= bound**(2*k)
        print(f"{name}  B <= {bound}  ({float(bound):.9f})")
        for side, rate in enumerate((lu, lv)):
            mats, scale = matrices(name, data, side)
            if k == 1:
                check_original(data, side, mats, scale)
            history, constant = certify(mats, scale, rate, depth)
            print(f"  {'UV'[side]} remaining rows {history}, C approximately {float(constant):.7g}")


if __name__ == "__main__":
    main()
