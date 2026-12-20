"""Reproduce the 7x7 prefix counterexample, including its finite symmetry check.

Requires NumPy. Use --torch for an independent forward pass with CPU casts.
All coordinates printed here are one-based. The archive is read-only.
"""

import argparse
from hashlib import sha256
from itertools import permutations
from pathlib import Path

import numpy as np


ROOT = Path(__file__).resolve().parents[2]
BRANCHES = ROOT / "fmm/.local/github-fmm/astra-research/branches"
SCHEME = BRANCHES / "neon-square-hunt/7x7x7_m248_ZT.fmm"
DIGEST = "6c7b2b9e44ad586a62d50542c132aeb2f052159b7792d9908a0aa9b28becb527"
N = 7
R = 248


def read_scheme():
    data = SCHEME.read_bytes()
    assert sha256(data).hexdigest() == DIGEST
    head, *rows = data.decode("ascii").splitlines()
    assert head.split() == ["FMMQ1", "7", "7", "7", "248"] and len(rows) == R
    legs = np.zeros((3, R, N * N), dtype=np.int64)
    for r, line in enumerate(rows):
        fields = iter(map(int, line.split()))
        num, den = next(fields), next(fields)
        assert abs(num) == den == 1
        for leg in legs:
            for _ in range(next(fields)):
                index, sign = next(fields), next(fields)
                assert 0 <= index < N * N and abs(sign) == 1 and leg[r, index] == 0
                leg[r, index] = sign
        assert next(fields, None) is None
        legs[2, r] *= num
    # Trace convention U[i,l], V[l,j], W[j,i].
    return tuple(legs.reshape(3, R, N, N))


def all_row_orders(u, v, w):
    """Integer calculation of all sparse probe differences divided by t."""
    counts = np.zeros((2, N, N), dtype=np.int64)
    changes, flips = counts
    v = v.reshape(R, -1)
    hit = np.zeros((N, N, N * N), dtype=bool)
    for i in range(N):
        # For this output row, all Brent equations have the shape X.T V = I.
        x = (u[:, i, :, None] * w[:, None, :, i]).reshape(R, -1)
        assert np.array_equal(x.T @ v, np.eye(N * N, dtype=np.int64))
        for h in range(N):
            if h == i:
                continue
            for f in range(N):
                # RN_p(±1 ± t) = ±1. The affected terms lose exactly their
                # small part. The large part cancels by the Brent equations.
                mask = u[:, h, f] != 0
                lost = x[mask].T @ v[mask]
                changes[i, h] += np.count_nonzero(lost)
                flips[i, h] += np.count_nonzero(np.diag(lost) > 1)
                hit[i, h] |= np.any(lost != 0, axis=1)
    order = np.array(list(permutations(range(N))))
    a, b = np.triu_indices(N, k=1)
    totals = counts[:, order[:, a], order[:, b]].sum(axis=-1)
    touched = np.triu(np.ones((N, N), bool), 1)
    return totals, int((hit & touched[:, :, None]).any(axis=1).sum())


def exact_probe(u, v, w):
    # A = t E45 + E66, B = E55. C45 = t in exact arithmetic.
    small = u[:, 3, 4]
    big = u[:, 5, 5]
    factor = v[:, 4, 4] * w[:, 4, 3]
    assert big @ factor == 0 and small @ factor == 1
    mask = (big != 0) & (small != 0) & (factor != 0)
    assert (np.flatnonzero(mask) + 1).tolist() == [124, 130]
    assert (small[mask] * factor[mask]).tolist() == [1, 1]
    assert small[~mask] @ factor[~mask] == -1
    print("C45 / t = +1 with A66 = 0 and -1 with A66 = 1. Lost terms 124 and 130.")


def direct_casts(legs):
    """Evaluate every forward probe in the original order, without the mask."""
    import torch

    u, v, w = [torch.tensor(a, dtype=torch.float32, device="cpu") for a in legs]
    u, v = u.flatten(1), v.flatten(1)
    print("CPU PyTorch", torch.__version__)
    for dtype, p in ((torch.bfloat16, 8), (torch.float16, 11)):
        t = 2.0 ** (-p - 2)
        different = reversed_sign = total = 0
        triples = set()
        for i in range(N - 1):
            pairs = [(l, q) for l in range(N) for q in range(N * (i + 1), N * N)]
            a = torch.zeros((len(pairs), N * N), dtype=torch.float32)
            for s, (l, q) in enumerate(pairs):
                a[s, N * i + l] = t
                a[s, q] = 1
            lhs = a @ u.T
            rounded = lhs.to(dtype).float()
            rhs = v.to(dtype).float()  # All matrix-unit B probes in parallel.
            assert torch.equal(rhs, v)
            for j in range(N):
                before = (lhs * w[:, j, i]) @ rhs
                after = (rounded * w[:, j, i]) @ rhs
                expected = torch.zeros_like(before)
                expected[range(len(pairs)), [N * l + j for l, _ in pairs]] = t
                assert torch.equal(before, expected)
                if (i, j) == (3, 4):
                    assert after[pairs.index((4, 40)), 32].item() == -t
                different += int((after != expected).sum())
                reversed_sign += int(((after < 0) & (expected == t)).sum())
                total += expected.numel()
                for s in torch.where((after != expected).any(dim=1))[0].tolist():
                    triples.add((i, pairs[s][0], j))
        result = total, different, reversed_sign, len(triples)
        assert result == (352947, 8844, 13, 231)
        print(dtype, "probes, mismatches, sign flips, affected triples", result)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the certificate checks are active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--torch", action="store_true", help="also check actual BF16 and FP16 CPU casts")
    args = parser.parse_args()
    u, v, w = legs = read_scheme()
    exact_probe(*legs)
    combined = []
    for _ in range(3):
        transposed = tuple(x.transpose(0, 2, 1) for x in (v, u, w))
        for a, b, c in ((u, v, w), transposed):
            values, affected = all_row_orders(a, b, c)
            if not combined:
                assert values[:, 0].tolist() == [8844, 13] and affected == 231
                print("Original order. 8844 mismatches, 13 sign flips, 231 affected (i,l,j) triples.")
            combined.append(values)
        u, v, w = v, w, u
    totals = np.concatenate(combined, axis=1)
    assert totals.shape == (2, 30240)
    assert totals.min(axis=1).tolist() == [7912, 11]
    assert totals.max(axis=1).tolist() == [18182, 25]
    print("30240 role/order choices. Mismatches 7912 to 18182. Sign flips 11 to 25.")
    if args.torch:
        direct_casts(legs)


if __name__ == "__main__":
    main()
