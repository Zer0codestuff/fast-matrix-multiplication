"""Replay the row-erasure certificates with actual rounded additions on Apple GPUs."""

import argparse

import numpy as np
import torch

from erasure import N, R, certificate, intervals, orientations


def codes(first, z, b, pattern, active, p, count, rng):
    starts, length = intervals(p, pattern, abs(b).sum() == N)
    width = 1 << (p - 1)
    indices = rng.integers(0, length * width, size=(count, N))
    indices[0] = 0
    indices[1] = length * width - 1
    for l in set(range(N)) - set(active):
        indices[:, l] = 0
    # Sample without repeat by making one column injective in the batch.
    assert count <= length * width
    indices[2:, active[0]] = rng.choice(length * width - 2, count - 2, replace=False) + 1
    mantissa = width + indices % width
    exponent = starts + indices // width - (p - 1)
    x = np.ldexp(mantissa.astype(np.float32), exponent) * np.sign(pattern)
    a = np.broadcast_to(512 * z, (count, N, N)).astype(np.float32).copy()
    a[:, first, :] = x
    exact = x @ b
    assert np.array_equal(exact.astype(np.float32), exact)
    assert np.unique(exact, axis=0).shape[0] == count
    return a


def rounded_forms(inputs, forms):
    # A balanced, read-once tree, materializing each rounded level.
    level = inputs.flatten(-2).unsqueeze(-2) * forms.flatten(-2)
    while level.shape[-1] > 1:
        stop = level.shape[-1] // 2 * 2
        merged = level[..., :stop:2] + level[..., 1:stop:2]
        level = torch.cat((merged, level[..., stop:]), dim=-1) if stop < level.shape[-1] else merged
    return level[..., 0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device", choices=("cpu", "mps"), default="mps")
    args = parser.parse_args()
    rng = np.random.default_rng(9248)
    count = 256
    print("PyTorch", torch.__version__, args.device)
    for p, dtype in ((8, torch.bfloat16), (11, torch.float16)):
        words = products = zero_products = 0
        for role, (u, v) in enumerate(orientations()):
            cases = [certificate(role, i, u, v) for i in range(N)]
            matrices = np.stack([
                codes(i, z, b, code, active, p, count, rng)
                for i, (z, b, code, active, _, _) in enumerate(cases)
            ])
            right = np.stack([case[1] for case in cases])
            left_tensor = torch.tensor(matrices, dtype=dtype, device=args.device)
            assert np.array_equal(left_tensor.float().cpu().numpy(), matrices)
            right_tensor = torch.tensor(right, dtype=dtype, device=args.device)
            a = rounded_forms(left_tensor, torch.tensor(u, dtype=dtype, device=args.device))
            b = rounded_forms(right_tensor, torch.tensor(v, dtype=dtype, device=args.device))
            out = (a.float() * b.float().unsqueeze(1)).cpu().numpy()
            assert out.shape == (N, count, R) and np.isfinite(out).all()
            assert np.array_equal(b.float().cpu().numpy(), np.einsum("rij,cij->cr", v, right))
            raw = out.view(np.uint32)
            assert (raw == raw[:, :1]).all(), "product bits changed, including sign of zero"
            for i, (z, _, _, _, _, _) in enumerate(cases):
                required = (u[:, i] != 0).any(1) & (u * z).any((1, 2))
                actual = a[i].float().cpu().numpy()
                expected = 512 * (u * z).sum((1, 2))
                assert (actual[:, required] == expected[required]).all()
            zero_products += int((out == 0).sum())
            products += out.size
            words += N * count
        print(dtype, "inputs", words, "products", products, "zeros", zero_products, "bit changes 0")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    main()
