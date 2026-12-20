"""Independent MPS realization of the certified schedule, not a timing test."""
import json
from pathlib import Path

import torch

from prefix_witness import read_scheme


def encode(data, coeff, wide, force_half):
    # Evaluate the signed sums exactly in FP32 before narrowing. The
    # conservatively promoted entries are never stored as half.
    z = data @ coeff.flatten(1).T
    narrow = [i for i in range(248) if force_half or i+1 not in wide]
    z[:, :, narrow] = z[:, :, narrow].half().float()
    return z


def decode(products, w, orders):
    # Add in parallel across outputs, preserving each output's own order.
    width = max(map(len, orders))
    indices = torch.zeros((width, 49), dtype=torch.long)
    signs = torch.zeros((width, 49))
    for pos, order in enumerate(orders):
        i, j = divmod(pos, 7)
        for t, r in enumerate(order):
            indices[t, pos] = r-1
            signs[t, pos] = int(w[r-1, j, i])
    indices, signs = indices.to("mps"), signs.to("mps")
    y = torch.zeros((len(products), 49), device="mps")
    for t in range(width):
        y += torch.index_select(products, 1, indices[t]) * signs[t]
    return y.cpu().reshape(-1, 7, 7)


@torch.inference_mode()
def main():
    torch.manual_seed(471930)
    record = json.loads(Path(__file__).with_name("decode5.json").read_text())
    u, v, w = [torch.from_numpy(a.copy()) for a in read_scheme()]
    a, b = torch.randint(-127, 128, (2, 1024, 5, 7, 7), dtype=torch.int64)
    # Include one rank-aligned example per product. Decrease the magnitude
    # by one to hit odd values beyond the lossless FP16 interval.
    for x, coeff in ((a, u), (b, v)):
        x[:248] = 127*coeff[:, None]
        for r in range(248):
            i, j = torch.nonzero(coeff[r])[0]
            x[r, 0, i, j] -= coeff[r, i, j]
        x[248:512] = torch.where(x[248:512] < 0, -127, 127)
    a[512:, :, :4] = a[:512, :, :4]
    b[512:] = b[:512]
    ref = (a @ b).sum(1)
    assert torch.equal(ref[:512, :4], ref[512:, :4])
    assert not torch.equal(ref[:512, 4:], ref[512:, 4:])
    for control in (False, True):
        x, y = [encode(data.flatten(2).float().to("mps"), leg.float().to("mps"), wide, control)
                for data, leg, wide in zip((a, b), (u, v), record["wide"])]
        dots = torch.zeros((len(a), 248), device="mps")
        for k in range(5):
            dots += x[:, k] * y[:, k]
        raw = decode(dots, w, record["orders"])
        integer = raw.long()
        assert torch.equal(integer.float(), raw)
        err = int((ref != integer).sum())
        changed = int((integer[:512, :4] != integer[512:, :4]).sum())
        assert (err > 0 and changed > 0) if control else (err == 0 and changed == 0)
        print("all half" if control else "mixed", "entries", ref.numel(),
              "integer errors", err, "prefix changes", changed)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
