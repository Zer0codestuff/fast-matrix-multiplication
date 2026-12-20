"""Construct and certify an exact FP32 decoder for the full-range 248-term scheme."""
import argparse
import json
from pathlib import Path

import numpy as np

from causal import read_scheme, rn, verify_scheme


CAP = (1 << 24) // (5 * 127**2)


def search(terms, indices, rng):
    # Use the exact coefficient matrix of each partial sum, including signs.
    # Reverse search starts at the target and removes one product at a time.
    flat = terms[indices].reshape(len(indices), -1)
    flat = flat[:, flat.any(axis=0)]
    for trial in range(1024):
        reverse = trial % 2
        left = np.arange(len(indices))
        x = -flat.sum(axis=0, dtype=np.int16) if reverse else np.zeros(flat.shape[1], np.int16)
        chosen = []
        while len(left):
            costs = np.abs(x + flat[left]).sum(axis=1)
            opts = np.flatnonzero(costs <= min(CAP, costs.min()+trial//2))
            if not len(opts):
                break
            j = opts[0] if trial < 2 else rng.choice(opts)
            x += flat[left[j]]
            chosen.append(int(indices[left[j]])+1)
            left = np.delete(left, j)
        if not len(left):
            return chosen[::-1] if reverse else chosen
    raise ValueError("No certified order found")


def certify(u, v, w, schedules):
    # Rebuild from scratch with int64, without using the search scores.
    assert len(schedules) == 49 and CAP == 208
    assert verify_scheme(u, v, w) == 241
    assert verify_scheme(*(a.transpose(0, 2, 1) for a in (v, u, w))) == 244
    assert 248 * 2049 < 2**24
    sizes = np.abs(u).sum((1, 2))*np.abs(v).sum((1, 2))
    assert sizes.max() == CAP
    peak = 0
    for pos, order in enumerate(schedules):
        i, j = divmod(pos, 7)
        assert sorted(order) == (np.flatnonzero(w[:, j, i])+1).tolist()
        partial = np.zeros((49, 49), dtype=np.int64)
        for r in order:
            partial += w[r-1, j, i] * np.outer(u[r-1], v[r-1])
            peak = max(peak, int(np.abs(partial).sum()))
        assert np.array_equal(partial, np.eye(49, dtype=np.int64)[:, 7*i:7*i+7]
                              @ np.eye(49, dtype=np.int64)[j::7, :])
    assert peak <= CAP
    # For length six, choose aligned inputs at a maximum product. In
    # one of six positions lower the two encoded magnitudes to odd integers.
    r = int(sizes.argmax())
    a, b = int(abs(u[r]).sum()*127), int(abs(v[r]).sum()*127)
    odd = 5*a*b + (a-(a%2 == 0))*(b-(b%2 == 0))
    assert odd > 2**24 and odd % 2 and rn(odd, 24) != odd
    print("FP32 decoder peak coefficient mass", peak, "max product mass", CAP,
          "h=5 bound", CAP*5*127**2, "h=6 inexact product", r+1, odd)


def replay(u, v, w, schedules):
    rng = np.random.default_rng(20261220)
    # Each batch element represents a 7x35 by 35x7 product.
    a, b = rng.integers(-127, 128, size=(2, 512, 5, 49), dtype=np.int64)
    a[:248] = u.reshape(248, 1, 49)*127
    b[:248] = v.reshape(248, 1, 49)*127
    for z in (a, b):
        z[248:384] = np.where(z[248:384] >= 0, 127, -127)
    def encode(data, leg):
        x = data @ leg.reshape(248, 49).T
        promote = np.abs(leg).sum((1, 2)) > 16
        y = x.astype(np.float32)
        y[:, :, ~promote] = y[:, :, ~promote].astype(np.float16)
        assert np.array_equal(x, y)
        return y
    x, y = encode(a, u), encode(b, v)
    dots = (x*y).sum(axis=1, dtype=np.float32)
    out = np.zeros((512, 7, 7), dtype=np.float32)
    for pos, order in enumerate(schedules):
        i, j = divmod(pos, 7)
        for r in order:
            out[:, i, j] += np.float32(w[r-1, j, i])*dots[:, r-1]
    exact = (a.reshape(-1, 5, 7, 7) @ b.reshape(-1, 5, 7, 7)).sum(axis=1)
    assert np.array_equal(out, exact)
    print("CPU integer reference and mixed-precision decoder agree:", out.size, "entries")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    path = Path(__file__).with_name("decode5.json")
    u, v, w = read_scheme()
    wide = [(np.flatnonzero(abs(leg).sum((1, 2)) > 16)+1).tolist() for leg in (u, v)]
    assert list(map(len, wide)) == [12, 11] and not set(wide[0]).intersection(wide[1])
    if args.generate:
        rng = np.random.default_rng(20261220)
        uv = (u.reshape(248, 49, 1)*v.reshape(248, 1, 49)).astype(np.int16)
        schedules = [search(uv*vec[:, None, None], np.flatnonzero(vec), rng)
                     for vec in w.transpose(0, 2, 1).reshape(248, 49).T]
    else:
        record = json.loads(path.read_text())
        assert record["wide"] == wide
        schedules = record["orders"]
    certify(u, v, w, schedules)
    replay(u, v, w, schedules)
    if args.generate:
        path.write_text(json.dumps(dict(wide=wide, orders=schedules)) + "\n")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
