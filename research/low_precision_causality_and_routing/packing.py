"""Disjoint witness families for the sharp append-only bound in ERASURE.md."""

from collections import defaultdict
from itertools import product

import numpy as np

from erasure import N, orientations


def options(a, b):
    """Group the old channels by their singleton entry on one side."""
    local = np.abs(a).sum((1, 2)) == 1
    return {
        (i, l): b[local & (a[:, i, l] != 0)]
        for i, l in product(range(N), repeat=2)
    }


def endpoints(edge):
    i, l, j = edge
    return ((0, i, l, j), (1, j, l, i))


def pair(side, i, l, h, g):
    # Convert from the transposed view back to original A,B indices.
    if side == 0:
        return (i, l), (h, g)
    return (g, h), (l, i)


def build(a, b):
    old = (options(a, b), options(b.transpose(0, 2, 1), a.transpose(0, 2, 1)))
    both = (np.abs(a).sum((1, 2)) == 1) & (np.abs(b).sum((1, 2)) == 1)
    present = np.einsum("ril,rlj->ilj", np.abs(a[both]), np.abs(b[both]))
    forced = defaultdict(dict)
    flexible, difficult = [], []
    for edge in product(range(N), repeat=3):
        if present[edge]:
            continue
        cheap, costly = [], []
        for s, i, l, j in endpoints(edge):
            v = old[s][i, l]
            target = v[:, l, j]
            if not target.any():
                cheap.append((s, i, l, j))
                continue
            for h, g in product(range(N), repeat=2):
                if h == l or g == j:
                    continue
                for sign in (-1, 1):
                    if not (target + sign * v[:, h, g]).any():
                        costly.append((s, i, l, j, (h, g, sign)))
        if len(cheap) == 1:
            s, i, l, j = cheap[0]
            forced[s, i, l][j] = None
        elif cheap:
            flexible.append(cheap)
        else:
            assert costly, edge
            difficult.append(costly)
    difficult.sort(key=len)

    def finish():
        result = {key: dict(forced[key]) for key in product(range(2), range(N), range(N))}
        for choices in flexible:
            for s, i, l, j in sorted(choices, key=lambda v: len(result[v[:3]])):
                group = result[s, i, l]
                blocked = {entry[1] for entry in group.values() if entry}
                if j in blocked or (blocked and len(group) >= 4):
                    continue
                group[j] = None
                break
            else:
                return None
        return result

    def assign(index, used):
        if index == len(difficult):
            return finish()
        for s, i, l, j, extra in difficult[index]:
            group = forced[s, i, l]
            h, g, _ = extra
            slot = pair(s, i, l, h, g)
            if len(group) >= 4 or g in group or slot in used:
                continue
            if any(entry and entry[1] == j for entry in group.values()):
                continue
            group[j] = extra
            found = assign(index + 1, used | {slot})
            if found is not None:
                return found
            del group[j]
        return None

    result = assign(0, set())
    assert result is not None
    return result


def verify(a, b, packing):
    """Check the returned certificate without relying on search invariants."""
    occupied = set()
    triples = set()
    compensated = 0
    for left, right in zip(a, b):
        if np.abs(left).sum() == np.abs(right).sum() == 1:
            (i, l), (h, j) = np.argwhere(left)[0], np.argwhere(right)[0]
            if l == h:
                triples.add((i, l, j))
    base = len(triples)
    for (s, i, l), group in packing.items():
        assert s in (0, 1) and len(group) <= 6
        aa, bb = (a, b) if not s else (b.transpose(0, 2, 1), a.transpose(0, 2, 1))
        mask = (np.abs(aa).sum((1, 2)) == 1) & (aa[:, i, l] != 0)
        support = set()
        if any(group.values()):
            assert len(group) <= 4
        for j, extra in group.items():
            probe = np.zeros((N, N), dtype=np.int64)
            probe[l, j] = 1
            if extra is not None:
                h, g, sign = extra
                assert h != l and g not in group and abs(sign) == 1
                probe[h, g] = sign
                compensated += 1
            assert not (bb[mask] * probe).sum((1, 2)).any()
            edge = (i, l, j) if not s else (j, l, i)
            assert edge not in triples
            triples.add(edge)
            for h, g in np.argwhere(probe):
                candidate = ((i, l), (h, g)) if not s else ((g, h), (l, i))
                assert candidate not in occupied and candidate not in support
                support.add(candidate)
        occupied.update(support)
    assert triples == set(product(range(N), repeat=3))
    return base, compensated


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for role, (u, v) in enumerate(orientations()):
        solution = build(u, v)
        count, extra = verify(u, v, solution)
        assert count == (1 if role < 4 else 6)
        print("role", role, "old literals", count, "compensations", extra, "append", N**3 - count)
