#!/usr/bin/env python3
"""Exhaust the paired numerical profiles at width eight, up to permutations."""

import json
from itertools import product


def partitions(total, slots):
    if slots == 1:
        yield (total,)
        return
    for i in range(total + 1):
        for rest in partitions(total - i, slots - 1):
            yield (i, *rest)


def profiles(a, b):
    # The normalized left kernel is a sum of four rank-one ideals.
    out = set()
    for x, y in product(partitions(a, 4), partitions(b, 4)):
        length = sum(i*j for i, j in zip(x, y)) - 3*b
        if length < 0:
            continue
        for z in partitions(length, 4):
            out.add(tuple(sorted(zip(x, y, z), reverse=True)))
    return sorted(out)


def negative_line_test(labels):
    """Check that the major line has no sections and no incoming Ext^1."""
    u, v, ell = labels[0]
    assert v > 0 and ell == 0
    for a, b, points in labels[1:]:
        assert points == 0
        assert u > a and v > b
        assert max(u-a, v-b) >= 3


def audit():
    # The right side in its own orientation has a and b exchanged.
    paired = {a: (profiles(a, 8-a), profiles(8-a, a)) for a in range(9)}
    assert [a for a, (left, right) in paired.items() if left and right] == [3, 4, 5]
    assert len(paired[3][0]) == 1
    negative_line_test(paired[3][0][0])
    assert paired[5][1] == paired[3][0]

    rows = []
    for labels in paired[4][0]:
        deg = [(x, y) for x, y, z in labels if x or y]
        if len(deg) > 1:
            negative_line_test(labels)
            reason = "negative line"
        else:
            assert deg == [(4, 4)] and sum(z for x, y, z in labels) == 4
            if labels[0][2]:
                reason = "determinant"
            elif max(z for x, y, z in labels) < 4:
                reason = "independent conditions"
            else:
                assert labels[1:] == ((0, 0, 4), (0, 0, 0), (0, 0, 0))
                reason = "independent conditions or ruling extension"
        rows.append({"labels": labels, "test": reason})

    # Both possible Koszul middle terms preserve the K-class.
    for u, v in [(4, 3), (3, 4)]:
        other = (4-u, 4-v)
        assert u*other[1] + v*other[0] == 4
        assert u*v + other[0]*other[1] == 4*4 - 4
        negative_line_test([(u, v, 0), (*other, 0), (0, 0, 0), (0, 0, 0)])
    return {"paired_first_degrees": [3, 4, 5], "extreme": paired[3][0][0],
            "balanced": rows}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(audit(), sort_keys=True, separators=(",", ":")))
