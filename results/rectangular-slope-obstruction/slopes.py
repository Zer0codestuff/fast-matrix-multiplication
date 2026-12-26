#!/usr/bin/env python3
"""Exact enumeration of the numerical slope filter. No field arithmetic."""

import json
from fractions import Fraction


def profiles(rank, degree, last=None):
    """Pairs (negative slope, multiplicity) in increasing slope-cost order."""
    if rank == 0:
        if degree == 0:
            yield ()
        return
    for m in range(1, rank + 1):
        # The next cost cannot exceed the remaining average.
        for value in range(degree * m // rank + 1):
            d = Fraction(value, m)
            if last is not None and not last < d <= last + 4:
                continue
            for suffix in profiles(rank - m, degree - value, d):
                yield ((d, m), *suffix)


def moment(profile):
    return sum(d * d * m for d, m in profile)


def expand(profile):
    return tuple(d for d, m in profile for _ in range(m))


def audit(r):
    options = list(profiles(r, 2*r))
    assert len(set(map(expand, options))) == len(options)
    for profile in options:
        d = expand(profile)
        assert len(d) == r and min(d) >= 0 and sum(d) == 2*r
        assert all(0 <= y-x <= 4 for x, y in zip(d, d[1:]))
        assert all((u*m).denominator == 1 for u, m in profile)
        assert moment(profile) == sum(x*x for x in d)
    possible = sorted(expand(p) for p in options if moment(p) >= 12*r)
    expected = {
        6: [(0, 0, 0, 0, 4, 8)],
        7: [(0, 0, 0, 0, 1, 5, 8), (0, 0, 0, 0, 2, 4, 8)],
    }
    assert possible == expected.get(r, [])
    return dict(width=2*r, profiles=len(options), minimum=12*r,
                maximum=str(max(map(moment, options))),
                surviving=[[int(x) for x in p] for p in possible])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps([audit(r) for r in range(1, 8)], indent=2))
