#!/usr/bin/env python3
"""Verify every Laurent coefficient through degree zero over the integers."""

import json
from collections import Counter
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read_corners():
    data = json.loads((HERE / "corners.json").read_text())
    assert set(data) == {"1", "2", "3", "4"}
    result = {}
    for key, terms in data.items():
        h = int(key)
        assert len(terms) == 3 * h - 1
        for term in terms:
            assert len(term) == 3
            for f, m, n in zip(term, (2, h, 2), (h, 2, 2)):
                assert f and len({(i, e) for i, e, c in f}) == len(f)
                for i, e, c in f:
                    assert type(i) is type(e) is type(c) is int
                    assert 1 <= i // 10 <= m and 1 <= i % 10 <= n
                    assert c in (-1, 1)
            assert all(i != 11 for i, e, c in term[0])
        result[h] = terms
    return result


def assemble(corners, left, right):
    """The two corner tensors share only summation index 1."""
    def relabel(i, slot):
        r, c = divmod(i, 10)
        if slot in (0, 2):
            r = 3 - r
        if slot == 0 and c != 1:
            c += left - 1
        if slot == 1 and r != 1:
            r += left - 1
        return 10 * r + c

    return corners[left] + [
        [[(relabel(i, d), e, v) for i, e, v in f] for d, f in enumerate(term)]
        for term in corners[right]
    ]


def coefficients(term):
    for (a, i, u), (b, j, v), (c, k, w) in product(*term):
        yield (i + j + k, a, b, c), u * v * w


def verify(terms, n, masked):
    assert len(terms) == 3 * n + (-1 if masked else 1)
    tensor = Counter()
    count = 0
    for term in terms:
        for key, value in coefficients(term):
            tensor[key] += value
            count += 1
    low = min(e for e, a, b, c in tensor)
    assert low >= -4
    expected = {(10*i+k, 10*k+j, 10*i+j)
                for i, k, j in product((1, 2), range(1, n+1), (1, 2))
                if not (masked and i == k == 1)}
    assert len(expected) == 4 * n - 2 * masked

    def labels(r, c):
        return [10*i+j for i in range(1, r+1) for j in range(1, c+1)]

    domain = set(product(labels(2, n), labels(n, 2), labels(2, 2)))
    assert all((a, b, c) in domain for e, a, b, c in tensor)
    for indices in domain:
        for e in range(low, 1):
            target = int(e == 0 and indices in expected)
            assert tensor[(e, *indices)] == target, (n, masked, indices, e)
    return dict(width=n, products=len(terms), min_degree=low,
                tensor_positions=len(domain), expanded_monomials=count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    corners = read_corners()
    report = {"corners": [verify(t, n, True) for n, t in corners.items()]}
    report["full"] = [verify(assemble(corners, (n+2)//2, (n+1)//2), n, False)
                      for n in range(1, 8)]
    # Also test every split, in both orders.
    for left, right in product(corners, repeat=2):
        verify(assemble(corners, left, right), left + right - 1, False)
    print(json.dumps(report, indent=2))
