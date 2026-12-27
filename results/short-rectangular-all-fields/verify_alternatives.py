"""Check both alternative width-seven certificates against the original data."""

import json
from collections import Counter
from itertools import product
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

from verify import HERE, assemble, coefficients, read_corners, verify


def through_zero(term):
    result = Counter()
    for key, sign in coefficients(term):
        if key[0] <= 0:
            result[key] += sign
    return {key: value for key, value in result.items() if value}


def leading(row):
    degree = min(row)[0]
    return {key: value for key, value in row.items() if key[0] == degree}


def check(directory, name, candidate, counts, raw, matches):
    corners = read_corners()
    reference = list(map(through_zero, corners[4]))
    rows = list(map(through_zero, candidate))
    assert list(map(leading, rows)) == list(map(leading, reference))
    assert sum(x == y for x, y in zip(rows, reference)) == matches
    if not matches:
        assert all(x != y for x, y in product(rows, reference))
        key = (-3, 24, 31, 22)
        assert not any(key in row for row in reference)
        assert [(i, row[key]) for i, row in enumerate(rows, 1) if key in row] == [(3, 1), (8, -1)]

    corners[4] = candidate
    tape = assemble(corners, 4, 4)
    assert [sum(len(t[j]) for t in tape) for j in range(3)] == counts
    report = verify(tape, 7, False)
    assert report["min_degree"] == -4 and report["expanded_monomials"] == raw
    # Reuse the original shape checks and all sixteen ordered joins.
    (directory / "corners.json").write_text(json.dumps(corners))
    result = run([executable, "-E", "-B", "verify.py"], cwd=directory,
                 check=True, capture_output=True, text=True)
    assert json.loads(result.stdout)["full"][-1] == report
    print(name, counts, sum(counts), "entries,", raw, "raw triples,", matches, "term matches", flush=True)
    if matches:
        run([executable, "-E", "-B", "verify_family.py"], cwd=directory, check=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    data = HERE / "alternatives"
    sparse = json.loads((data / "sparse.json").read_text())
    patch = json.loads((data / "termwise.json").read_text())
    assert set(patch) == {"1", "5"}
    base = read_corners()[4]
    termwise = [patch.get(str(i), term) for i, term in enumerate(base, 1)]
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for file in ("verify.py", "verify_family.py", "family.json"):
            (directory / file).write_bytes((HERE / file).read_bytes())
        check(directory, "sparse", sparse, [60, 62, 46], 292, 0)
        check(directory, "termwise", termwise, [74, 94, 56], 732, 11)
