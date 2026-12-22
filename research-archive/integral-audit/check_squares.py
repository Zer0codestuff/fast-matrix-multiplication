"""Replay archived square tapes with the integer checker and no local catalogue."""

import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "astra-research/branches/astra-E/integral-square"


def replay(checker, record):
    size, rank = record["size"], record["products"]
    name = record["artifact"]
    data = (DATA / name).read_bytes()
    assert hashlib.sha256(data).hexdigest() == record["sha256"]
    tape = json.loads(gzip.decompress(data))
    assert tape["shape"] == [size] * 3 and tape["products"] == rank
    factors = tape["factors"]
    assert len(factors) == 3 and all(len(leg) == rank for leg in factors)
    lines = [f"{size} {rank}"]
    for product in zip(*factors, strict=True):
        for row in product:
            assert row and all(type(i) is int and type(c) is int for i, c in row)
            lines.append(f"{len(row)} " + " ".join(f"{i} {c}" for i, c in row))
    result = subprocess.check_output([checker], text=True, input="\n".join(lines) + "\n")
    keys = ("size", "products", "coefficients", "nonzero_updates", "proved_abs_bound",
            "mismatches", "checker_largest_accumulator_bytes")
    assert list(map(int, result.split())) == [record[key] for key in keys]
    assert record["coefficients"] == size**6 and record["mismatches"] == 0
    print(name, size**6, "coefficients, zero mismatches")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    records = json.loads((DATA / "independent-square-replay.json").read_text())
    assert sorted(r["size"] for r in records) == [12, 12, 16, 16, 20, 20, 24, 24]
    assert len({r["artifact"] for r in records}) == 8
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "check"
        subprocess.run(["c++", "-std=c++20", "-O3", DATA / "check.cpp", "-o", binary],
                       check=True)
        for record in records:
            replay(binary, record)
