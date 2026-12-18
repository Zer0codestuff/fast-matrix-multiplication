"""List formats that improve once the verified schemes in results.csv join the closure.

These bounds combine local schemes with published ones by cropping, block
splits and tensor products. They are derived counts, not new searches.
Each split or product names its two parts, and the parts are resolved
recursively down to a published or local scheme.
"""
from __future__ import annotations

import argparse
import csv
from pathlib import Path

from benchmarks import HERE, close, fmt, read_snapshot


def leaves(k, prov, out):
    p = prov[k]
    if "+" in p or "*" in p:
        for part in p.replace("*", "+").split("+"):
            leaves(tuple(map(int, part.split("x"))), prov, out)
    elif p.startswith("crop("):
        leaves(tuple(map(int, p[5:-1].split("x"))), prov, out)
    else:
        out.append(f"{fmt(k)}:{p}")
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, default=HERE / "results.csv")
    parser.add_argument("--out", type=Path, default=HERE / "derived.csv")
    args = parser.parse_args()
    sources, _, date = read_snapshot()
    reference, _ = close(sources)
    local = {}
    with args.results.open() as file:
        for row in csv.DictReader(file):
            local[tuple(sorted(map(int, row["format"].split("x"))))] = int(row["products"])
    improved, prov = close({**sources, "local": local})
    rows = []
    for k in sorted(improved):
        if k in local or improved[k] >= reference[k]:
            continue
        parts = leaves(k, prov, [])
        if not any(p.endswith(":local") for p in parts):
            raise AssertionError(f"{fmt(k)} improved without a local scheme")
        rows.append([fmt(k), improved[k], reference[k], reference[k]-improved[k], prov[k], " ".join(parts)])
    with args.out.open("w", newline="") as file:
        writer = csv.writer(file)
        writer.writerow(["format", "products", "reference", "saved", "via", "leaves"])
        writer.writerows(rows)
    print(f"{len(rows)} derived formats against the {date} snapshot, written to {args.out}")


if __name__ == "__main__":
    main()
