"""Rebuild the exact factors from the pinned square formulas and local recipes.

Fetching the two upstream scripts is opt-in. The independent C++ verifier
does not require either this file or the upstream scripts.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import gzip
import hashlib
import json
import math
from pathlib import Path
import urllib.request

import numpy as np

from construct import (I64_MAX, LITA_REV, LITA_SHA, ODD_SHA, Scheme, magnitude,
                       read_lita, require, square)

HERE = Path(__file__).resolve().parent


def inputs(directory, odd, fetch):
    name = "lita_odd.py" if odd else "lita.py"
    source = directory / name
    if fetch and not source.exists():
        url = f"https://raw.githubusercontent.com/khoruzhii/lita/{LITA_REV}/scripts/{name}"
        with urllib.request.urlopen(url, timeout=60) as response:
            data = response.read()
        require(hashlib.sha256(data).hexdigest() == (ODD_SHA if odd else LITA_SHA),
                "unexpected upstream file")
        directory.mkdir(parents=True, exist_ok=True)
        with source.open("xb") as file:
            file.write(data)
    if not source.is_file():
        raise FileNotFoundError(f"{source} is missing, use --fetch or --source-dir")
    return read_lita(source, odd)


def sparse(row):
    x = row.ravel()
    ids = np.flatnonzero(x)
    return ids, x[ids]


def check_relation(left, right, terms):
    """Check every coefficient of a proposed relation on a pair of forms."""
    rows = []
    limit = 0
    for i, value in terms.items():
        a, x = sparse(left[i])
        b, y = sparse(right[i])
        require(len(a) and len(b), "zero factor in relation")
        limit += abs(value) * magnitude(x) * magnitude(y)
        rows.append((a, b, x, y, value))
    dtype = np.int64 if limit <= I64_MAX else object
    residual = np.zeros((left[0].size, right[0].size), dtype=dtype)
    for a, b, x, y, value in rows:
        # Use Python integers when the absolute-sum bound is too large.
        x = x.astype(dtype, copy=False)
        y = y.astype(dtype, copy=False)
        residual[np.ix_(a, b)] += np.outer(x, y)*value
    require(not residual.any(), "false pair dependency")


def combine(x, w, y, h):
    """Return primitive integer coordinates and weight for w*x + h*y."""
    den = math.lcm(w.denominator, h.denominator)
    a, b = int(w*den), int(h*den)
    if abs(a)*magnitude(x) + abs(b)*magnitude(y) <= I64_MAX:
        z = a*x + b*y
        g = int(np.gcd.reduce(z.ravel()))
    else:
        z = a*x.astype(object) + b*y.astype(object)
        g = math.gcd(*z.ravel())
    if not g:
        return np.zeros_like(x), Fraction(0)
    return np.asarray(z//g, dtype=np.int64), Fraction(g, den)


def reduce_group(scheme, step):
    """Apply dependencies with indices fixed until the entire group ends."""
    w = scheme.weights.copy()
    factors = list(scheme.factors)
    changed = set()
    for record in step["reduce"]:
        j, p = record["factor"], record["pivot"]
        terms = dict(record["relation"])
        require(j in range(3) and len(terms) == len(record["relation"]), "bad relation")
        require(all(0 <= i < len(w) and w[i] and v for i, v in terms.items()), "bad row")
        require(p in terms, "missing pivot")
        check_relation(factors[j-2], factors[j-1], terms)
        if j not in changed:
            factors[j] = factors[j].copy()
            changed.add(j)
        x = factors[j]
        wp, xp = w[p]/terms[p], x[p].copy()
        for i, value in terms.items():
            x[i], w[i] = combine(x[i], w[i], xp, -wp*value)
        require(not w[p], "pivot survived")
    retain = np.array([bool(v) for v in w])
    result = Scheme([x[retain] for x in factors], [v for v in w if v], scheme.ids[retain])
    require(result.rank == step["rank"], "incorrect group length")
    return result


def build(base, obj):
    scheme = base
    for step in obj["steps"]:
        if "cut" in step:
            pivots = step["pivots"]
            if not step.get("square_ids"):
                pivots = scheme.ids[pivots].tolist()
            scheme, _ = scheme.cut(*step["cut"], pivots)
        elif "reduce" in step:
            scheme = reduce_group(scheme, step)
        elif step.get("transpose"):
            x, y, z = scheme.factors
            scheme = Scheme([v.transpose(0, 2, 1) for v in (x, z, y)],
                            scheme.weights, scheme.ids)
        else:
            raise ValueError(f"Unknown operation {step.keys()}")
    require(scheme.rank == obj["rank"] and list(scheme.shape) == obj["shape"],
            "incorrect output shape or rank")
    return scheme


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, default=HERE / ".local/ref")
    parser.add_argument("--fetch", action="store_true", help="Download missing pinned inputs")
    parser.add_argument("--recipes", type=Path, default=HERE / "recipes.json.gz")
    parser.add_argument("--out", type=Path, default=HERE / ".local/rebuilt")
    parser.add_argument("formats", nargs="*", help="Specific formats such as 25x30x30")
    args = parser.parse_args()
    with gzip.open(args.recipes, "rt") as file:
        recipes = json.load(file)
    selected = set(args.formats)
    missing = selected - {name.split("_")[0] for name in recipes}
    if missing:
        parser.error(f"Missing formats {sorted(missing)}")
    base = None
    for name, recipe in sorted(recipes.items(), key=lambda pair: pair[1]["n"]):
        if selected and name.split("_")[0] not in selected:
            continue
        n = recipe["n"]
        if base is None or base.shape[0] != n:
            base = None
            base = square(inputs(args.source_dir, bool(n % 2), args.fetch), n)
        scheme = build(base, recipe)
        path = args.out / name
        scheme.write(path)
        with gzip.open(path, "rb") as file:
            digest = hashlib.file_digest(file, "sha256").hexdigest()
        require(digest == recipe["sha256"], f"hash mismatch for {name}")
        print(name, digest, flush=True)
        del scheme


if __name__ == "__main__":
    main()
