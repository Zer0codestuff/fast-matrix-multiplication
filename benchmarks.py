"""Recompute the comparison from the local rank snapshot or raw public indexes.

The stronger reference also permits unrestricted cropping, block splits and
tensor products with intermediate dimensions at most 32. The comparison
is a search over reported upper bounds. It cannot certify optimality.
"""
from __future__ import annotations

import argparse
import csv
from functools import lru_cache
import gzip
import hashlib
from itertools import combinations_with_replacement, product
import json
import math
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
LIMIT = 32
FORMATS = list(combinations_with_replacement(range(1, LIMIT+1), 3))
SNAPSHOT = HERE / "baselines.json.gz"
INDEXES = {
    "perminov": ("dronperminov/FastMatrixMultiplication", "b764e5cabd3f215af00368b3f06a16319b82cae9", "schemes/status.json"),
    "digest": ("sedoglavic/fmm_digest", "292ac448da19ffbcaa4df8a9a425dc78834e2d5a", "fmm_sota.json"),
    "solven": ("solven-eu/matmulcatalog", "653761667cd7ff33c6e525b500c00ef89f4f2e1a", "docs/catalog.json"),
    "gsidebottom": ("gsidebottom/mat_mul", "a39a5b6cb900de9a6f461277a1b99b5418b37bcd", None),
    "heht24-cyber": ("heht24-cyber/fmm-oblique-records", "8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd", None),
    "avivorly": ("avivorly/matmul-explicit-schemes", "5409bc96ac7af970e59cacd66c7bc1a17c6e843f", None),
    "aviv-stack": ("aviv-stack/matmul-explicit-schemes", "8fdaf94097014a4a09d933d3b27cc5d7c6c72627", None),
    "zortex": ("ZortexHQ/fast-matrix-multiplication-certificates", "3ba04fe9eee905f4aeddc4182319b7b9ae0d38b6", None),
}


def fmt(k):
    return "x".join(map(str, k))


def add(table, shape, rank):
    k = tuple(sorted(map(int, shape)))
    if (rank and len(k) == 3 and k[0] >= 1 and k[2] <= LIMIT
            and 0 < int(rank) <= math.prod(k)):
        table[k] = min(table.get(k, math.prod(k)), int(rank))


def read_public(directory):
    sources = {}
    files = {}
    for key, (repo, rev, filename) in INDEXES.items():
        local = key + (".json" if filename else ".tree")
        url = (f"https://raw.githubusercontent.com/{repo}/{rev}/{filename}" if filename else
               f"https://api.github.com/repos/{repo}/git/trees/{rev}?recursive=1")
        files[local] = url
    files["lille.html"] = "https://fmm.univ-lille.fr/"
    used = {}
    for name, url in files.items():
        data = (directory / name).read_bytes()
        key = name.split(".")[0]
        used[key] = {"url": url, "sha256": hashlib.sha256(data).hexdigest()}
        table = {}
        if key == "lille":
            pattern = (r'<tr id="(\d+)x(\d+)x(\d+)".*?data-col="fast_tensor_rank">'
                       r'<a [^>]+>(\d+)</a>')
            for *shape, r in re.findall(pattern, data.decode()):
                add(table, shape, r)
        elif key == "solven":
            for item in json.loads(data)["schemes"]:
                if ("Q" in item["fields"] and not item.get("commutative")
                        and not item.get("border")):
                    add(table, item["format"], item["rank"])
        elif key == "perminov":
            for shape, item in json.loads(data).items():
                add(table, shape.split("x"), item["ranks"].get("Q"))
        elif key == "digest":
            for item in json.loads(data)["entries"]:
                add(table, item["format"], item["rank"])
        else:
            tree = json.loads(data)
            if tree.get("truncated") or tree["sha"] != INDEXES[key][1]:
                raise ValueError(f"Incomplete or unexpected repository tree {name}")
            for item in tree["tree"]:
                path = item["path"].lower()
                if any(c in path for c in ("_mod_", "_z2", "_z3", "_gf2", "_gf3")):
                    continue
                for *shape, r in re.findall(r"(\d+)x(\d+)x(\d+)(?:_m?|-r)(\d+)", path):
                    add(table, shape, r)
        if not table:
            raise ValueError(f"No ranks found in {name}")
        sources[key] = table
    sources["wells"] = {(7, 7, 9): 313}
    used["wells"] = {"url": "https://github.com/paradigma-inc/matmul/tree/64a363965b91d48f08ff06a4f8d22a6feb3768c1"}
    return sources, used


def snapshot(directory, date, path):
    sources, used = read_public(directory)
    content = {"date": date, "sources": used, "ranks": {
        key: [[*k, t[k]] for k in sorted(t)] for key, t in sources.items()}}
    with path.open("wb") as file, gzip.GzipFile(
            filename="", fileobj=file, mode="wb", mtime=0) as out:
        out.write((json.dumps(content, separators=(",", ":"))+"\n").encode())


def read_snapshot(path=SNAPSHOT):
    with gzip.open(path, "rt") as file:
        obj = json.load(file)
    sources = {key: {tuple(r[:3]): r[3] for r in vals}
               for key, vals in obj["ranks"].items()}
    return sources, obj["sources"], obj["date"]


@lru_cache(None)
def divisors(x):
    return [i for i in range(1, x+1) if x % i == 0]


def close(sources):
    """Fixed point of the three operations on a finite table of integers."""
    result = {k: math.prod(k) for k in FORMATS}
    provenance = {k: "naive" for k in FORMATS}
    for name, table in sources.items():
        for k, value in table.items():
            if value < result[k]:
                result[k] = value
                provenance[k] = name
    while True:
        before = result.copy()
        for k in reversed(FORMATS):
            for j in range(3):
                if k[j] == LIMIT or (j != 2 and k[j+1] == k[j]):
                    continue
                q = (*k[:j], k[j]+1, *k[j+1:])
                if result[q] < result[k]:
                    result[k] = result[q]
                    provenance[k] = f"crop({fmt(q)})"
        for k in FORMATS:
            for j in range(3):
                if j and k[j-1] == k[j]:
                    continue
                for s in range(1, k[j]//2 + 1):
                    a = tuple(sorted((*k[:j], s, *k[j+1:])))
                    b = tuple(sorted((*k[:j], k[j]-s, *k[j+1:])))
                    value = result[a] + result[b]
                    if value < result[k]:
                        result[k] = value
                        provenance[k] = f"{fmt(a)}+{fmt(b)}"
            for a, b, c in product(*map(divisors, k)):
                if 1 < a*b*c <= math.isqrt(math.prod(k)):
                    x = tuple(sorted((a, b, c)))
                    y = tuple(sorted((k[0]//a, k[1]//b, k[2]//c)))
                    value = result[x]*result[y]
                    if value < result[k]:
                        result[k] = value
                        provenance[k] = f"{fmt(x)}*{fmt(y)}"
        if before == result:
            return result, provenance


def audit(verifier, directory, source, output):
    sources, _, date = read_snapshot(source)
    best, via = close(sources)
    files = sorted(directory.glob("*.txt.gz"))
    if not files:
        raise ValueError("No schemes")
    run = subprocess.run([str(verifier.resolve()), *map(str, files)],
                         text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stderr.strip())
    records = {}
    for path, line in zip(files, run.stdout.splitlines(), strict=True):
        obj = json.loads(line)
        k = tuple(obj["shape"])
        r = obj["rank"]
        if (obj["equations"] != math.prod(k)**2 or obj["violations"]
                or obj["block_trials"] != 3 or k != tuple(sorted(k)) or k in records
                or path.name != f"{fmt(k)}_m{r}_Q.txt.gz"):
            raise ValueError(f"Unexpected result for {path.name}")
        ref = [sources[s].get(k) for s in ("perminov", "lille", "digest", "solven")]
        catalogue = min(t for t in ref if t)
        with gzip.open(path, "rb") as file:
            sha = hashlib.file_digest(file, "sha256").hexdigest()
        records[k] = {
            "format": fmt(k), "products": r, "Perminov": ref[0], "Lille": ref[1],
            "Lille_digest": ref[2], "MatMulCatalog": ref[3],
            "catalogue_min": catalogue, "reference": best[k], "via": via[k],
            "saved": best[k]-r, "equations": obj["equations"],
            "violations": obj["violations"], "block_trials": obj["block_trials"],
            "nonzeros": obj["nonzeros"], "common_denominator": obj["denominator"],
            "absolute_bound": obj["bound"], "sha256_uncompressed": sha,
        }
    with output.open("w", newline="") as file:
        writer = csv.DictWriter(file, next(iter(records.values())).keys(), lineterminator="\n")
        writer.writeheader()
        for k in sorted(records, key=lambda a: (a[2], a)):
            writer.writerow(records[k])
    print(f"Reference date {date}, {len(records)} verified formats, "
          f"{sum(x['saved'] > 0 for x in records.values())} below the reference, "
          f"{sum(x['equations'] for x in records.values()):,} equations, "
          f"{sum(x['block_trials'] for x in records.values())} block tests")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--indexes", type=Path, help="Build a snapshot from local raw indexes")
    parser.add_argument("--date", help="Date the raw indexes were retrieved")
    parser.add_argument("--snapshot", type=Path, default=SNAPSHOT)
    parser.add_argument("--verify", type=Path, help="Path to the compiled exact verifier")
    parser.add_argument("--directory", type=Path, default=HERE / "schemes")
    parser.add_argument("--out", type=Path, default=HERE / "results.csv")
    args = parser.parse_args()
    if args.indexes:
        if not args.date:
            parser.error("--date is required for a new snapshot")
        snapshot(args.indexes, args.date, args.snapshot)
    if args.verify:
        audit(args.verify, args.directory, args.snapshot, args.out)
    elif not args.indexes:
        parser.print_help()


if __name__ == "__main__":
    main()
