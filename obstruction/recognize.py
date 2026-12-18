"""Recognize a grouped binary formula and check the complete input tensor.

The input uses flattened, row-major trace factors u, v, w. With --integer
the complete 9-cube check uses signed integers, then the structural test
still uses the reduction modulo 2.
"""
import argparse
from collections import Counter
import hashlib
from itertools import product
import json
from pathlib import Path

from verify import HERE, combine, component, require, source


def check_tensor(factors, dims, integer):
    m, n, p = dims
    residual = [0] * (m * n * p)**2
    for term in zip(*factors, strict=True):
        rows = [[(i, x) for i, x in enumerate(row) if x] for row in term]
        require(all(rows), "zero product in input")
        for (i, a), (j, b), (k, c) in product(*rows):
            residual[(i * n*p + j) * p*m + k] += a*b*c
    for i, j, k in product(range(m), range(n), range(p)):
        residual[((i*n+j) * n*p + j*p+k) * p*m + k*m+i] -= 1
    bad = sum(bool(x if integer else x % 2) for x in residual)
    require(bad == 0, f"{bad} invalid coefficients in {dims}")


def pack(row):
    return sum((x % 2) << j for j, x in enumerate(row))


def decode(group, rows, word):
    for mask in range(1 << len(group)):
        if combine(group, rows, mask) == word:
            return [(mask >> j) & 1 for j in range(len(group))]
    raise ValueError(f"factor outside group {group}")


def recognize(factors):
    u, v, w = source(json.loads((HERE / "seed.json").read_text()), None)
    groups, _, pair = component(u, v, w)
    blocks = {u[g[0]]: ([], [], []) for g in groups}
    lookup = {u[g[0]]: g for g in groups}
    for x, y, z in zip(*factors, strict=True):
        words = [pack(x[(3*i+a)*9+3*j+b] for i, j in product(range(3), repeat=2))
                 for a, b in product(range(3), repeat=2)]
        values = set(words) - {0}
        require(len(values) == 1, "first factor does not separate")
        key = values.pop()
        require(key in lookup, "unknown outer group")
        g = lookup[key]
        a, b, c = blocks[key]
        a.append([int(bool(word)) for word in words])
        vs = [pack(y[(3*j+h)*9+k] for j, k in product(range(3), range(9))) for h in range(3)]
        ws = [pack(z[k*9+3*i+h] for k, i in product(range(9), range(3))) for h in range(3)]
        b.append([t for word in vs for t in decode(g, v, word)])
        cs = [decode(g, w, word) for word in ws]
        c.append([cs[h][t] for t in range(len(g)) for h in range(3)])
    counts = Counter()
    for key, block in blocks.items():
        width = len(lookup[key])
        check_tensor(block, (3, 3, width), False)
        counts[width, len(block[0])] += 1
    print(f"Verified all {len(blocks)} inner tensors. Distinguished pair uses "
          f"{len(blocks[u[pair[0]]][0])} products.")
    for (width, count), n in sorted(counts.items()):
        print(f"  {n} groups of width {width}, each with {count} products")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--integer", action="store_true")
    parser.add_argument("--reflect", action="store_true",
                        help="Swap U and W and transpose all factors before decoding")
    args = parser.parse_args()
    raw = args.input.read_bytes()
    obj = json.loads(raw)
    require(obj["n"] == [9, 9, 9], "unexpected format")
    factors = [obj[t] for t in "uvw"]
    for rows in factors:
        require(len(rows) == obj["m"], "wrong number of rows")
        for row in rows:
            require(len(row) == 81 and all(type(v) is int for v in row), "invalid factor")
    check_tensor(factors, (9, 9, 9), args.integer)
    print(f"{obj['m']} products, 531441 equations over {'Z' if args.integer else 'F2'}")
    print(hashlib.sha256(raw).hexdigest())
    if args.reflect:
        factors = [[[row[i+9*j] for i, j in product(range(9), repeat=2)]
                    for row in rows] for rows in reversed(factors)]
    recognize(factors)


if __name__ == "__main__":
    main()
