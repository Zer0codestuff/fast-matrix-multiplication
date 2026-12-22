#!/usr/bin/env python3
"""Exact, dependency-free replay of the integral 8x8 multiplication archive."""
from pathlib import Path
import hashlib
import json

P = Path(__file__).parent
FILES = {
    "factors-8x8x8-336.json": "cc080bcd0cf61be9b7501c0a78fd3799750678373cd397e2260476341f6982b2",
    "block-tape-48.json": "9f52332ecaa9114fb47715a919a692bc76e61bbb79be3660c53851f6ecf02351",
}

def pinned(filename):
    data = (P / filename).read_bytes()
    if hashlib.sha256(data).hexdigest() != FILES[filename]:
        raise ValueError(f"{filename}: SHA-256 mismatch")
    return json.loads(data)

def need(condition, reason):
    if not condition:
        raise ValueError(reason)

def sparse(sequence):
    return [(i, v) for i, v in enumerate(sequence) if v]

def multiply_tensor(terms):
    output = [0] * (64**3)
    for u, v, w in terms:
        for i, x in sparse(u):
            for j, y in sparse(v):
                xy = x * y
                base = 4096 * i + 64 * j
                for k, z in sparse(w):
                    output[base + k] += xy * z
    return output

def parse_flat():
    data = pinned("factors-8x8x8-336.json")
    terms = data["term_factors"]
    need(data["denominator"] == 1 and len(terms) == 336, "wrong scalar tape")
    for term in terms:
        need(len(term) == 3, "missing scalar factor")
        for factor in term:
            need(len(factor) == 64 and any(factor) and all(type(v) is int for v in factor),
                 "factor is not a nonzero integer vector of length 64")
    return terms

def parse_blocks():
    data = pinned("block-tape-48.json")
    terms = data["all_primitive_outer_map_contents"]
    need(len(terms) == 48, "wrong block count")
    for h, row in enumerate(terms):
        need(row["slot"] == h and row["content"] == "1", "nonintegral block")
        maps = row["integer_primitive_outer_maps"]
        need(len(maps) == 3 and all(len(m) == 16 for m in maps), "bad block map")
        for m in maps:
            for n in m:
                need(len(n) == 4 and all(len(r) == 4 and all(type(v) is int for v in r) for r in n),
                     "block map is not an integer 4x4 coordinate map")
        yield maps

def index(block, coordinate):
    i, j = divmod(block, 4)
    a, b = divmod(coordinate, 2)
    return 8 * (2 * i + a) + 2 * j + b

def expand_classically(tape):
    for u, v, w in tape:
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    a, b, c = [0] * 64, [0] * 64, [0] * 64
                    for block in range(16):
                        for coord in range(4):
                            h = index(block, coord)
                            a[h] = u[block][2 * i + j][coord]
                            b[h] = v[block][2 * j + k][coord]
                            c[h] = w[block][coord][2 * i + k]
                    yield a, b, c

def target():
    want = [0] * (64**3)
    for i in range(8):
        for j in range(8):
            for k in range(8):
                want[4096 * (8 * i + j) + 64 * (8 * j + k) + 8 * i + k] = 1
    return want

if __name__ == "__main__":
    want = target()
    terms = parse_flat()
    need(multiply_tensor(terms) == want, "scalar Brent identity failed")
    need(multiply_tensor(expand_classically(parse_blocks())) == want, "block Brent identity failed")
    reduced_active = sum(all(any(v & 1 for v in factor) for factor in term) for term in terms)
    print("PASS: 262144 exact scalar coefficients, 336 active integer products.")
    print("PASS: 262144 exact block coefficients from 48 calls, each expanded with 8 classical products.")
    print(f"Active scalar products modulo two: {reduced_active}; not a binary rank claim.")
