"""Check the rank-63 flip-component obstruction using only Python integers."""
from collections import Counter, defaultdict
from itertools import product
import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEED_SHA = "590b559f7a524a8693da64bc7628d11d02baf8cfc6dc0f308285b3b6d35dba10"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def support(word):
    return [i for i in range(word.bit_length()) if word >> i & 1]


def coordinates(u, v, w):
    for a, b, c in product(support(u), support(v), support(w)):
        yield (a * 27 + b) * 27 + c


def sum_mod2(words):
    z = 0
    for word in words:
        z ^= word
    return z


def tensor(u, v, w):
    return sum(1 << i for i in coordinates(u, v, w))


def source(seed, upstream):
    factors = [seed[key] for key in "UVW"]
    for rows, size in zip(factors, (9, 27, 27)):
        require(len(rows) == 63 and all(type(t) is int and 0 < t < 2**size for t in rows),
                "bad seed factors")
    if upstream is not None:
        raw = upstream.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == SEED_SHA, "upstream SHA256 mismatch")
        src = json.loads(raw)
        for key in "uvw":
            reduced = [sum((v % 2) << i for i, v in enumerate(row)) for row in src[key]]
            require(seed[key.upper()] == reduced, "seed differs from upstream mod 2")
    return factors


def carry(u, v, w):
    # Compute the full integer difference using the binary rows as 0/1 lifts.
    residual = [0] * (9 * 27 * 27)
    for term in zip(u, v, w):
        for i in coordinates(*term):
            residual[i] += 1
    for i, j, k in product(range(3), range(3), range(9)):
        a, b, c = 3 * i + j, 9 * j + k, 3 * k + i
        residual[(a * 27 + b) * 27 + c] -= 1
    require(all(t % 2 == 0 for t in residual), "invalid binary decomposition")
    return sum(((t // 2) % 2) << i for i, t in enumerate(residual))


def combine(g, rows, mask):
    return sum_mod2(rows[g[i]] for i in support(mask))


def component(u, v, w):
    groups = defaultdict(list)
    for i, row in enumerate(u):
        groups[row].append(i)
    groups = list(groups.values())
    require(Counter(map(len, groups)) == {1: 6, 2: 27, 3: 1}, "wrong U multiplicities")
    for rows in (v, w):
        words = [combine(g, rows, p) for g in groups for p in range(1, 2**len(g))]
        require(0 not in words and len(set(words)) == len(words) == 94,
                "dependent group or intersecting nonzero spans")
    triple, = [g for g in groups if len(g) == 3]
    pair = [12, 39]
    require(triple == [11, 36, 58] and pair in groups, "unexpected seed order")
    return groups, triple, pair


def common_columns(u, v, w, groups, triple, pair):
    for a, b, c in zip(u, v, w):
        for j in range(27):
            yield tensor(a, 1 << j, c)
            yield tensor(a, b, 1 << j)
    for g in groups:
        for i in range(9):
            if g in (triple, pair):
                yield sum_mod2(tensor(1 << i, v[j], w[j]) for j in g)
            else:
                for j, k in product(g, repeat=2):
                    yield tensor(1 << i, v[j], w[k])


def projectors(g, v, w):
    for p, q in product(range(1, 2**len(g)), repeat=2):
        if (p & q).bit_count() % 2:
            b, c = combine(g, v, p), combine(g, w, q)
            yield [tensor(1 << i, b, c) for i in range(9)]


def orthogonal(y, cols):
    return all((y & col).bit_count() % 2 == 0 for col in cols)


def verify(seed, proof, upstream):
    u, v, w = source(seed, upstream)
    e = carry(u, v, w)
    groups, triple, pair = component(u, v, w)
    fixed = list(common_columns(u, v, w, groups, triple, pair))
    left = list(projectors(triple, v, w))
    right = list(projectors(pair, v, w))
    require((len(left), len(right)) == (28, 6), "wrong projector counts")
    cases = set(product(range(len(left)), range(len(right))))
    checked = set()
    for i, indices in enumerate(proof):
        require(all(type(j) is int and 0 <= j < 6561 for j in indices)
                and indices == sorted(set(indices)), "invalid witness support")
        y = sum(1 << j for j in indices)
        require((y & e).bit_count() % 2 == 1, f"witness {i} misses residual")
        require(orthogonal(y, fixed), f"witness {i} fails common columns")
        covered = {(a, b) for a, b in cases
                   if orthogonal(y, left[a]) and orthogonal(y, right[b])}
        print(f"Witness {i+1} has weight {len(indices)} and covers {len(covered)} cases")
        checked.update(covered)
    require(checked == cases, f"{len(cases-checked)} cases not certified")
    print(f"Verified 6561 binary coefficients, carry weight {e.bit_count()}, "
          f"{len(fixed)} common columns, {len(checked)}/{len(cases)} projector cases")
    print("No lift modulo 4 keeps a pair of the triple proportional in this flip component.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=Path, default=HERE / "seed.json")
    parser.add_argument("--proof", type=Path, default=HERE / "witnesses.json")
    parser.add_argument("--upstream", type=Path, help="Optional original ZT JSON for comparison")
    args = parser.parse_args()
    verify(json.loads(args.seed.read_text()), json.loads(args.proof.read_text()), args.upstream)
