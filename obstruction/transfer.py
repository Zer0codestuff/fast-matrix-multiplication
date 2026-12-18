"""Verify the linear implication used in the grouped-lift theorem.

Only the binary outer seed is needed. The 100 tagged columns are the
8*9 and 3*9 block entries after removing identity matrices in the two
special groups, followed by the carry. The proof in README.md explains
why the scalar implication applies separately in every inner coordinate.
"""
import argparse
import json
from pathlib import Path
from itertools import product

from verify import HERE, carry, common_columns, component, require, source, tensor


def reduce_columns(fixed, tagged):
    # Rows of a column are bit positions. Track only tagged coefficients.
    pivots = {}

    def add(column, label):
        while column:
            bit = column & -column
            if bit not in pivots:
                pivots[bit] = column, label
                return None
            previous, tag = pivots[bit]
            column ^= previous
            label ^= tag
        return label

    for column in fixed:
        add(column, 0)
    initial = len(pivots)
    kernel = []
    for i, column in enumerate(tagged):
        relation = add(column, 1 << i)
        if relation is not None:
            kernel.append(relation)
    return initial, len(pivots), kernel


def special(v, w, group):
    # Index the block rows by W and the block columns by V.
    # The final diagonal block was set to zero using an identity matrix.
    for i, j in list(product(group, repeat=2))[:-1]:
        for a in range(9):
            yield tensor(1 << a, v[j], w[i])


def contract(label, offset, blocks, mask):
    result = []
    for j in range(blocks):
        row = label >> (offset + 9 * j)
        result.append((row & mask).bit_count() % 2)
    return result + [0]


def check_relation(label):
    f = label >> 99
    p = contract(label, 72, 3, 64)
    q = contract(label, 72, 3, 264)
    s, t = p[0], q[0]
    require(p == [s, 0, 0, 0], "failed S implication")
    require(q == [t, t, 0, 0], "failed T implication")
    x = contract(label, 0, 8, 452)
    y = contract(label, 0, 8, 510)
    require(x == [f, 0, 0, 0, f ^ s, 0, 0, 0, 0], "failed X implication")
    require(y == [t, 0, 0, 0, f ^ t, 0, 0, 0, 0], "failed Y implication")


def rank_bound(d, r2):
    """Minimum r3 forced by the proof for inner area d and pair rank r2."""
    require(r2 >= d, "pair rank below flattening rank")
    slack = r2 - d - int(r2 < 2 * d)
    require(slack >= 0, "impossible pair dimension")
    return min(3 * d, 3 * d - slack // 2 + 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=Path, default=HERE / "seed.json")
    parser.add_argument("--upstream", type=Path)
    args = parser.parse_args()
    u, v, w = source(json.loads(args.seed.read_text()), args.upstream)
    groups, triple, pair = component(u, v, w)
    fixed = list(common_columns(u, v, w, groups, triple, pair))
    tagged = [*special(v, w, triple), *special(v, w, pair), carry(u, v, w)]
    require(len(tagged) == 100, "incorrect special columns")
    initial, total, relations = reduce_columns(fixed, tagged)
    require((initial, total, len(relations)) == (4070, 4153, 17), "rank mismatch")
    require(any(row >> 99 for row in relations), "no inhomogeneous example")
    for row in relations:
        check_relation(row)
    print(f"Verified the transfer identities on {len(relations)} kernel generators.")
    print(f"Common rank {initial}, augmented rank {total}, {len(tagged)} tagged columns.")
    # Hopcroft and Kerr give the external F2 lower bound r2 >= 15.
    for r2 in range(15, 42):
        require(r2 + rank_bound(9, r2) >= 42, "arithmetic bound failed")
    print("Given the F2 pair bound 15, every grouped mod-4 lift needs at least "
          f"{6*9 + 26*15 + 42} products.")


if __name__ == "__main__":
    main()
