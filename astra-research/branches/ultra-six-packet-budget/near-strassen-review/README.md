# Flip-graph hardness at a recursive algorithm's product count

`NEAR-STRASSEN.md` moves the previous fixed-level and first-reduction constructions onto a fast ordinary background. `LINEAR-ORBIT-GUARDS.md` makes even the orbit-quotient overhead O(n). Over any fixed finite field both questions are PSPACE-complete within O(n) products of the ordinary recursive Strassen count. `FAST-SEED.md` extends this to any ray-distinct fixed exact seed, in particular the published characteristic-two 47-term four-square product at 47^h+O(4^h) for n=4^h. These are restrictions on hard input sizes, not new multiplication rank records.

```
set -o pipefail
shasum -a 256 -c SHA256SUMS
python3 -B near_strassen_fixture.py | cmp - expected.json
python3 -B linear_guard_fixture.py | cmp - linear-expected.json
python3 -B at47_seed_check.py | cmp - at47-expected.json
```

The first two replays import helper files from the unchanged sibling `two-flip-review` packet. The last reads the pinned published binary mask tape in the sibling `ultra4-square-pole-escape` branch. The structured certificate checks exact seed coefficients and the tensor-square reshuffle, all literal guard ranks/projections and their cycle symmetry, and the universal signed stencil moments. It represents the huge ordinary products by those exact identities, not a purported dense enumeration. The earlier square reduction and flip fixtures in `two-flip-review` verify their smaller actual endpoints directly and their local moves step by step.
