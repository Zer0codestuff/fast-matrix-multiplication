# Unequal-width shared-factor grouping: eight exact tail families

Let `R_e(2d)=(8d³+36d²+34d+12)/3` be the pinned even LITA upper bound.
For every integer d≥4 and a,b,c∈{0,1}, the format
`(4d+a,8d+b,7d+c)` has the following rational rank upper bounds.
The table reports the increment above `23 R_e(2d)`.

| extras (a,b,c) | increment | leaf counts with 0,1,2,3 extras |
|---|---:|---|
| 000 | 0 | 23,0,0,0 |
| 001 | 16d²+32d−24 | 15,8,0,0 |
| 010 | 16d²+32d−24 | 15,8,0,0 |
| 011 | 32d²+64d−40 | 9,12,2,0 |
| 100 | 28d²+56d−42 | 9,14,0,0 |
| 101 | 44d²+88d−46 | 6,12,5,0 |
| 110 | 44d²+88d−46 | 6,12,5,0 |
| 111 | 60d²+122d−46 | 4,9,9,1 |

**Mechanism.** The pinned Perminov 2×4×7/r46 exact integer outer
scheme partitions its 46 terms into 23 pairs with projectively
equal first factor. Base coordinates are (2d,2d,d) wide on the
three axes. For each group, pad its common first factor to the
maximal row and inner extents needed by either slot; zero-extend
each other factor and concatenate its needed column extents.
The two disjoint output column intervals are recovered and sent
through their separate outer output factors. Multiplication by
the common factor is distributive across these two intervals.
This is valid over a noncommutative algebra with central rational
coefficients as well. If a target has an extra coordinate at a
chosen outer block, a slot sees it iff both adjacent outer factors
touch that block. Consequently each grouped slot sees the OR of the
two tests on each common dimension, and the SUM of the tests on
the concatenated dimension.

F11_uniform_grouped_small_tails.py enumerates the 2/4/7 possible
coordinate positions for the single extra coordinate in each axis
(no isotropy search claimed) and checks the above histograms in the
pinned outer. Positions are 0-based in its exact slot ordering. The
listed choices never cause two extra coordinates in one grouped
leaf on the concatenated dimension. Thus a grouped leaf with k
extras can use exactly k raised dimensions of the odd LITA / E35
native formulas on `2d+1`. Its excess rank over `R_e(2d)` is
0 for k=0, `2d²+4d−3` for k=1, `4d²+8d−2` for k=2, and
`6d²+14d−1` for k=3. Combining gives the table. The (011)
placement differs from (001): moving the column tail avoids some
overlap with the enlarged middle axis.

Example d=8, (a,b,c)=(0,0,1): shape 32×64×57 uses 15×2228 +
8×2385 = **52,500**, versus best homogeneous F08 prior 53,292.
The 792 saving equals what this allocation beats by compared to
the same even base plus one separately computed output column.
Uniformly the k=1 last-axis family saves (16d²−32d+24) against
the homogeneous (000) construction plus that exact rank-one-axis
matrix-vector append, not against an unbounded global prior.
Example d=12, (100): shape 49×96×84 uses 9×6476 +14×6809 =
**153,610**. Its same-family even base is 148,948; the rank to add
the one row naively (and optimally when considered as a standalone
row product) is 8,064, so the exact in-family saving is 3,402.
Do not confuse this with the stronger catalog-wide control,
which can e.g. pad the known 50×96×84 bound 156,607.

**Attribution.** Perminov's published builder at commit
b764e5cabd3f215af00368b3f06a16319b82cae9 already concatenates
uniform-width common-factor buds (see
`src/entities/serendipitous_product_builder.py::__add_u_flips` and
the two cyclic analogues). The (000) family and the equal-width
rule are not method novelty. These formulas combine that existing
shared-factor mechanism with nonuniform per-slot support clipping,
thus simultaneously choosing different square/E35 leaves.
Lacelle v3 §§4.6–4.7 and 5 discusses per-slot clipping and related
cross-leaf fusion, including Pan aggregation; it does not license a
priority claim for this simple combined rule. All results are
exact bilinear-product upper bounds over Q; no exponent claim.
