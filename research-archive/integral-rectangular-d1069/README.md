# Three integral rectangular matrix multiplications via independent-vertex dilation

All six archived tapes are exact, integer-coefficient, ordered bilinear
identities. The three constructive tapes use the same
[independent-vertex 48-call identity](../independent-integral-vertex-dilation/)
with exact integer child formulas of lengths 26, 38 and 61. The scalar
coefficients are interpreted centrally; there is no division and the
left-right order of products is unchanged, so the identities apply over
associative rings. These are constructive upper bounds, not tensor-rank
lower bounds or unrestricted priority claims.

| Format | Products | Tested integer control | Products saved | Add/sub in tested circuits (new / control) |
|:--|--:|--:|--:|--:|
| 8×16×16 | 1,248 | 1,254 | 6 | 9,829 / 7,090 |
| 12×16×16 | 1,824 | 1,830 | 6 | 13,410 / 10,979 |
| 16×16×20 | 2,928 | 2,989 | 61 | 22,587 / 14,975 |

The first controls are the author’s integer
[1,254](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/schemes/results/ZT/8x16x16_m1254_ZT.json)
and [1,830](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/schemes/results/Z/12x16x16_m1830_Z.json)
formulas in normalized mathematical coefficient form. The third is a verified
49×61 ordinary tensor product of catalogued 4×4×4 and
[4×4×5](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/schemes/results/addition_reduced_ZT/4x4x5_m61_cr233_fv93_cn452_ZT_reduced.json)
integer algorithms. The tested integer catalogue closure considered ordinary
permutations, products, splits and padding at caps 16/20, including prior
336 and 720. A stronger targeted comparison used the tested parsed integral
outer tapes of maximum side 4 and at most 45 products, all positive
coordinate widths, with leaf prices from the ordinary closure. This is a
**one-stage, coordinate-only** comparison. Its 38,314,500, 120,096,900 and
522,194,100 width plans include monotonicity/bound-pruned plans. The comparison
is not closed under arbitrary gauges or recursive adaptive composition.

The [Lille 1,230](https://fmm.univ-lille.fr/8x16x16.html),
[1,815](https://fmm.univ-lille.fr/12x16x16.html), and
[2,928](https://fmm.univ-lille.fr/16x16x20.html) published rational tapes have
nonintegral individual whole summands; none becomes an integer tape merely
by rescaling its individual factors. This says nothing about alternative
decompositions at those counts. The new circuits have fewer products but more
additions. In the simple uniform weighted model, the break-even product cost
is 456½, 405⅙, or 124 48/61 addition/subtraction units. This is not a timing
or an optimal-circuit claim.

## Portable exact replay

Run `python3 verify.py` with a C++20 compiler available (set `CXX` if needed).
It checks the mathematical product tape and DAG pins, all ordered coefficient
positions with a strict integer overflow guard, each archived addition
schedule symbolically against each signed product term, and the quoted
addition counts. No catalogue installation, private code, or network access
is needed for these exact identities. The frozen comparator-search scope,
source pins, and measured receipts are in `comparison.json`; the replay
checks the six concrete tapes, not the catalogue-wide search.
