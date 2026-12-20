# Integer finite routing fixture and four compact ordinary square upper counts

The abstract K=2 and K=3 cross-routing proofs explain exact recursive
pressure. This separate fixture tests the practical coordinate map
from a native term tuple to an ordinary rectangular leaf. It is not
a finite rank record.

Partition ordinary 2-square's eight trace monomials into two opposite
copies of a P4. Tensor three copies with middle colors 0,1,2 respectively.
Complementing the two nonmiddle bits gives the second P4 of a layer,
so there are eight disjoint component tuples. The pinned 64-cell
atlas for each tuple partitions it into five shape-(2,2,2)
boxes and six boxes whose axes are a permutation of (2,2,1).
Inflate every physical dimension by 2. Use exact 4-square Strassen²
(49 products) and the existing exact 2×4×4 integer 26-product formula,
with orientation respected. This costs 5*49+6*26=401 products per
component triple and 3208 for a complete ordinary 16-square.
The same small catalog scout priced its best laminar control at 3216;
this is a same-menu comparison, not a catalog bound or proof of its
unrestricted optimality.

The pure Python assembler rechecks both leaves before emitting the
ordinary formula. The independent C++ verifier checked every one
of 16,777,216 Brent coefficients, all 4096 classical nonzeros and
three noncommuting-block products. Source SHA-256 of the fixture is
b83273323a8f880bb53c3593e74c3fed3a74bafbbd3ce8cce872f0b58191b33f.

The same three-layer coordinate replacements give four compact
ordinary integer bounds on sides 2*n^3, for the four independently
verified pinned two-moment integer sources. Use the same exact leaf
menu everywhere: direct Strassen blocks, 26 for 2×4×4, two copies
of it for 2×4×8, and Strassen² for 4×4×4. On triples of all the
same path middle color the endpoint count is 424 and the correlated
count is 415; on triples of pairwise distinct colors it is
410 and 401. Thus for m paths of each middle color the combined
saving against this literal endpoint control is 81*m^3.

| Outer side/native slots | Ordinary target side | New upper count over Z | Saved products in this comparison |
|---|---:|---:|---:|
| 30 / 12132 | 54,000 | 12,409,107,926,976 | 1,119,744,000 |
| 32 / 14602 | 65,536 | 21,654,110,782,633 | 1,612,103,391 |
| 34 / 17076 | 78,608 | 34,645,123,097,208 | 2,320,861,896 |
| 38 / 23202 | 109,744 | 86,992,880,162,613 | 4,409,635,059 |

The larger results are exact compact compositions of verified leaves,
not materialized formulas or a comparison to the fastest algorithms
at those dimensions. The coefficient identities follow from the
literal partitions and exact substitutions. The two verified
templates are extracted from a wider catalog-price scout; the
actual accepted leaf formulas are not inferred from that scout.

Replay from integral-lita:

    python3 -B p4-directional-cross/catalog_cross_fixture.py <new-fixture-path>
    python3 -B p4-directional-cross/catalog_cross_family.py

The compact integer counts and proof artifacts are local only.
