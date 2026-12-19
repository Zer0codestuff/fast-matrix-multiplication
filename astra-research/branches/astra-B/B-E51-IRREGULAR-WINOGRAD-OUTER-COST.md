# Unequal-block Winograd wrapper with exactly audited linear cost

For row blocks u≥v, inner blocks n,n, column blocks n,n, Winograd
uses four (u,n,n) and three (v,n,n) leaves, the same rank bound
as the usual Strassen pattern. The exact Winograd outer linear costs,
with sign changes and copies free, are

    A: (u+3v)n
    B: 4n²
    C: (3u+4v)n
    Total: 4n²+(4u+7v)n.

The Strassen direct wrapper costs (u+4v)n, 5n², (3u+5v)n, respectively.
The Winograd saving at the same rank is n²+2vn.
The formulas account for one-sided copies through a zero row block,
not an arithmetic multiplication on a padded full matrix.

The reason each product can use a smaller rectangle is separable.
Its row length is the minimum of the largest active A and output row
blocks; its inner length is the minimum of the largest active A and B
inner blocks; its column length is the minimum of the largest active
B and output column blocks. The entrywise Kronecker writes then retain
only a crop of each product's rectangular output. This remains sound
for arbitrary positive two-part partitions; there can be different
small/big choices in each of the three dimensions.

## Odd E51 worked exact hierarchy

Use partitions (26,25), (31,31), (31,31). Two complete leaf witnesses:

- 26×31×31, 12,366 products, 624,300,196 exact Brent identities, 3
  independent noncommuting block tests.
- 25×31×31, 12,223 products, 577,200,625 exact Brent identities, 3
  independent noncommuting block tests.

Four copies of the first leaf and three of the second yield
51×62×62/86,133, versus 86,255 in the matched earlier closure:
4×12,383 + 3×12,241. The simple plain Strassen wrapper costs 15,004
additional linears on those same leaves. Winograd costs only 12,493,
total **700,146 linear operations** with these explicit leaf tapes.
Both wrappers independently pass all 64 scalar outer coefficients and
dense replay of all 3,162 outputs with noncommuting 2×2 blocks modulo
65,521. The rank proof is rational: the leaves are exactly certified
over Q, and the outer signs and zero-padding/cropping are identities.
The dense block replay adds an independent implementation check.
See B-E51-COMPOSITE-51x62x62-m86133.json and
replay_E51_coupled_51x62x62.py. The independent hierarchy audit
is in D's audit_B_E51_51x62x62_composition_result.json.

## Scope of a row-tail lower bound

Within the standard Strassen orbit, the distinguished rank-one term
has invertible 2×2 coefficient matrices in all three modes. Thus its
two row-sensitive factors cannot be supported on the small row alone,
and it remains one of the four active products on a lone extra row
when u>v. This distinguished term has a full-rank B coefficient
matrix even after any invertible row/inner/column basis change.

Fix a row-tail cell and assume exactly four products active, each
a product of an A-row linear form in two entries and a B-block form.
At least one A-side addition is necessary. Otherwise each of the
two A variables must use two of the four products (rank two for
each corresponding row of B); within each pair the output coefficient
vectors must be independent. Their B coefficient matrices then lie
in the fixed single-row subspace, contradicting the full-rank B
factor above. Similarly the output cannot have its four products
in two disjoint binary addition gates: each goes to only one
output, so the two A coefficient vectors for that output would be
independent and the B matrices would lie in one column subspace.
With at most two binary gates, either they are disjoint or the latter
uses the first and both outputs together depend on at most three
products. No output is a single product since it has bilinear rank two.
Therefore at least three output additions are needed. Winograd attains
one A and three output additions on this row-tail panel. This is only
a lower bound on its A/C outer tail, in the specified rank-seven orbit;
it is not a general arithmetic lower bound for matrix multiplication.

## General exact counter and broader arithmetic portfolio

B_irregular_winograd_cost.py propagates exact formal input masks and
needed product lanes through the actual shared addition DAG, with
separate common/tail panels. It checked the compact formula on 39
row-only fixture choices and independently replays the masked tensor
and all phase wiring forms for each tested orientation/block flip.
All three partitions may be irregular. Example (26,25),(31,30),(31,30)
produces a 12,131-outer-linear Winograd option; do not infer a total
rank or linear count without chosen rational leaf algorithms.

Separate single scalar-operation benchmark: same pad/split/tile and
Kronecker grammar at cap80, earlier available arithmetic constructions
including C-only E51 on both sides, new coupled A/C and rotated
circuits only in contender. Out of 88,560 sorted shapes, 70 improve
at b=4, 1,053 at b=8, 1,212 at b=12. At b=8 the physical
472×552×600 count drops 192,451,136 to 192,350,528 with exact closure
tree replay; the witness uses a rotated rank14,914 leaf with 118,103
linears. B-E51-COUPLED-ARITHMETIC-COMPARE-cap80-b4-8-12.json.gz tracks
that different scope. All are arithmetic-operation counts, not time,
bit-complexity, or observed floating-point stability.

No publication or uploads.
