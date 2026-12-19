# Exact projected E51 leaf saving via a two-row bond

This construction is only for a matrix multiplication leaf with a
specified output coordinate or output corner absent. It is not a full
decomposition of the same rectangular tensor at the lower count.

## A separable use of a missing corner

Write Z for the last adapted row of C, L=d−1 for the last real label,
K for k selected lower-column omissions, and t for the number of
selected rows to bond. Choose J⊆K, |J|=t, with anchor b in J. In the
physical coordinates use

    C_orig[:,u] = C_ext[:,u] + C_ext[:,b] for u∈J\{b},
    A_orig[b,:] = A_ext[b,:] − Σ_(u∈J\{b}) A_ext[u,:].

All other coordinates stay fixed. These two changes are inverse dual
row-index maps, preserving the trace against B. If the external leaf
never needs output coordinates (u,n−1) with u∈J\{b}, set those C_ext
coefficients to zero in the trilinear view. Then Z_u=Z_b for all u in J
in the original basis. This uses just t−1 absent coefficients, all in
one output column of AB. Remaining C entries are unconstrained.

The single E51 synthetic shift ξ=−(Z_b+Z_L) annihilates both real
column-defect forms (C slot1 and slot4) for each u in J: the
two forms are equal on selected rows because lower C column d+u
is physically absent. All previous C paired sums and cubic relations
remain valid by linear restriction. The earlier synthetic correction
in slot1 restores the same d products, not one group per bonded row.
Each extra bonded row contributes d+1 additional omissions relative
to the single C target chart before its A exchanges.

Apply the full incoming/outgoing A exchange for every u in J
(d−k savings per target), and the previous cube/π and synthetic
boundary exchange on every v∈K\J (2 savings per other row).
These charts remain jointly triangular: each target's reserved
z(u,1) determines its own gap before the other swaps and its incoming
low pair on row 1 is controlled by that gap alone. For every other
exterior j the high row–column change affects its outgoing π with
unit coefficient. The pure cubic and weighted slot-5 moves use only
the fixed paired sets already proved. Thus a new bonded row replaces
a 2-saving A row by a d−k saving A row, for net d−k−2 beyond its C gain.
The total further reduction relative to the full unbonded final
construction is

    (t−1)·(2d−k−1).

The masks in an adaptive outer product can admit this projection:
if its output combination supports only one of the larger paired
blocks for each tail coefficient, the Cartesian tail×tail output
corner has no destination; its padded entries are ignored everywhere.

## Explicit leaves

For n=31,d=15,k=4, full 26×31×31 rank is 12,366.
Literal one-coordinate C puncture eliminates 15 terms (12,351).
Bond J={3,4} projects only C_ext[n−1,3], eliminates 25 against the
full witness, and gives rank 12,341 with 99,089 linear operations.
Reproduction: materialize_E51_synthetic_C.py 31 3,4,5,6 3
--formula --A-exchange=bond --structured --bond=4.
The hole's physical coefficient is C trace index 30×26+3=783.
The verifier verify_corner_FMMQ.run takes path, mask string, and
row/inner/output-column coordinate. Independently checked
624,300,196 equations, zero residual, 3 noncommuting blocks.

For J={3,4,5}, the two C holes at (3,n−1),(4,n−1) give 12,316
instead, a 50-product gain, with 99,410 linears and the same exact
integer Brent count and noncommuting checks. Reproduce using
--bond=4,5 and verify_corner_multi_FMMQ.run with row set 3,4,
inner set 30, column set 30, mask2. This confirms two bonded
degrees coexist; it is not two independently counted alternatives.

A different mask omits one corner coefficient in each of A,B,C. A
literal physical restriction is already nontrivial: 12,366→12,339
at tail (3,30,30), with 624,300,196 exact masked Brent identities
and three noncommuting blocks. The wider three-tail scout registers
term omissions only where all nonzero coordinates of the factor
are contained in the deleted corner. Endpoint selection is greedy
and does not prove a global rank lower bound.

## Full composite and parametric lifts

For ordered shape 51×62×61 partition rows (25,26), inner (31,31),
columns (31,30). The ordinary Strassen outer P1 contributes only to
C11 and C22. The local output row 25, column 30 does not occur in
either: the former has only 25 rows and the latter only 30 columns.
Thus this single leaf uses the C-bonded 12,341 scheme relabeled so
its missing row sits at local row 25. P2 and P4 both have C21
destinations and require full 12,366. P3 and P5 require
25×31×30 (axis permutation of the exact 11,806 E43 leaf), P6
requires 26×31×30 (exact 11,933 E43 leaf), P7 the full 12,223 E51.
Arithmetic sum of products is

    12,341 + 2·12,366 + 2·11,806 + 11,933 + 12,223 = 84,841.

The matched cap64 rank-only closure had 84,850 on the sorted shape
(51,61,62). The unpunctured identical wrapper uses 84,866 products;
the one-coordinate-only puncture reaches 84,851 and does not beat
that closure. It is the bonded choice that changes the conclusion.
The complete hierarchy has all 64 exact outer coefficients, 588
masked outer contributions and 3,111 noncommuting dense outputs
replayed, with full exact rational leaves. Read
B-E51-PUNCTURED-COMPOSITE-51x61x62-m84841.json.
A pre-scan misindexed the C block signs and was rejected; the final
calculation and actual replay use C indexed by (row of AB, column of
AB), not the adjoint coefficient storage order.

Generalize to n=2d+1, big row block a=2d−k, small row block a−s,
inner (n,n), columns (n,n−1), 2≤k, 1≤s and k+s≤d−4. The P1
output omits an s×1 corner and fits up to min(s,k−1) bonded extra
rows; use two other full big E51 leaves, one full small E51,
one big E43 (a,n−1,n) and two small E43. Thus the proven
construction formula at shape (4d−2k−s,4d+1,4d+2) is

    3·r51(d,k)+r51(d,k+s)+r43(d,k)+2·r43(d,k+s)
        − min(s,k−1)·(2d−k−1).

This is a finite upper bound and benchmark scope, not a
literature-global claim. All artifacts local; no publication.
