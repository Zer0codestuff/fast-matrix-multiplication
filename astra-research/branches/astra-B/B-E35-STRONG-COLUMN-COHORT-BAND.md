# E35: an incident column-defect cohort saves d products per missing column

Take the strong E35 two-cut construction with native shape (2d,2d,2d+1), short axes 0,1 and long axis 2. Denote the extra adapted coordinate by X=2d, L=d−1 and the synthetic raw vertex by D=d. This note uses the anchored-on-(2,3) gamma source with the improved two consecutive completions (shape (2d,2d,2d+1), products R_odd−4d(d+1)−6d−2).

## Coefficient identity and exact count

In native **C**, `column(i,j)` slots 1 and 4 carry the raw first/second column-defect factor. Its left coefficient is the same weighted all-ones vector e in both cases. E35 already proves (P^T e=t,e_X) with (t=d−2). The right short-axis coefficient before removal is the corresponding raw Q row (with signs/weights allowed); the synthetic second one uses the signed sum of the Q rows. The first, synthetic, defect factor is a nonzero multiple of C[X,X], since Q[D] has no other adapted coordinate entries. It is the E35 pivot `column(D,0),slot1` forcing exactly C[X,X]=0. Consequently every surviving column-defect form of native C remains supported on row X, with short right coefficients inherited by simply dropping the last Q component. The second cut never changes C.

The precise surviving factor cohorts, counting every allowed ordered partner j≠i in {0,...,d}, are

| slot, index | projective short direction on C[X,:] | multiplicity |
|---|---|---:|
| 1, 0≤i<L | e_i + e_L | d |
| 1, i=L | e_L | d |
| 4, 1≤i<L | e_i + e_L − e_(d+i) | d |
| 4, i=L | e_L + Σ_(0≤i<L) e_(d+i) − e_(2d−1) | d |
| 4, i=D | e_(2d−1) | d |

Slot1 at i=D is the former pivot cohort. Slot4 at i=0 is the cohort killed by the rotated star in the second E35 completion: its A factor is the common Y2(0,j)+Y3(0,j) (including j=D and weighted closure for j=L). The other listed cohorts are disjoint from E35's `A/B` structural two-row drop (different defect phase), the C star kills on slot5 with source row0 (their B-defect duplicates already gone), and all non-column star kills. This uses the exact total E35 survivor accounting. The synthetic slot4 direction follows because `Q_upper−Q_lower` gives zero short upper block and Σ rows S=e_L in the lower block; the extra upper raw row has only X.

The first d directions are a unimodular upper basis. Modulo them the middle lower block contains the individual e_(d+i) for 1≤i<L; the last direction supplies e_(2d−1), and the all-lower sum then supplies e_d with coefficient +1. The full 2d×2d short direction matrix is thus unimodular over Z. Each selected short direction occurs in **d distinct products**; hence any w of them can be packed in an absent band of width w in row X by changing the basis of the short axis. For w≤d one may use e_L and w−1 of the first directions to need only w−1 elementary shears, plus coordinate permutations. In a projected circuit the survivor bound is

    r_E35(d) − d·w,      1 ≤ w ≤ 2d.

Within these 2d displayed cohorts d·w is also the maximum possible saving with one short width-w band: the directions are independent, and each occurs d times. There is no claim of optimality for all decompositions or full (non-projected) tensors.

## Axis reversal matters

To get an output hole, map native axes by (2,1,0) to (2d+1,2d,2d). Under this reversal the C form is transposed but is still the third factor: the native left X becomes the long output row, the short direction vectors above specify output columns. The C factor can also represent an unused input band by another rotation. The weaker earlier bound 2 min(w,d)+[w≥d] used the *other* incident factor; it remains useful for simultaneous two-leg masks. An output row other than the last is a free coordinate permutation.

## Exact isolated witnesses

- d=7, w=7, independently materialized for both starts 0 and 7: `15x14x14_m1660_Q_B-strong-row-band-hole-14-{0,7}-7.txt.gz`, each 8,643,600 masked Brent entries, 0 violations, 3 noncommuting trials.
- d=8, w=8: `17x16x16_m2321_Q_B-strong-row-band-hole-16-0-8.txt.gz`, all 18,939,904 masked Brent entries, 0 violations, 3 noncommuting trials.
- Creator `materialize_E35_strong_row_band.py`. Exact source tags and all packed factors checked; each leaf carries a certificate with basis and omitted tags.
- Raw local d7 source `14x14x15_m1709_Q_odd_LITA_successive_defect_fill.txt.gz` (matching `-tags.json` in branch B); d8 `../astra-E/16x16x17_m2385_Q_odd_LITA_successive_defect_fill.txt.gz` (matching `-tags.json` in branch E). All actions local.

## Two incident holes, same long row

Use the cyclic rotation (2,0,1), not the reversal, so that native C
defect forms become input A row covectors e_X and the earlier
edge/vertex/boundary family of native B becomes output C row vector
g=e_0+e_L+e_X. Both wanted masks can be on the very same physical row X,
with independently chosen inner columns in A and output columns in C.

Choose the long-axis basis change L equal to identity except for its
last column g. Then e_X^T L=e_X^T and L^(-1)g=e_X. Thus each family is
simultaneously concentrated into the same row of its own factor leg.
Independent basis changes in the other two dimensions put the desired
short fractions into their masks; the tensor contracts invariantly
under these basis changes. The rank families are disjoint by tag type.
Consequently

    r <= r_E35(d) − d·w_A − (2 min(w_C,d)+[w_C≥d]).

The reflected/cyclic version exchanges which incident mask pays the
strong price. For an eligible inner leaf, use the larger of those two
discounts. If one mask is empty choose the strong orientation on the
other. The d7 fixture `15x14x14_m1645_Q_B-dual-incident-band-14-A0-7-C0-7.txt.gz`
has both 7-column masks, 64 terms removed (49 column-correction, 15
edge/vertex/boundary), and all 8,643,600 masked coefficients verified
with three noncommuting trials. Materializer
`materialize_E35_dual_incident_bands.py`.

In terms of k retained output columns of row X, the single-band cost
is r_even(2d)+4d−3+d·k, since r_E35−2d²=r_even+4d−3. Computing the row
separately instead costs r_even+2d·k; choose the stronger bound, which
is the projected E35 strategy for k≥4, and the separate alternative
for k≤3. A leaf does not compute entries that are masked.

## Unpaired outer frontier comparison

The same specialization applies inside an arbitrary signed outer
formula: in an adaptive leaf, an incident corner is missing precisely
when none of the outer factor's nonzero block pairs simultaneously
has the two high local widths. Treat the two incident corners
separately and apply the formula above to the eligible strong two-cut
E35 leaf. Rank control uses exactly the same ordered stencil choices,
partitions and short leaves; comparator includes older weak masks
and the broad F05/D cap96, published grouped sources and coupled
local prior. Balanced scan at cap64 over the archived source set
with outer dimensions ≤5 yields 4 strict 6-product gains, all from
one 2×3×4/20 source (`B-E35-OUTER-MASK-BAND-CAP64-o5.rows`).
For example 31×49×64/45,303, earlier 45,309, is an exact flat witness:
9,450,950,656 Brent coefficients with three block controls. The 20
leaf rank table and literal row/column masks are in its certificate.

## Broader exact comparisons and arithmetic

The preceding 4 unpaired gains are **not** frontier improvements
against a wider exact gauge pool. Adding all tested one- and two-axis
shears to both sides produced 457 distinct support stencils and
35,646 width cases. Common unpunctured choices improve the same
two displayed examples to 45,292 and 45,826. The old exact archives
remain valid expressions, not preferred algorithms in that broader
scope. See B-E35-MATCHED-OUTER-SHEAR-PALETTE-double.json.

The same stronger gauge extension for grouped leaves gives:

| Shape | matched weak bands / support incidence | strong incidence | full exact Brent |
|---|---:|---:|---:|
| 28×44×49 | 29,750 | **29,648** | 3,644,295,424 zero |
| 49×64×39 | 56,271 | **56,265** | 14,958,268,416 zero |
| 49×64×40 | 56,647 | 56,647 | 15,735,193,600 zero |

All full archives also passed three independent noncommuting block
checks. The first uses three 7-column bands, the second is a truly
internal one-column support hole inside a joined band with equal
effective row extents. The third is unpunctured and should not be
credited to the new mask. The narrower unchanged-group rank gains
56,450→56,403 and 56,787→56,740 remain fully certified under their
specific untransformed wrapper. Ledger
B-E35-MATCHED-GROUPED-SHEAR-PALETTE-double.json; artifacts end in
B-E35-sheared-strong-band-rematch.

For the d8 8-column band, RREF of the selected cohort span reveals a
coordinate 8-plane. Relocating it therefore needs no short-axis shears.
Merged with the structured E35 DAG this gives **2,321 products and
21,913 linears**, versus the matched weaker band cost **2,368 and
21,944**. Counts include nonunit constants, with signs and copies
free; both complete projected tensors independently passed exact
masked Brent with 3 blocks in the tuned arithmetic gauge. The
coordinate optimum is within a 534-plane fixed-DAG search, not optimal
linear algebra over all bases. RREF alone removes 192 linears
relative to using each selected covector as an individual basis
column. Conservative full matched fixed-wrapper shared-DAG ledgers
(B-E35-STRONG-GROUPED-ARITHMETIC-49x64x39/40.json) improve respectively
2,971,521→2,971,490 and 2,892,002→2,891,971 linears and save 47
products each. These are counts, not measured wall-time speedups.
