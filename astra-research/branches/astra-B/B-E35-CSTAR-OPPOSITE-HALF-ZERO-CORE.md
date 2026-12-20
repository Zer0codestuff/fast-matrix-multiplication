# Opposite half-colours: zero nonlocal core, two boundary products per arc

Use signed colour matrices with rows `(Y_0,Y_1)` and
`(-Y_2,-Y_3)`. In phase A take (Y_0+Y_2=Y_1+Y_3=0),
so each marked colour matrix has image in (u=(1,1)^T).
In C impose (Y_0+Y_1=Y_2+Y_3=0), so its marked colour
matrices annihilate (u). This removes the whole cycle
`tr(A_ij B_jk C_ki)` when the three
vertices are distinct, with **no constraint on B**. Replacing
the raw triangle packet therefore needs no inner M_m at all.

## Literal geometry and its narrowed versions

Take m labels in 1,…,d−2 and the raw rebase P,Q. In the shared
short axis I, the span of A row pairs p_i+q_i and C column
pairs α_j−β_j are independent, mutually orthogonal and can be
placed on disjoint m-coordinate sets. On the other two axes
A uses both individual columns α_j,β_j and C uses both
individual rows p_i,q_i. The masks thus have sizes m×2m
in A and 2m×m in C (two opposite orientations on the common
axis), and none in B.

On the one-defect odd witness, the A constraints are raw
row-pair identities. In C the raw two horizontal pair sums
before the coherent shift are opposite; they each depend only
on the selected column, not on the selected row. Indeed the
physical column differences kill the contributions from all
selected individual raw rows, leaving precisely the column
offset a_j+b_j already common to the row. The mode-C
differential potential s_j cancels one sum and reverses the
other, using the synthetic value to enforce weighted closure.
The C potential substitution is exact by the separate
uniform polarization proof in
`B-E35-LOGICAL-POTENTIAL-DERIVATIVE-THEOREM.md`.
For even LITA, the paired basis directly kills the two C sums
without any E35 potential or synthetic completion.

C can instead keep the m row sums p_i+q_i and just m−1
differences p_i−p_anchor. The raw horizontal pair totals
remain opposite and the first becomes constant across the
selected rows for each column; the same differential
potential still cancels it. This **2m−1 by m** mask is strict
subset of the old support constraints, not then the same
masked tensor as the wide variant. For two defects, the A and
C potentials are jointly available and the dual A compression
uses the m differences α_j−β_j plus m−1 differences α_j−α_anchor.
Then P_A,Q_A are opposite and depend only on the row, so A
can independently cancel them. This realizes m×(2m−1)
and (2m−1)×m together. The mixed-derivative certificate in the
cited theorem is essential; applying arbitrary A and C
potential substitutions on one-defect stock is invalid.

There is also a compatible extra B band: enforce only
(P_B=Y_0+Y_2=0), or both (P_B=Q_B=0). Its row span
is (p_i+q_i) on J and its column span is α_j on K for
P-only, or both α_j,β_j for the full band. Native basis uses
the advertised row/column pairing rank to choose common
coordinate slots; finite physical replay checks this pairing
exactly. Because (P_B=0), one additional repeat disappears.
For every marked ordinary arc the literal recipient slot8
has B factor P_B, and slot0 has B factor Q_B. Both were
active and disjoint from the wide A/C stock charge; none
is one of the Γ-deleted slots. The corresponding terms of
the new two-arc expansion also vanish, so no surcharge is
necessary for their missing receivers. Therefore the P-band
subtracts another 2m(m−1) from the precompression upper
bound (one stock receiver and one repeat) and the P/Q-band
subtracts 3m(m−1) (two stock receivers and one repeat).
The band does not modify the other two maps except for a
coordinate rebase preserving their literal respective masks.
B has a genuinely different masked tensor in each version,
so compare each separately to its own local face control.

## Four receivers, two genuinely new products

For each directed arc, the two-arc sectors are expressed
using four existing edge products with their third factors
updated. The fixed pairs match, up to sign and rational
scale, to A⊗B slots8,0 and B⊗C slots7,2. The remaining
two new repeats are

* A⊗B: (D_A D_B) times the incoming (P_C)-moment;
* B⊗C: (P_B P_C) times the outgoing (D_A)-moment;

with one-arc corrections incorporated into the same six
third factors. Here (P=Y_0+Y_2,D=Y_0+Y_1) and a moment
sums arcs not containing the other endpoint. The exact
16-row one-arc certificate and three independent directional
pair identities are in
`B-E35-CSTAR-OPPOSITE-HALF-ZERO-CORE-EXACT.json`.
21 dense rational controls compare the combined expression
against the original angular coefficients.

For the wide masks, uniform conservative odd charge:
six stock edge slots 1,4,5,6,9,11 on each ordinary arrow,
at most four already dead at Γ; two stock columns per arrow;
six vertex slots per selected vertex; deduct at most 3m+2
revived factors from the coherent mode-C perturbation.
This gives net ordinary rebate at least (8m²−5m−6).
The explicit fixture ledgers often show another 2m raw zeros,
which the uniform comparison does not charge. Thus the
one-defect rank of the masked tensor is at most
`R_1(d) - 16 C(m,3) - 6m² + 3m + 6`, before common-leg
compression. The even charge is six edge slots per ordinary
arrow, for `R_even(2d) - 16 C(m,3) - 4m(m-1)`.
The proof does not use any reservoir rebate. The narrowing
changes the stock-zero count; wide-mask rank prices must not
be silently assigned to narrowed masks.

## Exact physical fixtures

Same masks and same global common-leg compressor for each
row; all witnesses checked over Q for all physical Brent
coefficients and three additional block trials:

| format, marks, geometry | local face control | opposite-half |
|---|---:|---:|
| 16×17×17, m5, wide | 2326 | 2226 |
| 16³, m5, even wide | 2088 | 1988 |
| 32×33×33, m8, wide | 14703 | 14031 |
| 16×17×17, m5, narrowed C | 2336 | 2236 |
| 16×16×17, m5, two-defect double narrowing | 2236 | 2136 |
| 16×17×17, m5, extra B P-band | 2306 | 2186 |
| 16×17×17, m5, extra B P/Q-band | 2266 | 2136 |

In the wide odd m5 case the same factored forward compiler,
exact compression and target-optimized output transpose
give **2226 products +21439 linear operations**, compared
with **2326+21964**. Gate classes are signed add/sub and
arbitrary nonunit scalar multiplication, separately counted
in the two tape archives. Both independently replay all
normalized factors against the separately verified physical
archive; no runtime comparison is implied.

## Propagation caveat

At d16,m8, the stronger **identical-mask** macro control is
now fully physical: **14,633 vs 14,031**, not merely the
14,634 nominal partition price. The 8×17×33 component drops
one genuine zero product, so the four parts are
2,718+7,302+2,228+2,385. Each reconstructed leaf and both full
masked archives verify exactly; 1,214,383,104 Brent entries
and three noncommuting blocks apiece. Manifest
`32x33x33_m14633_Q_B-E35-OPPOSITE-HALF-d16-EXACT-MACRO-SPLIT-certificate.json`.

The same-mask macro price is an exact partition DP on 8
disjoint live category cells (23 allowed macro rectangles),
not a lower bound for arbitrary masked algorithms. The
conservative cap96 scans give 307 odd and 333 even masked
wins, zero simple restored full formats. In compositional
stencils, non-prefix fixed injections per original block
label let the two short-axis masked sets be complementary.
Every off-diagonal cancellation in the outer identity still
holds: matching ordered triples receive a common set of
maps independent of the stencil product index. 1,188 of
6,100 early layouts improve the exact same staggered stencil
and current macro charges, but none beats the pinned broad
matrix-multiplication portfolio. No unmasked record is claimed.
