# Odd one-defect C-star: nested output-zero flags and directed face pricing

Native shape ((2d,2d+1,2d+1)), (dge5); compared only on a fixed
masked tensor. Let the physical zero pattern on trace C include
a Ferrers diagram with widths (w_X,w_1,ldots,w_s), where (sle
d-2). Choose all (s) ordinary marks outside 0 and (L=d-1).
Assign C-row 0 to native long cohort (X) and rows (1,ldots,s)
to the individual independent native row-sum rays (r_i). A basis
extension makes every one a literal coordinate; it is not the looser
row-space basis used in the original rectangle proof. In the short
dual axis order the full pairs ((alpha_i,eta_i)), interleaved by
mark (i), then the remaining pure upper cohort rays starting with
(alpha_0), then all other independent cohort rays. Their independence
follows from the strong-cohort determinant. The output holes are
arbitrary prescribed Ferrers slots after free row/column permutations.

Write (V_i) for the subset of marks whose whole pair lies in the
length-(w_i) prefix. If (V_isetminus{i}) is nonempty, impose
one invariant C differential potential (s_i=P_C(i,j_0)), using any
(j_0in V_isetminus{i}). For every (jin V_i), the two physical
components of P and Q vanish. The missing adapted column of native C
contributes a common offset on the upper side and its negative on the
lower side, exactly as for the original imputed rectangle. Consequently
(P_C(i,j)=Q_C(i,j)=0) after shifting. On an active row this same
potential kills (P_C(i,D)) by the signed synthetic closure; no
potential is needed on inactive rows. When the prefix extends beyond
all marked pairs, each additional upper-only ray also yields
(P_C(i,j)=0). For (j=0) the untouched anchor has (P_C(0,0)=0).

Define (E={i	o j:i
e j, jin V_i}), (D_0) the active marks
with (iin V_i), and (m) the number of active rows. The conservative
ledger is:
- (d(w_X+[w_X=2d])) strong axial cohort terms in the one-cut chart;
- two edge terms (2 and 7) per (E) arrow; slot 10 when (jin D_0);
  slot 3 when the reverse arrow is present and both diagonals qualify;
- four vertex terms per (D_0), one forward boundary term per active
  row, one/two additional edge terms for each extra included upper-only
  ray (two if it is (alpha_0));
- one exact face pivot per directed 3-cycle in (E), once up to
  cyclic rotation. The C-only 8+6 proof only assumes the three arcs
  of that orientation, so the reverse cycle need not exist.
- subtract the old (2,3) gamma overlap over edge slots 3,10, and
  charge up to (3m+2) originally-zero returns (2m row-0 edge
  entries, m+1 row-0 column entries, and one boundary).
  If both old C slots at (2,3) are zero, re-anchor Gamma_B to (L,3);
  both of its new zeros are disjoint from the charged families.

The ledger uses no converse on possible cancellations. It subsumes
nonclique arrows and directed-only cycles; it is not the sum of an
independent rectangular rebate with a second Ferrers rebate. Exact
constructor: `E35_odd_Cstar_ferrers_exact.py`. Price and guillotine
control: `E35_odd_Cstar_ferrers_price.py`.

## Same-hole finite control

(d=8), profile (12,12,10,8,6,6), i.e. 54 literal trace-C holes.
The directed graph has 17 useful arcs, three qualified diagonals,
and 12 oriented face pivots (rather than the two of its first
three-mark clique). Same coordinate bases, masks, and gamma choice:
unshifted 2444, three-mark core extension **2407**, full flag **2383**.
Each exact archive has all 21,381,376 Brent entries and +3 blocks
verified. However the same-mask guillotine split portfolio gives
**2356**, better by 27 than 2383; do not report the fixture as a
portfolio win. Full flag archive
`16x17x17_m2383_Q_B-E35-ODD-CSTAR-FERRERS-s5-anchors23-73-23-C-only-cohort-one-defect-profile12-12-10-8-6-6-certificate.json`.
