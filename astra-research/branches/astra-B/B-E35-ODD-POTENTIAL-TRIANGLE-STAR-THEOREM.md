# Odd E35 masked face/edge elimination with compatible logical potentials

Local only. This is a masked matrix multiplication construction, **not**
a rank bound improvement for unrestricted matrix multiplication. Use source
`(2d,2d,2d+1)`, d≥5, with the two successive explicit E35 defects and the
common anchor (2,3) for the phase-specific closing constants. Its ordinary
count is `R₂=Rodd(2d+1)−4d(d+1)−6d−2`.
Choose the ordinary label set S={1,…,s}, with 3≤s≤d−1. The source labels 0
and D=d are not in S.

Let P=Y0+Y2, Q=Y1+Y3 and write the physical A-mask as an s × (s−1)
rectangle and the physical C-mask as an s × (2s−1) rectangle. B is unmasked.
On the shared short axis exactly s−1 of the masked A rows must lie among
the masked C columns. The basis theorem justifies this for arbitrary
physical positions with the same incidence. Write H for the raw-to-
adapted coordinate map (P/t left, Q right in the code). For every h in S
take the native row functional formed by the **sum** of the two row
halves. On a column axis use normalized upper differences (j−j₀);
on the wide axis also take upper-minus-lower paired covectors for all
j in S. The thin and fat spaces have dimensions s−1 and 2s−1; on the
shared axis their pairing with the native row space has rank s−1, because
the second s directions pair to zero. All these differences avoid the
deleted adapted X coordinate. The induced identities before shifting
are that P_A and P_C are each constant in j across S for every row in
S, and P_C+Q_C=0 there. Apply the uniform E35 logical-potential theorem
to phases A and C independently with P-ghost zero and Q-ghost s_h equal
to that constant, ordinary h outside S set to zero and the synthetic
weight forced by Σ w_h s_h=0. This sets P_A=P_C=Q_C=0 on S×S.

## Counted omissions, with old support losses included

The pinned source has gamma-zero edge slots 3,4,5,9,10,11 on the
single arrow (2,3), and three additional families of zeros:
1. structural column corrections set to zero by the physical defects
   (including the old extra synthetic row D); independent of logical
   potentials;
2. the phase-local row-0 edge, vertex, column and boundary zeros of
   the two stock completions, itemized in `compile_E35_odd_steiner.py::drops`;
3. no further zeros need be assumed in the count.

For i,j∈S, i≠j, use the direct ordinary recipes. In raw slot numbering,
slot 2 contains Q_C, slots 6/7 contain P_A/P_C, and slots 9/10 contain
respectively −(P_A(i,j)+ell_A(j)) and −(P_C(i,j)+ell_C(j)).
The diagonal ell_A=ell_C=0 because Y0(j,j)=Γ and P(j,j)=0. Slot 3
contains the C combination
`Q_C(j,i)+P_C(i,j)+P_C(j,j)+Q_C(i,i)`, zero. Hence six zeros per
ordered inner edge, with exactly three overlaps with the old gamma
arrow (slots 3,9,10). Likewise ell_A=ell_C=u_C=0 kills vertex slots
1,2,3,4,5 for every i∈S. None overlaps row 0.

The most that can come back from the old chart is:
- four row-0 edge tags per selected j (slots 0,1,3,4 on 0→j): their
  affected factor is Y2+Y3 or Y2+Y3+ell0, and its change is −s_j;
- s+1 terms in row-0 column slot4, with targets j∈S or D. The other
  prospective family, slot5, remains zero by the short-row B defect;
- the two row-0 boundary slots 15,16. The vertex zeros use ell0, which
  is unchanged. The anchor π uses Y1(i,j)+Y2(j,i)−Γ, invariant under
  each differential. The extra synthetic-row column terms are fixed
  raw defects.

Thus the drop relative to R₂ is at least
`6s(s−1)+5s−3−(5s+3)=6s(s−1)−6`. No gauge optimum is implied.
The exact tag deltas agree at d=6,7,8,12, with s=3,…,7 and s=11.

## Three disjoint sources of pair pivots

**Faces.** The 8+3 relation in `B-EVEN-LITA-TRIANGLE-STAR-FUSION-THEOREM.md`
holds on the same symbolic ordinary packets in odd E35. Per orientation
the dyads of six mixed terms minus two cubes, plus three preexisting
edge slot 1 dyads, sum to zero. Pick one triangular pivot per orientation
whose A,C and B factors survive; if any angular product is already zero
the associated packet can instead pay its one drop with that uncounted
zero. Shared edge slot 1 is not one of the charged omissions. The B
factor there is `2Y3(j,i)+2Γ−col_sum3(i)−row_sum3(j)` and cannot vanish:
set the independent raw ordinary X3(j,i)=1 and all other independent
raw entries zero. The diagonal potential and Γ do not change; the
weighted row sum remains constant (the synthetic lower-column closure
cancels the off-diagonal change), and the column sum at i changes by 1
as the synthetic lower row is structurally zero. The resulting
coefficient is 1. Independence of these raw entries on B follows from
the rebase: only the synthetic-upper raw row carries the removed
physical adapted row, and the 2d real raw rows are independent
(the omitted raw row is expressed using the same weighted row closure).
If an edge's A⊗C dyad is zero, simply omit it from the relation. Distinct
oriented packets use distinct angular tags and the edge recipients can
receive all updates. Count −2 binom(s,3).

**Weighted rows.** For every h∈S, column slot4 carries the same C
defect on the whole row. Its A factor is proportional to Z_A(h,j)
=Y2+Y3, whose weighted sum over j including D is zero by raw
lower-half closure and weighted potential closure. The diagonal
Z_A(h,h)=ell_A(h)=0, so no missing diagonal adjustment. The B factor
is a single fixed raw defect times the j weight, so either every
surviving nonzero dyad participates or the row already gives an
uncounted zero product. Eliminate one from each packet. These packets
share no face pivots or originally charged column tags. Count −s.
This is the same row-closure mechanism as earlier E51, but a different
constraint makes the diagonal vanish in this source.

**Closing Gamma.** The dense remaining candidate from the finite Gram
is exactly the derivative of the identity with respect to the free
closing scalar Γ_B. The raw derivative vector is not an available
pair relation in the unmasked source: B's two anchored π slots (3,10)
at (2,3) were zero but their A⊗C factors need not vanish. Here precisely
these two A⊗C pairs vanish by the two-mask construction. Every
other stock zero is either in A/C or has zero Γ_B derivative
(all column-correction factors are independent of Γ_B). If a further
nonzero derivative hits a B-only zero, that product is an uncharged
exact zero of this construction and suffices to pay the rebate instead.
Otherwise substitute the completed face-pivot equations in the
derivative vector. The boundary(0) slot0 coefficient is 3 before
normalization (differentiate its symmetric closing formula); its tag
is outside every counted family and all prior pivots. If its product
vanishes this tag pays the extra drop directly. If it survives, it
is a valid nonzero pivot in the Gamma pair relation. Count −1.

The resulting constructive bound is
`R₂ − 6s(s−1) + 6 − 2 binom(s,3) − s − 1`.
The extra small central/row-0 pair found by complete Gram is **not**
included in the uniform count. `E35_odd_triangle_star_potential_materialize.py
--analytic-pairs` checks all coefficients of selected pair relations
over Q, then full Brent and three noncommuting block trials.

## Comparisons and limits

- d8,s3: 2353 after faces, then 2348 after four short and one dense
  pair lifts; 18,939,904 Brent +3 zero. A F77-based physical control
  with the exact same holes uses 2334, stronger than the older split
  control or no-mask stock comparison.
- d8,s4: 2311 after faces and 2306 after five more pivots, all exact.
  The physically rebuilt same-mask F77 control also reaches 2306
  **before** its own pair pass; no win from comparison to its
  original 2309 formula. Final exact dense-pivot passes are separate.
- d8,s7: 2061 after symbolic row and Gamma pivots. Even core plus
  final strip gives 2120, but the much stronger priced guillotine
  control on identical masks is 1597, so this is not competitive.
- d8,s8 with all real labels is a separate finite witness at 1934;
  this note's count assumes 0 outside S. Even+strip gives 1959 but
  the stronger priced split is 1237. No comparative claim.
- d12,s11: original 5825 against priced split 4425, not a rank win.
  d12,s6 with row+Gamma works at 6588 (207,360,000 exact coefficients
  in direct verification).
- The split control `E35_triangle_star_split_control.py` minimizes
  over all recursive splits on four physical row classes and two
  classes on each other axis, using the existing broad and homogeneous
  rank tables for the complete matrix-multiplication leaves. This
  is not an unrestricted masked rank optimum and each listed inferred
  price is a constructive hierarchy price, not automatically a new
  physical archive.

Neither a rank improvement on a fixed decomposition nor a saving
over a weak same-mask construction is sufficient as a frontier
claim. The full unmasked Γ direction requires additional previously
missing pairs; a separate two-completion search tests this part.
