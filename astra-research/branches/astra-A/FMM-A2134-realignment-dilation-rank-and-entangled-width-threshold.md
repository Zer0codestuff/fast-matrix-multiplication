# A2134 — Exact column-width cost of any prescribed linear reparameterization of the untouched input

A structural enhancement and independent simplification of A2121.
The result works over every field, including F₂, and for all enlarged
widths, not just c<n. It does not imply a new 6³ product count.

## Exact equality

Let Φ:M_n(k)→M_n(k) be any invertible linear map. Let the source be
n×n by n×p, and the target ordinary n×n by n×w, with the first
factor of the restriction prescribed to be Φ. There exist linear maps
E:k^(n×w)→k^(n×p) and D:k^(n×p)→k^(n×w) satisfying

    D(Φ(A) E(B)) = A B    for all A,B

**if and only if**

    p ≥ w rank(C),   C_{(i,α),(j,β)} = (Φ⁻¹(E_ij))_{αβ}.

C is n²×n², and its rank is equivalently the minimum t for an
identity Φ⁻¹(A)=Σ_{ℓ=1}^t P_ℓ A Q_ℓ (arbitrary n×n factors P,Q).
Thus this is an equality, not just a slice-rank obstruction.

## Proof and parametrization

Write E_j for the projection of E(B) onto its j-th physical source
row: a p×nw matrix. Write D_i for the restriction of D to source row
space i: nw×p. Substituting the source input E_ij gives

    D_i E_j = Φ⁻¹(E_ij) ⊗ I_w.

Stack the D_i vertically and concatenate the E_j horizontally. The
block system becomes one factorization of an n²w×n²w matrix
C⊗I_w through dimension p, with only the stated index choices. Its
rank is w·rank(C). Conversely take any rank factorization through a
space of dimension p and read its factors as these row blocks; that
constructs E,D and the identity on all matrix units, hence by
linearity on any A.

A rank-one realignment matrix has entries p_(i,α) q_(j,β). Taking
P_(α,i)=p_(i,α), Q_(j,β)=q_(j,β), this is exactly A↦PAQ, and the
statement for any number of summands follows by decomposing C.
In the minimal-width case p=w·rank(C), all factor pairs arise from
any one full-rank factorization by a common GL_p change of basis.
For extra width, the rank factorization gives an exact matrix-only
parametrization, with no nonlinear equations on E or D left to check.

## Sharp scope for the main search

- If w≤p<2w, both input restrictions are necessarily ordinary
  left-right gauges in A: rank(C)=1 and invertibility of Φ forces
  P,Q invertible. This independently proves A2121 Step 1 and removes
  the need for the separate rank-preserver and commutator lemmas in
  this width regime. Its small-width nested-flag result for the other
  axes remains applicable.
- If Φ is transpose, C is a permutation matrix of rank n², hence
  minimal p=w n², much stronger than the commutator bound. No hidden
  transposed subalgebra occurs at widths 7 or 8.
- For n=w=6, the first genuinely two-sided reparameterization of the
  untouched input A is at **p=12**. Example: let P,Q be rank-one
  nilpotent matrix units E_{12}, E_{12}; the operator N(A)=PAQ is
  nonzero and N²=0. Then Φ⁻¹=I+N and Φ=I−N have two independent
  left/right factors each and give true realignment rank two over any
  field. At the threshold the explicit maps are
  `E(B)=[B,QB]`, `D([Y1,Y2])=Y1+P Y2`. They verify the product
  identically, including over unital noncommutative rings for these
  integral signs and matrix units.
- This identifies a new construction now worth testing on the
  [668/203 source for ordinary two-slack flags](https://fmm.univ-lille.fr/6x6x8.html)
  versus the [6612/280 source](https://fmm.univ-lille.fr/6x6x12.html)
  for genuine rank-two reparameterizations. Changing the enlarged
  column basis at minimal p is the remaining gauge and can be used
  to align coefficient zeros in both banks. A 6612 parent must lose
  at least 128 terms to reach 152, so use only a matched aligned cut
  with sufficient initial rank pressure; no blind large atlas scan.

The formula is elementary realignment (the same index regrouping as
an operator Schmidt rank); any novelty claim would be about its use to
classify these FMM retractions or about a new surviving physical tape,
not about the rank factorization itself.
