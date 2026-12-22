# A1556 | Adjacent shifted ratios: two clean polar branches, with the extra corner term retained

This completes the pending σ variation in A1555 without discarding the extra entry of the base corner column. Scope: the A1463 rank-14 completion U. In A mode assume a_A mod L_A lies outside the nine A1552 spaces **and** the additional 4-space of the four characters χ_i, χ_j, χ_r1, χ_r2 below. This is a genuine open restriction; the remaining exceptional branch is not excluded.

For every B term with exterior coordinate β≠0 let v=y/β. Then for at least one of the two clean polar forms r of B:
`r(v−δ_C L_B)=0,quad r(a_B−δ_Bδ_C L_B)=0.`
Consequently if a_B−δ_Bδ_C L_B has exactly one vanishing clean polar, every exterior-active B ratio uses that same affine hyperplane. This is valid for δ=0 as well. If the second polar (the one nonzero on L_B) is needed and the indicated other-mode polar of a_C is nonzero, an additional linear functional kills both v and a_B. Everything is cyclic.

## Exact σ polynomial

Use the projection and unchanged f,y,z slices of A1555, choose x(L_A)=1 and x(s_A)=σ, and put B-perturbation column `p(σ)=a_B−δ_B v+σ(δ_C L_B−v)`. Write i,j for the fixed nonzero corner row and column of A1552. Let r1,r2 be the remaining rows of that 3×3 corner, with `L_B[r1]=0`, `L_B[r2]≠0`; both are diagonal rows for every unchanged y-slice. The fixed corner column j of the commutator is exactly
`κ₀ e_i + σ κ₂ e_r2`,
where `κ₀=E'_{ij}(λ_j−λ_i)`, `κ₂=L_B[r2]·(normalized a_C)[j]·(λ_j−λ_r2)`. The perturbation containing L_C contributes zero to this column, and the original corner outside row i is zero. Here the λ are the y diagonal entries at reference f.

Take q supported on the other two corner columns s1,s2; the t⁶ coefficient of the full 9×9 determinant comes from the fixed supported six-minor and the 3×3 corner. In that corner the coefficient of q_s1 q_s2, up to nonzero sign, contains
`p_r1(σ) (λ_s1−λ_s2) [κ₀ (λ_r1−λ_r2) p_r2(σ) ± σ κ₂ (λ_i−λ_r1) p_i(σ)]`.
This identity follows by alternately expanding along column j: for a variable subblock on rows r,r' and columns s1,s2, the 2×2 determinant is p_r p_r' q_s1 q_s2 times the two diagonal differences. Rank≤13 forces the displayed polynomial to vanish identically in σ and y. The six edge determinants are nonzero on a common dense open because a_A avoids the A1552 arrangement. We may therefore use polynomial identities on the entire linear space of y annihilating L_A,s_A,a_A.

If p_r1 is identically zero the first branch follows. Otherwise the bracket vanishes identically; σ=0 yields p_r2(0)=0. Its coefficient of σ compares the two quadratic y-forms
`(λ_j−λ_i)(λ_r1−λ_r2)`, `(λ_j−λ_r2)(λ_i−λ_r1)`.
They are linearly independent: the four underlying character forms are independent after restriction (exact rank 4 prior to restriction, and a_A mod L outside their 4-space), and normalization scales them by nonzero scalars. The two products then have different irreducible linear factors. Thus p_r2'(σ)=0, giving the second branch. If the coefficient (normalized a_C)[j] is nonzero, the σ and σ² coefficients additionally force p_i(0)=p_i'(σ)=0. Since L_B[i]=0, these are exactly v[i]=a_B[i]=0 in the indicated basis. That other-mode polar is intrinsic to the fixed baseline coordinates up to scale under a change of reference, since column j is diagonal for any reference from the L-annihilator.

Exact companion `FMM-A1556-adjacent-clean-polar-variation-certificate.json` verifies the 4-spaces, the two zero/nonzero L_B coordinates, the zero L_C corner coordinate, and that both linear forms on the B ratios contract C to rank-one matrices. Next: combine the forced common hyperplanes with the unique circuit supports rather than extrapolating across the now explicit exceptional 4-space. No rank 152 found.
