# A1534 | A linked rank-drop pencil and exact clean-polar obstructions

Read A1529 for the rank-14 completion U and w_h=a_h+δ_h s_h. Assume rank(U)≤14. The following is still a condition on only the unresolved physical 21-slot core, not a rank-152 global result.

## A full one-parameter family of rank drops

For any scalar λ, project the A exterior direction s_A to λ L_A instead of zero. The result is
`C + λ L_A s_B s_C + (a_A+λδ_A L_A) s_B L_C + L_A (a_B+δ_B s_B) s_C + λ L_A L_B (a_C+δ_C s_C)`.
Its s_C-dual slice is rank one, with factors L_A and `a_B + λδ_C L_B + (δ_B+λ)s_B`. If λ≠−δ_B, that second factor has a nonzero s_B component. Reserve one product with that pair, then quotient the B mode by the second factor and project away s_C. The correction is killed by the B quotient and the inner B space is identified bijectively with it. Consequently
`R( C + λ L_A L_B a_C − (a_A+λδ_A L_A)(a_B+λδ_C L_B)L_C/(δ_B+λ) ) ≤ 13`
for **every** λ≠−δ_B and all three cyclic rotations. This does not assume any δ is nonzero. It improves the previous single-shift constraint and retains the same physical a vectors throughout.

## Fixed-L shift obstruction at λ=0 when δ_B≠0

For each held axis h there is an exact reference matrix N with contraction killing L, a second contraction Y also killing L, and a contraction X taking value 1 on L. Normalize slices by right multiplying by N^{-1}. The unperturbed commutator D=[X,Y] has rank 7 on the 9×9 factors. The rank-one tensor perturbation in the rank drop changes D by a rank-2 operator with column span [a,Ya] and row span [b^T N^{-1}, b^T N^{-1}Y]. If both two-dimensional kernels/cokernels see full rank, the updated D is invertible: in bases splitting the 7-pivot block its determinant is the product of the pivot determinant and the two projected 2×2 determinants (times its nonzero scalar squared). Rank≤13 would have commutator rank≤8. Thus the product of the row and column quadratics must vanish.

Both quadratics factor over Q, into exactly the clean contractions for that factor axis:
- mode 0: (x2−x3)(x3+x5−x6+x7+x8)
- mode 1: (x3−x4)(x4−x5+x6−x7−x8)
- mode 2: (x0+x1)(x1+x5−x6−x7+x8)

A nonzero δ_h therefore forces at least one of the two adjacent a factors to vanish under one of its two clean contractions, not merely an unstructured rank-13 requirement. If all δ are nonzero, at most one axis can have both clean contractions nonzero. The exact geometric vectors, reference determinants and factorizations are in `FMM-A1534-fixed-L-separable-commutator-constraints-result.json`. The rank-seven and kernel assertions were recomputed over Q after modular prescreening; a sampled nonzero minor is a sufficient certificate, not an independence assumption.

Next use the continuum: choose X,Y,N on the held axis to annul a_C as well as respecting the L conditions, so the extra λ L_A L_B a_C term drops out of all three test slices. If such a rank-seven pencil exists, nonzero exterior parameters make the second factors vary with λ, forcing at least one of the *first* clean forms to vanish identically. Remaining exceptional a_C directions must be classified; no generic argument settles them.
