# A1529 — Exterior completion: scalar line closed, nonzero exterior coordinates force rank drops

Scope is A1463's necessary rank-14 completion U of the physical 21-slot core, not the full rank-152 problem. Write w_i = a_i + δ_i s_i with a_i inner.

**Rank-drop transfer.** If δ_B ≠ 0 and R(U) ≤ 14, project away s_A first. The resulting tensor is
`C + a_A s_B L_C + L_A(a_B+δ_B s_B)s_C`.
Contraction by the s_C dual is the nonzero rank-one slice `L_A⊗(a_B+δ_B s_B)`. Reserve one product by paired-dyad substitution. Quotient B by the second displayed factor. This both eliminates the reserved product and kills every free-leg substitution correction, and maps s_B to −a_B/δ_B while identifying the inner B space injectively with the quotient. Project away s_C (remaining inner factors survive). Thus
`R(C − (a_A⊗a_B⊗L_C)/δ_B) ≤ 13`.
Cyclic rotations give the other two rank-drop requirements, with the *same* a_A,a_B,a_C; no separate choice is permitted. In particular a nonzero δ_B requires both adjacent a_A and a_B nonzero. This also closes any configuration with a_i=0 and at least one of its two adjacent δ nonzero.

**Entire exterior-only chart.** It is already excluded by the rank-drop transfer: either some δ is nonzero and both relevant inner directions are zero, or all δ vanish and the missing-family lemma applies. As an independent exact matrix check, when all δ are nonzero use exterior scalings of product 1 to normalize (δ_A,δ_B,δ_C) to (1,1,p) with p=δ_Aδ_Bδ_C. A rational 10×10 reference slice has determinant −2 independent of p. One 9-minor of the adjugate commutation matrix is a nonzero rational constant times p, so rank at most 14 is impossible: relative defect four gives commutator rank at most eight. Exact reference vectors, row/column selections, and polynomial in `FMM-A1529-exterior-only-completion-exact-result.json`. The two ways of certifying the chart are independent.

A1528's first attempt to extract the abc coefficient with arbitrary external components is **abandoned**: the rank-two free contraction-axis perturbation survives a single column restriction; its extra neutral-weight monomials cannot be disregarded. Its failed assertion is not evidence that the full exterior chart is excluded.

Next: classify rank-reducing fixed-L dyads with shared a variables (rather than treating δ as nuisance in every commutator minor). Bring rank-13 witnesses of C/L and dual clean-pin restrictions into the same calculation.
