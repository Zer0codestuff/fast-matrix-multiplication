# Extra rigidity of a width-three carrier at quadratic saturation

Use the notation of README. In characteristic two, write

    Φ: wedge² K^r → K^M,   e_a ∧ e_b ↦ (E^[2])ᵀ(h_a h_b).

Here an element of wedge² K^r is identified with the polar alternating form of a homogeneous quadratic in the r coefficient variables, modulo pure square monomials. If M=binom(r,2) and all widths are at least three, Φ must be an isomorphism by the main bound. For each h the alternating form Φ^-1(e_h) has rank at most 8: the coefficient of σ₂(B) in the proof is a pullback along a linear map from K^r to the 8-dimensional traceless 3×3 matrices. Pullback cannot increase polar rank. This is a fixed-carrier constraint, in contrast to only testing code dimension and minimum distance.

**Explicit counterexample.** Let r≥10 and use the width-three dictionary with all binom(r,2) target pairs. Over F₂ choose h_a to have 1 at its parity-bank slot and at pure slots of edges incident to a. Products h_a h_b have a single 1 at pure slot {a,b}; hence Φ is exactly the identity in this coordinate basis. Replace the first coordinates by an invertible linear change so that the new quotient map sends

    ω = e_1∧e_2 + e_3∧e_4 + e_5∧e_6 + e_7∧e_8 + e_9∧e_10

to e_1. This changes neither the image code nor its distance. But rank(ω)=10; the specified new carrier cannot separate exact width three. This example does not obstruct a different carrier for the same sectors.

There is another purely algebraic obstruction at quadratic saturation. In fact no 4-wide sector is possible if evaluation of homogeneous quadratics at the parity-check column vectors is injective. To see it, fix width 4; put B_i=T_i−d_i I with d_i the top-left entry of T_i, so every B-entry-vector is in H. Write B(x)=∑ x_a B_a, where at the H-column of slot i this is B_i. For any 2-plane U in the four-dimensional slot matrix space, B_i induces U→K^4/U of rank at most one. All its 2-minors are quadratics vanishing on the parity-check columns. Injectivity makes them vanish identically, even after extending scalars to the algebraic closure. Thus for every x and U, dim(U+B(x)U)≤3.

Any endomorphism D with this property is scalar plus rank at most one. If every line is invariant, D is scalar. Otherwise let S=span(u,Du) be a 2-plane. For any v outside S, the condition on span(u,v) implies Dv is proportional to v modulo S. For v∈S, comparing w and v+w for two linearly independent quotient lines shows Dv∈S. Thus the induced endomorphism on the quotient preserves every line and is scalar λ. The rank of D−λI is at most two with image in S; if it were two, some 2-plane U avoids S and has rank-two restriction. These are nonempty open conditions on the irreducible Grassmannian, a contradiction. This proves the claim. The scalar λ is unique; on a linear space of such endomorphisms it is linear because a nonzero scalar I cannot be the sum of three matrices of rank at most one. Apply this to B(x). At each slot the uniquely determined scalar part of B is −d_i. Therefore d is in H after extension, contradicting Eᵀd=e_h. At quadratic saturation Φ is iso, and pure square evaluations are independent, so evaluation of homogeneous quadratics is indeed injective. The uniform width-four count has a simpler proof by puncturing; this argument is independently useful for fixed carriers and uneven widths.
