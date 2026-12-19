# Simultaneous rank-k transfer between fixed first-factor groups

Let the high band tensor be `Σ_g a_g ⊗ M_g` over a field. In a group p factor `M_p=L R` with L full-column rank q and R full-row rank q. Suppose `a_p=Σ_g λ_g a_g`, with receivers g≠p. For each receiver choose which support is to be preserved: its column span or its row span. Let

`X = {x : Lx belongs to every chosen receiving column span}`,
`Y = {y : yᵀR belongs to every chosen receiving row span}`.

For any integer k≥1, there exist X₀,Y₀ with k columns in X,Y respectively and `Y₀ᵀ X₀=I_k` if and only if `rank(Yᵀ X)≥k`, interpreted on any spanning matrices of the two spaces. Select an invertible k-minor of the pairing and normalize it. Define `S=L X₀ Y₀ᵀ R`. Replacing `M_p` by `M_p−S` and receivers by `M_g+λ_g S` preserves the tensor. The pivot local rank becomes exactly q−k since `I−X₀Y₀ᵀ` is a projector of that rank. A receiver on the column list retains the old column space as an ambient containing the new one; analogously on the row list. Thus no receiver rank increases. This encompasses the F40 signed rank-one moves but gives a finite exact Grassmannian feasibility test without sampling directions for this specific support model. Subspaces preserving the physical a/b crop can be intersected beforehand in X and Y; otherwise use the necessarily larger exact local shape for pricing.

This statement does not assert that every possible rank-k transfer factors through one single support side per receiver, nor optimality of the resulting rank. An arbitrary underlying tensor chart may not admit an A direction relation of the desired price profile. For a fixed finite set of groups the relation support and all side assignments can be enumerated exactly; the pairing matrix test runs after that combinatorial choice. Success on a slice certifies a new exact sliced decomposition, not automatically a reduction of the unrestricted parent tensor.
