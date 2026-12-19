# New conditional obstruction in the rank-31 equality case for M(2,4,5)

This does **not** solve the rank-31 versus rank-32 problem. We work over an algebraic closure, which is valid for ruling out a rational decomposition. Use Yang v3, [§§3–4.2.1](https://arxiv.org/html/2609.14393v3), notation U (dimension 5), f_0,…,f_3, J=f_0(U), F_i=f_i mod J, L=Σ_i im F_i, and ρ=max rank F_γ, F_γ=Σ_i γ_i F_i on i=1,2,3. Write N=⋂_i ker F_i. The diagonal operators P_i with f_i=P_i f_0 commute, and strong normalization means every nontrivial linear combination of f_0,…,f_3 is pointwise injective.

Yang's inequalities in a hypothetical 31-product decomposition imply ρ∈{3,4}; for ρ=4, necessarily dim L=6 and rank H=9. Here we prove:

**Proposition. If ρ=3 and dim N=2, then dim L≤4. If in addition dim L=4, the projected lift pencil defined below contains an invertible member.**

## Lift pencil and symmetry

For x∈N, define σ_i(x)=f_0^{-1}(f_i(x))∈U. Let V=U/N (dimension 3), C be the three-dimensional coefficient space of γ, and X_x:C→V be γ↦Σγ_i σ_i(x) mod N. Linearity in x is important. For all nonzero x∈N, the four vectors x,σ_1(x),σ_2(x),σ_3(x) are independent by strong normalization, so rank X_x≥2. Diagonal commutativity gives f_i(σ_j(x))=f_j(σ_i(x)), hence
F_γ(X_x δ)=F_δ(X_x γ).
The maps F_i are well defined on V and some F_γ:V→L is injective, by ρ=3. No F_γ for γ≠0 can be zero: that would preserve J under the corresponding diagonal operator and give an eigenline, contradicting strong normalization (Yang Lemma 9 with the linear combination).

## If some projected lift is invertible

Use this X_x to identify V with C and define a symmetric surjection S:Sym² C→L, S(γ⊙δ)=F_γ(X_x δ). For y∈N independent of x, Y=X_x^{-1}X_y satisfies
S(γ⊙Yδ−δ⊙Yγ)=0
for all γ,δ. If Y is not scalar, there is some a with a,Ya independent. Modulo a⊙C, the map b↦a⊙Yb−b⊙Ya becomes −b̄⊙Yā on Sym²(C/⟨a⟩); multiplying by the fixed nonzero Yā is injective on the two-dimensional quotient. Thus the image of δ_Y has dimension at least 2. If dim L≥5, ker S has dimension ≤1, forcing Y=cI. But then X_{y−cx}=0 for a nonzero vector, a contradiction.

## If all nonzero projected lifts have rank 2

The line ker X_x varies nontrivially with [x]∈P(N). Otherwise a fixed nonzero γ would satisfy σ_γ(N)⊂N, making f_0(N) a nonzero invariant subspace of its diagonal operator, which is forbidden as above. Its image closure is an irreducible projective curve in P(C). For γ∈ker X_x, symmetry shows F_γ kills im X_x, so F_γ has rank 1 (not zero), and im X_x=ker F_γ.

This curve is a line Γ. Indeed every cubic 3×3 minor g of the linear matrix F_γ and all of its first derivatives vanish on the rank-one curve. If an irreducible plane equation f cuts out the curve, f divides g and every partial derivative; in characteristic zero and with f irreducible, f² divides every g. At least one cubic is nonzero by ρ=3, so deg f≤1.

The rank-one matrices of a projective line share either an image line or a common kernel plane (else the sum of two independent rank-one matrices would have rank two). In the common-kernel case, P=im X_x is the fixed kernel plane. For δ with F_δ injective and every γ∈Γ, symmetry now makes F_δ X_x γ=F_γ X_x δ=0; ker X_x would contain a two-dimensional Γ although rank X_x=2. In the common-image case, the Γ-matrices have image in a fixed line ℓ. For injective F_δ with δ∉Γ, L=im F_δ+ℓ, so dim L≤4; if it is 4, those subspaces are disjoint, and F_δ X_x γ∈ℓ again forces X_xγ=0 on the whole two-dimensional Γ. Hence in the all-rank-two case dim L≤3. Combining cases proves the proposition.

## Remaining cases

No rank lower bound 32 is claimed. In the ρ=3, dim N=2 branch, the small equality-compatible cases dim L=3 (the polynomial-multiplication model is a warning example) and dim L=4 with an invertible projected lift still remain. The branches dim N=0,1 and ρ=4 are also open. A qualitative strengthening of Yang Lemma 15 is not sufficient by itself; the e_(i,1) and B-top-row maps may be needed to distinguish the full input tensor from the compatible Schur-product code model.
