# The sharp slice-width boundary for ordinary tensor rank over finite fields of characteristic two, and uniform exact two-slice rank over every finite field

**Abstract.** For all explicitly represented finite fields, we give the exact ordinary rank of every rectangular two-slice tensor, with arbitrary regular and singular Kronecker blocks, and compute both its exact value and an optimal actual decomposition at matrix-multiplication arithmetic cost up to logarithmic factors. Over every fixed finite field of characteristic two, ordinary rank is NP-complete already for width three. This yields a sharp width-one/two/three tractability boundary throughout finite characteristic two. The proof of three-slice hardness is a literal ordinary base-field rank test, not a restricted direction palette or a completion problem. The extension to odd characteristic hardness at width three is not asserted.

## The common tractability theorem (every finite field)

For K=F_q, let P(s,t)=sA+tB be the pencil of a tensor in K²⊗K^m⊗K^n. Trim only zero-index unused row/column blocks, so m,n are the concise dimensions, and let r be the pencil's normal rank. Let e_i be all positive right and left minimal indices, and g the dimension of the regular part. At λ∈P¹(K) let d_λ be its geometric multiplicity in the regular part and j_λ the number of its regular chains of length at least two. For each irreducible homogeneous factor π of degree at least two, write h_π for its number of primary cyclic summands, with any positive exponent. Then set

    b = max({0} ∪ {j_λ} ∪ {h_π}),
    D = g − Σ_λ d_λ + Σ_i max(e_i−q,0).

The exact ordinary CP rank over the actual field K is

    R_K(P)= m+n−r + max(b, ceil(D/q)).

For maximum original dimensions N, the exact value is deterministic in soft O(N^a poly(log q)) field operations for every feasible square-MM exponent a>2. An actual optimal tape is Las Vegas at the same expected cost, uniformly in q for an explicit field; it is deterministic at that rate when q=O(N) or distinct base-field roots of regular invariant polynomials are supplied with certification. No deterministic arbitrary large-field factorization or unrepresented-field bit model is inferred.

[Original uniform theorem and complete proofs, including strict KCF and binary hardness](original-threshold/PAPER.md). This exact frozen source is retained unchanged, including the previously audited primary/project comparison: existing unit-slice and cyclic no-unit formulas, classical pencil rank, rank perturbation and matrix-polynomial realization, direct binary formula and strict KCF, and all exact replays. Its own Part II proves the binary case of the next theorem.

## The common hardness theorem (each fixed finite field of characteristic two)

For every fixed finite field K=F_q of characteristic two, decide whether the ordinary tensor rank of (I,B,C), literal K matrices of even square size L divisible by q, is at most (q+1)L/q. The problem is NP-complete already when C is a projection of half rank and all q² contractions B−λ I+tC are invertible for λ,t∈K. The threshold is the universal saturated-pair total rank bound for this promise. Both the lower and YES tape handle unrestricted first-leg K labels; no extension-linearity or chosen palette is imposed on solutions.

[Characteristic-two extension with full proof and exact replays](char2-extension/landmark-three-slice-allchar2/PAPER.md). The new argument groups all q+1 finite-projective directions, forces the infinity group's third coefficient zero through the additional rank sums, then lifts the original module-complement reduction by a companion of the scalar trace polynomial. Same-fiber Vandermonde differences and the exact inverse commutator force the candidate subspace into constants. Thus the entire hardness reduction works over the base field even when q>2. The original binary module-gadget proof needed in this part is retained verbatim with its original manifest in the extension subdirectory.

Width one is ordinary matrix rank; width two is exactly solvable at the rate above; every fixed width at least three is NP-complete over each fixed finite characteristic-two field, by literal zero-slice padding in the unrestricted format. All-fixed-field claims refer to the actual field in each problem, and do not assume hardness reductions between fields of different characteristic.

## Scope, primary comparison and exact source control

Håstad (J. Algorithms 1990) proves tensor-rank hardness with growing modes, Shitov (PJM 2025) already gives ordinary rank hardness with an invertible slice at growing width, and the cited recent scheme universality at three slices addresses geometric border-rank sections rather than individual ordinary rank. The novel combined threshold is uniform arbitrary individual pencils plus fixed-width-three ordinary hardness in characteristic two. Prior sources and project predecessor credits remain in both original proofs. No geometric border-rank, approximation, odd-characteristic width-three hardness, moving-q hardness bit-time, or new dense-MM exponent claim.

Both separately audited packages are included unchanged, recursively pinned by their original and this top-level manifests. The extension replays include actual K=F4,F8 YES/NO fixtures, 672 literal K-atoms and 552,960 verified ordered K coefficients. The prior binary and two-slice finite replays remain separate and unchanged. These finite checks support, but do not replace, the analytic proofs. Local successor pending root review, no release.
