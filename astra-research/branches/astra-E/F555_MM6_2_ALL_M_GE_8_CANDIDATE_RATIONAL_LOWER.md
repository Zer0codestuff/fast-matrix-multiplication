# Uniform candidate rational lower R⟨6,2,m⟩≥8m+5 for every m≥8

Private consolidated proof; independent delta audits indexed at the end. This is **exact tensor rank over Q**, not border rank or rank upper. It uses the detailed F502 local chain and the parameter transport F541–F542, but eliminates the apparent need for a different flat/quadratic calculation at every size. The original 69 and audited finite family are not being presented as new again. The new input is the one-line quantitative strengthening of F500 below, and the invariant threshold it supplies in every physical Cartan/ending chart. No publication or priority statement.

## 1. Quantitative derivative lemma: p≥21+dim N−1

Use the notation of F500 in characteristic zero over k(a₀)(t) with generic pivot coordinates a₀ fixed by d/dt (or fix a sufficiently generic constant pivot first). The field k(a₀) is the field of constants of the displayed derivative. Work in original, unnormalized product coordinates; P=span of λ(x)β(y) and p=dim P. Let N be the full common kernel of the normalized physical quotient maps F_d. Every n∈N gives the linear injection ν_n:D→U of F500 if n≠0, with β_i(ν_n(d))=κ_i λ_i(d) for a weight vector κ depending linearly and injectively on n. Let C be the space of these weights, dimension c=dim N. If c=0 there is nothing to prove.

Choose c−1 distinct slots I on which the coordinate functionals on C are linearly independent; they exist because all coordinates together separate C. Their restrictions on P are linearly independent too: κ↦κ·λ(a₀)² is an invertible diagonal map from C onto N, which is already in J⊂P. No second choice of pivot or full support of any chosen κ is needed. Choose a nonzero κ∈C vanishing identically on I, solving the selected linear equations over the same function field. Then the 21-dimensional weighted quadratic code from F500 for this particular κ is contained in P ∩ ⋂_{i∈I}{v_i=0}. The F500 derivative works for this κ: its new coefficients are rational functions, but the identities are differentiated after writing the exact weighted product; a weight vanishing identically has zero derivative, and the same output identity gives rank21. Therefore

    p ≥ 21 + c−1, or c≤p−20 whenever c>0.

Uniform consequences: when p=m+l and l≤13, c≤m−7 (or zero). At l=6, c≤max(0,m−14). This is over characteristic zero and independent of Gale; rational scope of the final result comes later.

## 2. Baseline and physical Cartan without an absence-of-common-kernel prerequisite

Yang v3 (https://arxiv.org/html/2609.14393v3) gives 8m+3. If R equals this, H≤l+15 and 5ρ+l≤30 force l=ρ=5. The general F421/F424 minimal product exclusion R≥12m−6 contradicts this for all m≥8. Thus assume R=8m+4. The physical budgets are still H≤l+20 and 5ρ+l≤40. At m≥9, weak minimal physical spaces of dimension≥m−4 pairwise intersect, so their unique maximal minimal sum gives the F541–F542 image growth dim≥dim(V)−(m−6) at generic pivot, uniformly. The original m8 baseline/4-space treatment is F502/F432; this note need not replace that separate corner. All growth restrictions start at that dimension and use only these inequalities.

The numeric Cartan increments of F340/F503 allow ρ6 with l=6,7,10 and ρ5 with 5≤l≤13. F421 excludes l5, F427/F503 exclude l11–13 by quotient ranks 32/34/35 above 31/32/33, with no kernel premise. For the other cases, the original uses of F339 only require exclusion of a **large** common kernel:

| Chart | Where kernel assumption enters | Forced dimension when the forbidden step happens |
|---|---|---:|
| F340, ρ6 l7 and l10 | Surjective first-component skew dual kills the rank-six first kernel | m−6 |
| F425, ρ5 e₂1 l8/9 | Surjective first-component after common-input restriction kills the rank-five first kernel | m−5 |
| F428 rank descent, l10; corresponding F429 compression subcases | The restricted space always contains the same physical K of dimension m−5. Its zero row family, or onto first projection, kills K | m−5 |
| F429 +1 descent | The onto case kills K; when mapping K to one line, span of scalar rows ≤1 would leave a common subspace of K of codimension ≤1. Otherwise two independent rows force all dual components to kill the output line, and growth excludes the enlarged preimage | ≥m−6 |
| F430 l7 e₂2 | I=0 kills K. If restrictions on K into I lie in one scalar row, they have the displayed large kernel; otherwise the I⁵ subtraction and growth prove the contradiction | ≥m−6 |

Every threshold m−6 or m−5 is strictly above max(0,m+l−20) for m≥8,l≤13; in particular this is true before assuming absence of a common kernel. All other steps in these lemmas are the unchanged quotient skew/primitive alternating computations. The set of restricted input domains in the rank-r descents is dimension m−5+r, still meeting m−4 whenever r≥1; the projected preimage is m−4, still requiring image dimension≥2. Thus l=6. F432's +1 descent for ρ5,H≤25 again only invokes a forbidden N of dim≥m−6. For ρ6,H≤24 the rank-six first kernel is killed, dimension m−6, also forbidden. Exactly as before, ρ5 implies H26, and ρ6 gives H25 or26.

## 3. Scalar rank five and full crossed width uniformly

The scalar rank-five prerequisite from F402/F416 is also uniform. If generic active span s≤4, the active/restoration bound is ≥9m. If s=5 it is ≥2m+(7m+2)=9m+2 (Yang). For maximal-defect three balanced planes or four two-plane blocks, F393 gives ≥9m. For F416's (2,4), (3,3) partitions the lower is respectively 3m+(6m+1)=9m+1 and 2⌈(24m+2)/5⌉. For (2,2,3) put L3=⌈(24m+2)/5⌉; if e is the inactive output rank and s_3 the rank of the three-row output block, e≥max(0,2m−s_3). Then

    R≥9m+e/2+max(−s_3/2,s_3/2+L3−6m) ≥4m+L3.

For the last inequality split at s_3=6m−L3 (which is ≤2m) and at 2m. All these are >8m+4 for m≥8. Keep the rational generic Gale-root assumptions of F378/F416; the subsequent geometric coefficients can be in algebraic closures. No new rationality extension is used.

F444 crossed budgets H_Z≤l_Z+20−4q, 5ρ_Z+l_Z≤40−8q, ρ_Z≥ρ−q, l_Z≥6−q (q=h−m) are exact. F445/F459 exclude q≥2 without any physical common-kernel premise once H,ρ,l and scalar rank are known. In q2, the onto comparison remains 5m+14 on both sides, E stays dimension2, and the corrected faithful cyclic algebra yields the contradiction 9m>8m+4. F459's physical intersections at q≥2 use only the generic-pivot growth just stated or the scalar rank-five argument after ten-row rank loss.

In q1, F483/F503 yield p_Z=P=m+6 and l_Z=5. F485 projected descent and subsequent minimal-product alternatives F486/F487/F490/F491/F492 use physical growth/normalization and the same four-dimensional symmetric commutant. They do not presume N=0: F486's *extended* zero-image case is explicitly the F485 convolution and virtual-node argument. The relevant shifted lower/upper Diophantine checks from F542 are:

| Chart | lower on shift discrepancies | upper |
|---|---:|---:|
| F438 partial minimal | 4m−21 | m+2 |
| F449 nonzero-divisor extended | 5(m−2) | m−1 |
| F449 outside zero-divisor group | 5(m−1)−4 | m+1 |
| F490 4D square block | 3(m−2) | m+1 |
| F491 3D common eigenspace | 2(m−2) | m+2 |
| full group code | m−1 | m−2 |
| F492 virtual node | 2(m−2) | m+1 |

The bounds are all strict for every integer m≥8; the parity-group case still needs deviation sum≥m+2 while ≤7. Group counts used for F449/F497 are ≤4 from the fixed-ray minimal 5-row restriction R≥10m−6>8m+4 and the moving proportional rank-two two-evaluation bound. No h0 determinant lemma is used before this h1 classification. Thus h=m.

## 4. Finish h=m without N=0 even when m is arbitrarily large

If H25, ρ6, let K_1 be the physical first kernel of dimension m−6. The first coordinate projection on the skew annihilator is injective with dimension5, so the aggregate image of all F_i(K_1) has dimension≤1. If zero, dim N≥m−6. If it is a line but the scalar rows span≤1, dim N≥m−7. Both exceed max(0,m−14) for every m≥8. If at least two scalar rows are independent, their skew on K_1 gives all five copies of the output line, so every annihilator component vanishes on that line. Actual moments jointly separate the quotient when h=m (F493), contradiction. This is the only h0 endpoint previously invoking complete absence of a physical common kernel, and the sharp threshold is m−7, not one.

If H26, fix generic inner contraction and use F497 over a generic pivot line in P⁵. The F464 prolongation has constant ambient dimension (m+6)+5·6−26=m+10, and evaluation onto the rank-(m+6) cross rowspace tensored by ℓ* stays onto even at each individual pole: within any such group the W columns are independent by h=m, hence a W-dual covector selecting any removed column expresses its pure row in the span of outside rows. A generic line avoids simultaneous poles and the codimension≥2 exceptional projections. The skew cokernel degree is m+6 and its image degree 4m. The square Yang source has degree −4m, target 3m−2, and determinant degree 7m−2. With |G|≤4, projection modulo a⊗U cannot lose a residue on a generic point of a pole hyperplane: otherwise five independent left directions there give five independent output vectors in W_G. Local Smith exponents are only 0 or 1 since the inverse has at most simple poles; its residue image is W_G∩W_out (constant-ratio moving proportional pencils, regular fixed-ray ratio), so the sum of orders is Σ(|G|−c_G). Subtracting from R gives m+6 independent exclusive covectors, reducing rank-two-left output span to ≤5m−6. Equality would make the physical cross rowspace constant, but F441 yields 5m−6>32 distinct conic intersections in the generic P⁵ kernel. Arrondo parameters (s,n,t)=(6,m−1,m+6) give bound two. The equality alternatives are excluded: t−n−s=1 puts us outside the curve case of dimension one; t≥14 excludes Veronese t=6; and in the scroll equality t>n+s forces fibre factor r=1, whence s=2 or n=1, neither true. This repeats the same geometric classification at each m, not a reconstruction from finite data. Thus span≥5m−5. This excludes the last chart and the hypothetical R.

Conclusion R_Q⟨6,2,m⟩≥8m+5 for all m≥8. No assumption of ultimate rank saturating this lower, no implication for border rank. F544–F553 remain independent finite-size geometry explorations but do not enter this proof. Sizes m=6,7 are excluded from the statement.

## Independent audit coverage (delta only)

- `../astra-C/C-AUDIT-F555-uniform-derivative-kernel-thresholds.md`: positive on simultaneous weights with fixed pivot, all original Cartan kernel thresholds, and H25 at h=m.
- `../astra-A/FMM-A1200-independent-F555-uniform-crossed-and-polar-delta-audit.md`: positive on h≥m+2, h=m+1 (including virtual-node conditions and not using a ≤4 bound for the D′ virtual group), all seven numerical shifts, determinant degrees/residue orders, and the Arrondo equality alternatives for all m≥8.
- Underlying proofs and earlier audits remain the F502/F504 and F541/F542/F546 chain; the two new reports are not independent re-proofs of all antecedent classifications. F557 is the reader-facing dependency map. No material has been published.
