# C4-free masks separate leading rank from the harmonic growth floor

Internal real/complex exact theorem. On any simple C4-free selected-output mask with E edges and width w≥2, consider an arbitrary ordered bilinear decomposition with R paired products and total physical entrywise coefficient growth S. Let `n=Ew`, `γ=SR/n²−1≥0`. Then

    [2n−R(w+1)]_+ ≤ 8 S sqrt(γ).                               (1)

In particular for fixed w≥2 and R/E→1, the ratio SR/(Ew)² is at least 1+c_w for some explicit positive c_w (scales at least a constant times 1/w²), independently of coefficient precision or dense output routing. The theorem quantifies a strict gap at approximate harmonic optimality; it is not an error lower for any particular rounding method and not an unrestricted rank bound. Without C4 exclusion the concentration step need not hold.

## Weighted edge density of one gate

For each nonzero gate g normalize its absolute input ℓ₁ masses across physical vertices to probability vectors x_g,y_g and let `P_g=Σ_{(i,j)∈E} x_{g,i} y_{g,j}`. Write λ_g=||a_g||₁||b_g||₁||c_g||₁, S=Σλ_g. In the proof of the harmonic growth theorem keep the mask in the second Cauchy step: within each edge Cauchy in lanes, then across edges,

    Σ_{e,l} sqrt(|a_{i,l} b_{j,l} c_e|) ≤ sqrt(λ_g P_g).

Summing required coefficients after square roots gives `n≤Σ_g sqrt(λ_g P_g)≤sqrt(S·Σ_g P_g)`. Thus `Σ_g (1−P_g) ≤ Rγ/(1+γ)`. We also need a weighted deficit because counting only the average density could hide a few huge coefficients. Put `u_g=sqrt(λ_g/S)` and `v_g=sqrt(P_g/Σ P_g)`, both unit vectors. Their inner product is at least `(1+γ)^(-1/2)` since `ΣP≤R`, hence `||u−v||²≤2(1−(1+γ)^(-1/2))≤γ`. With δ_g=1−P_g,

    Σ_g v_g² δ_g ≤ (Σ_g δ_g)/(Σ_g P_g) ≤ γ,
    Σ_g u_g² δ_g ≤ 2Σ_g v_g² δ_g +2||u−v||² ≤4γ.

No approximate rank decomposition or numerical stability theorem is assumed in this calculation.

## A nearly complete weighted rectangle is nearly a star

Take independent i,i' sampled from x_g and j,j' sampled from y_g. Probability all four pairs lie in E is at least `1−4δ_g` by union bound (no independence needed for those four events). If both i≠i' and j≠j', that event is prohibited by C4-freeness. Since the draws of the two sides are independent,

    (1−||x_g||²₂)(1−||y_g||²₂) ≤4δ_g.

Thus on at least one side `1−max x_g≤2 sqrt(δ_g)` or the corresponding inequality for y_g, as `||x||²₂≤max x`. Truncate g to its largest-mass physical vertex on this chosen side, keeping the other two full coefficient factors. The tensor ℓ₁-norm of the truncated-away residual is at most `2 λ_g sqrt(δ_g)`, so the sum of residual ℓ₁ masses is ≤`2 S sqrt(Σ u_g² δ_g)≤4S sqrt(γ)`.

In the two edge/lane reshapes, an atom localized on one physical vertex contributes rank at most 1 to one reshape and at most w to the other. The total ranks of the two truncated sum matrices therefore sum to at most R(w+1). Both exact target matrices are n×n identities. For either reshape, the nuclear distance from a rank-r matrix is at least n−r, and no greater than the residual coefficient ℓ₁ bound (each selected coefficient entry is a one-cell rank-one matrix; no duplications within a reshape). Adding both distances proves (1). For a quantitative corollary if `R/E≤1+1/(4(w+1))`, the numerator is at least `E(w−5/4)`, and unless γ>1 we have `S≤2Ew²`. This yields `γ≥(w−5/4)²/(256 w^4)`, at least Ω(1/w²) for w≥2. The argument also covers signed permutation lane twists because the two reshapes of their target are orthogonal block diagonals instead of identity.

Scope: this uses only ordinary edge-probability concentration and exact reshape ranks, not primary KST or spectral expander conditions stronger than C4-free. It is an additional strict constant gap at fixed width; the quantization and decoder rigidity theorems address different cost restrictions and can be much stronger asymptotically. No claim is made that the gap is sharp or that an S near this bound is attainable. All growth parameters are physical coefficient proxies as before.
