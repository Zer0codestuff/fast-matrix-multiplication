# Broad output columns cannot be replaced by a tiny common broadcast space

Internal exact structural theorem over R. Consider a bilinear decomposition on a simple mask with E width-w output dots, R paired products, and total entrywise coefficient growth `S=Σ_e G_e` as in the harmonic theorem. Suppose each expanded output coefficient column has the form

    c_g = t_g e_{f(g)} + v_g,       v_g ∈ L,

where `L⊆R^E` is a common h-dimensional subspace, and the coordinate, scalar and broadcast vector may be different for every gate (pure broadcast is allowed at t_g=0). This is a common **one-anchor plus low-rank broadcast** decoder model; no sparsity in the vectors spanning L is needed. There are absolute constants C,C' such that

    S ≥ [w(E−C h)−R]_+² / [(C' h+R−E)(1+C √h)]               (1)

when the numerator is positive and h≥1. For h=0, straight coordinatewise decompositions already need ≥Ew products. With R=(1+o(1))E and coefficient growth S=O(E w²), the law forces `(h+R−E)(1+sqrt(h))=Ω(E)` unless h itself is already Ω(E). In particular R−E=O(E^{2/3}) forces h=Ω(E^{2/3}), ruling out h=O(√E) in that regime. The theorem concerns expanded decoder **broadcast dimension**, not the rank of the full output map or a lower on arbitrary decoder linear circuits. It does not imply growth lower for unrestricted algorithms at a fixed R beyond the earlier harmonic law.

## 1. Weighted elimination of L with small growth loss

Let a matrix W∈R^{E×h} with full column rank have column space L. Write `a_i=W[i,:]/G_i` for each output i; G_i>0 since its own target is nonzero. We seek a set J of O(h) coordinate tests of L and row reconstruction weights `a_i=Σ_{j∈J} b_ij a_j` with `Σ_j |b_ij|≤C√h`. This is just a weighted frame sparsification statement, not an already-solved numerical rotation of the actual decoder.

Choose weights μ_i≥0, Σ μ_i=1, maximizing det of `M=Σ_i μ_i a_i a_i^T` on the simplex. Some mixture is full rank. The derivative of log det toward the i-th simplex vertex is `a_i^T M^-1 a_i−h`, so all `a_i^T M^-1 a_i≤h` at the maximizer. In particular use the maximizer's leverage bound also on coordinates not in its support. Apply the vector outer-product theorem of [Batson–Spielman–Srivastava, Twice-Ramanujan Sparsifiers](https://arxiv.org/abs/0808.0163) to the weighted augmented rows `sqrt(μ_i)(a_i,1)` (column convention). Restrict first to their span if the sum has a kernel, then include back into R^{h+1}. At fixed approximation tolerance the theorem gives nonnegative weights ν_j on only O(h+1) rows such that the augmented Gram is between constant multiples of its original. In particular `M'=Σ_{j∈J}ν_j a_j a_j^T ≽ M/2` and `Σ_j ν_j≤2` using its last diagonal entry (e.g. choose tolerance so the two constants are 1/2 and 2). The projection test does not require the ν_j to be a true probability law.

Take `b_ij=ν_j a_i^T (M')^-1 a_j`. Direct multiplication gives the row reproduction; weighted Cauchy gives

    Σ_j |b_ij| ≤ sqrt[(Σ ν_j)(a_i^T (M')^-1 a_i)] ≤ 2√h.

Converting back to unnormalized W, define `β_ij=(G_i/G_j)b_ij`. Then `W[i,:]=Σ_{j∈J} β_ij W[j,:]` and `Σ_j |β_ij|G_j≤2√h G_i`. The rectangular output transform, only for i∉J, is `P y_i = y_i−Σ_{j∈J} β_ij y_j`. It kills L, and the transformed algorithm's coefficient growth per retained output is at most `(1+2√h)G_i`, by triangle inequality in that row. Thus its total growth is ≤(1+2√h)S, with no assumption that the original per-output values are uniform.

Elementary fallback without any sparsification theorem: choose h scaled rows a_j of maximum absolute volume. Cramer's rule gives |b_ij|≤1 for representation in that basis. This produces |J|=h and loss (1+h) rather than (1+2√h). This already gives the same kind of obstruction but with roughly square-root dimensional threshold instead of exponent 2/3.

## 2. Rank discount survives the output transform

Each transformed output i∉J has lost or mixed other original outputs only at indices J. Because the physical mask is simple, the w×w matrix of coefficients in the **own** physical edge i is still exactly I_w: every target slice from J has zero coefficients on the i edge's two literal endpoints. Other blocks may no longer correspond to a selected-entry problem; the rank-discount proof uses only those own blocks. No new edge is introduced into the neighborhood sets in the coefficient-growth lemma.

Let A be the set of actual anchor coordinates f(g) among gates with t_g≠0. Original output flattening has rank E, so `|A|+h≥E`. After P, an anchored gate with f(g)∉J becomes private to that single output, anchored ones with f(g)∈J become helpers, and pure broadcast terms vanish. The number of helpers is at most

    # {g:t_g≠0, f(g)∈J} ≤ |J| + R−|A| ≤ |J|+h+R−E.

This charges possible repeated anchors and does not assume each output has exactly one. Across the E−|J| surviving outputs the number of private gates is at most R, so their total own-block rank deficit is at least `Q=[w(E−|J|)−R]_+`. Apply `MASKED-BILINEAR-OUTPUT-FOOTPRINT-NEAR-MINIMAL-GROWTH.md`'s selected diagonal proof to these own blocks: with d actual helpers, their squared-rank-deficit budget gives `Q²≤d Σ H_i'`. Its argument applies because it never requires the off-target coefficients of the output transform to be zero. Bound `Σ H_i'≤(1+2√h)S`, insert the helper count and |J|≤C h for h≥1, and conclude (1). When h=0 no helper is needed in this transform, which directly forces classical count. For w≥2 and R≈E when h is o(E), Q=Ω(Ew); if that scale fails due to h comparable to E the broad-dimension conclusion is already true.

This supplements rather than repeats the spectral/absolute harmonic laws: a column can contain many nonzeros via a cheap shared broadcast vector, so a lower on expanded nnz alone could not give (1). The distance to the one-anchored structured family is the new restriction. Other decoder architectures, nonlinear or high-dimensional transforms, complex sparsification not treated here, and actual numerical errors/runtime are outside the claim. Prior primary tools are ordinary BSS frame sparsification and the Ballard–Benson absolute coefficient growth proxy; the application and own-edge rank discount proof are explicit above. No claim of global unrestricted numerical complexity or novelty priority.
