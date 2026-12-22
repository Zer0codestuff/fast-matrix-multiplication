# Sparse expanded routing forces higher growth in any leading-one decomposition

Local exact theorem over real or complex data, unrestricted vertex mixing. Fix a simple selected-output mask with E edges and width w. Classify any gate used only by one output as private to that output (or choose some such gates private and call everything else shared). Let p_e be the private gate count, q_e=(w−p_e)_+, Q=Σ_e q_e. A shared gate g with nonzero absolute coefficient output support F_g is assigned σ_g, the operator norm of the physical bipartite adjacency matrix of that support. Drop output edges where either corresponding physical input arm is zero; those edges contribute no own diagonal coefficient from the gate. Define per-output ℓ₁ growth H_e from shared gates alone, and for p∈[1,2], `S_p^shared=Σ_g ||a_g||_p||b_g||_p||c_g||_p` over shared gates in physical entry coordinates. Then

    Σ_{e:q_e>0} q_e^(3/2)/sqrt(H_e) ≤ Σ_g σ_g,                   (1)
    S_p^shared ≥ Q^(3/p) / (Σ_g σ_g^(2/(3−p)))^((3−p)/p).       (2)

Q=0 is trivial (if Q>0 denominators positive by the exact diagonal identities). Let d be shared count and M be the number of nonzeros in the **expanded** shared output coefficient matrix. Since σ_g²≤|F_g|, (2) implies

    S_1^shared ≥ Q³/(d M),            S_2^shared ≥ Q^(3/2)/sqrt(M).  (3)

In particular at width w→∞, any exact near-output rank R=(1+o(1))E with expanded decoder nonzeros O(E) pays ℓ₁ growth Ω(Ew³) and Euclidean growth Ω(Ew^(3/2)), even with arbitrary global gate shapes (take all gates shared, or use `Q≥Ew−R`). This is stronger than the architecture-free harmonic Ω(Ew²) for ℓ₁ **under the expanded routing sparsity restriction**. A fast external linear **circuit** can represent a dense coefficient matrix, so O(E) operations in a linear decoder need not imply M=O(E); the theorem gives no contradiction to the exact thin-decoder circuits and no bound on actual numerical error. Conversely near-minimal coefficient growth and leading-one products force many expanded output entries, though the matrix may still be applied quickly by structured maps.

## Proof: local rank discount and physical output support

At each actual edge e=(i,j), take the w×w matrix of output e's coefficients on its own physical row i and column j. The target is I_w. Each of its p_e private gates contributes rank at most one. For shared g its atom has single singular value

    h_{eg}=|c_{eg}| ||a_{g,i}||₂ ||b_{g,j}||₂.

In particular any dropped edge (outside F_g) has h_eg=0. As in `MATCHING-TAPE-SHARED-GROWTH-CUBIC-BARRIER.md`, the subadditive truncated nuclear function `τ(M)=Σ min(σ_j(M),1)=inf_{M=X+Y}(rank X+||Y||_*)` costs w on I_w and ≤1 on each private term, so for any 0<p≤3 (thereafter choose p≤2 for the norms)

    q_e ≤ Σ_g min(1,h_eg) ≤ Σ_g h_eg^(p/3).

This does not assume the graph is a matching: the same physical input vertex can recur at many requested edges. Instead account for its reuse by σ_g. For fixed g let α_i=||a_{g,i}||₂^p, β_j=||b_{g,j}||₂^p, γ_e=|c_{eg}|^p, and λ_g=||a_g||_p||b_g||_p||c_g||_p. On the nonzero support F=F_g, Hölder gives

    Σ_e h_eg^(p/3) = Σ_{(i,j)∈F} (γ_{ij} α_i β_j)^(1/3)
                   ≤ (Σ_e γ_e)^(1/3) (Σ_{(i,j)∈F} sqrt(α_i β_j))^(2/3)
                   ≤ λ_g^(p/3) σ_g^(2/3).

The last bound is ordinary adjacency spectral norm applied to coordinatewise sqrt(α),sqrt(β), and `Σ_i ||a_{g,i}||₂^p≤||a_g||_p^p` because p≤2 and coefficient blocks on one input are disjoint by vertex (even though edges overlap). Sum the displayed inequality over g and apply Hölder with exponents 3/p and 3/(3−p) to deduce (2). For p=1 the final denominator is `(Σ σ_g)²`; for p=2 it is `sqrt(Σ σ_g²)`. For (3), sum σ²≤M and use Cauchy on (Σσ)^2≤d M.

For (1), at p=1 multiply the own-coefficient lower by z_e^(1/3) for arbitrary z_e≥0. In the Hölder proof replace γ_e by z_e |c_eg|. The support may only shrink, so use the same σ_g. The result is `Σ_e q_e z_e^(1/3)≤(Σ z_e H_e)^(1/3)(Σ σ_g)^(2/3)`. Optimize over z exactly as in the matching case, namely `z_e=(q_e/H_e)^(3/2)` on q_e>0, with active H_e>0. This proves (1).

## Consequences, comparisons and no hidden runtime premise

- If every helper's output support is a matching, σ≤1, and the previous cubic matching debit is recovered even when the different gates use **different** matchings. A star on b edges alone has σ=√b, rather than a full b multiplier. Arbitrary dense rectangles give larger σ and can pay for shared reuse; the law quantifies this rather than declaring all helpers local.
- If R≤C E and one wants `S_1=O(E w²)` (the intrinsic harmonic order when R≈E), (3) forces M=Ω(E w) once w grows; the same conclusion under Euclidean `S_2=O(Ew)` follows from the second inequality. Thus the tradeoff also gives a minimum expanded decoder density independent of the chosen mask. This is not a wire-count lower for a circuit computing the decoder.
- With d private-vs-shared accounting the inequalities can be stronger. For one private per request and total shared coefficient growth O(E w²), helpers must have `Σ_g σ_g=Ω(E sqrt(w))`. If d=o(E), their average spectral support size must diverge even beyond that normalized √w factor. Many or a few broad factors can meet this, so it is not an assertion that every gate has large support.
- Background numerical meaning uses the same fixed entrywise/Frobenius coefficient growth conventions as [Ballard et al.](https://doi.org/10.1137/15M1032168) and [Dai–Lim](https://arxiv.org/abs/2207.08769); the new statement relates those proxies to the spectral footprints of the individual physical decoder columns, not a numerically unstable rank theorem in Miller's sense. The exact all-ring outputs from wide gauged masks remain valid under their specified arithmetic models. No absolute novelty for the subadditive truncated singular-value identity or elementary matrix Hölder/adjacency inequality is implied.
