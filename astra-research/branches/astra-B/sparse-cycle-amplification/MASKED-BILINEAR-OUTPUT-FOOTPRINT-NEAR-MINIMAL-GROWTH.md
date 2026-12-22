# Stable near-output rank requires many broad decoder columns

Internal exact theorem over real/complex coefficient arrays. Let E requested edges of width w have an exact ordered bilinear decomposition with R nonzero paired products. Fix **any** partition of the gates into a set U to be discounted and a counted helper set V, size d. Unlike the matching terminology, discounted gates may be used in several outputs. For each edge e let p_e count discounted gates whose coefficient on that output is nonzero and whose two local input arms at edge e are nonzero. Put q_e=(w−p_e)_+ and Q=Σ q_e. Let H_e be the absolute coefficient growth from V alone, sum `|c_ge|·||a_g||₁·||b_g||₁` over those counted gates. Then

    Σ_{e:q_e>0} q_e²/H_e ≤ d,          Σ_e H_e ≥ Q²/d.          (1)

Q=0 is trivial; if Q>0 the relevant H_e are positive and d≥1. No sparsity, matching support, spectral envelope, or topology assumption. The result is a separate lower from the support spectral law: when helpers have dense or unrestricted support, the denominator in (1) still depends **only on their count**, not their degrees. Take the stronger of the two lower bounds for a specific algorithm.

## Proof

For each selected e=(i,j), the output e's own physical w×w coefficient matrix is identity. A discounted gate's atom in that block has rank at most one. For counted g its block's singular value is `h_eg=|c_ge|·||a_{g,i}||₂·||b_{g,j}||₂`. The subadditive truncated nuclear function `τ(M)=Σ min(1,σ(M))=inf_{M=X+Y}(rank X+||Y||_*)` satisfies τ(I_w)=w and `τ(g's atom)≤min(1,h_eg)≤sqrt(h_eg)`. Hence q_e≤Σ_{g∈V}sqrt(h_eg).

For any output weights z_e≥0 and fixed counted gate g, Cauchy and positivity give

    Σ_e sqrt(z_e h_eg)
      ≤ sqrt[(Σ_e z_e |c_ge|)(Σ_{(i,j)∈E} ||a_{g,i}||₂ ||b_{g,j}||₂)]
      ≤ sqrt[(Σ_e z_e |c_ge|) ||a_g||₁ ||b_g||₁],

because the mask is a simple subset of all physical pairs and disjoint input blocks give the ℓ₁ sums. Sum over g and apply Cauchy again: `Σ_e sqrt(z_e) q_e ≤ sqrt(d Σ_e z_e H_e)`. Choosing z_e=(q_e/H_e)² on q_e>0 gives the first (1), and z_e=1 gives the second. Complex bilinear products have the same one singular value h_eg; no data assumptions beyond exact coefficient identity.

The unweighted aggregate counterpart for p∈[1,2], with `S_p^V=Σ_{g∈V} ||c_g||_p||a_g||_p||b_g||_p`, is

    S_p^V ≥ Q^(2/p) d^(1−2/p).

Use `min(1,h_eg)≤h_eg^(p/2)` and Cauchy on the p-th powers, plus `Σ_i||a_{g,i}||₂^p≤||a_g||_p^p` for p≤2; sum powers over d by concavity. At p=2 the dependence on d disappears; the cubic spectral law or the matching theorem retains it under stronger structural conditions. These are growth proxies, not actual attained floating-point errors.

## Whole-decoder consequences

Let f_g be the number of outputs genuinely touched by g (nonzero c and nonzero corresponding local arms), at most the ordinary expanded nonzero count. For any threshold t, discount every gate with f_g≤t. Then `Σ p_e≤tR`, hence for d_t=# {g:f_g>t}, if Ew>tR,

    d_t · S_1 ≥ (Ew−tR)²,                                      (2)

where S₁ is the **whole** entrywise growth. Stronger still, replace tR by the exact incidence sum of the discounted columns, and the budget S₁ by the helper share only. In particular with R=(1+o(1))E and S₁≤C E w² (within constant factor of the global harmonic floor), any fixed 0<c<1 yields at least `((1−c)^2/C−o(1))E` different gates touching more than c w outputs. That is a positive fraction, not just a large aggregate expanded decoder size paid by a few huge gates. With growth within (1+o(1)) of the harmonic floor, almost all gates must exceed any threshold t=o(w). This remains true if the algorithm's output coefficient matrix is applied by a very short nontrivial circuit; the statement is about **expanded support**, not number of written wires in such a circuit.

In particular if almost every output has one distinguished private product, and altogether only o(E) counted helpers, then as soon as w≥2 fixed or growing, Q=(1−o(1))E(w−1) and the helpers require entrywise growth `ω(Ew²)`, even if each helper contributes to globally many physical outputs and uses completely arbitrary signed/non-PSD factors. This rules out the private-plus-negligible-helper template as a near-minimal-growth design *without* the disjoint-position assumption in the cubic tape proof. It does not rule out a leading-one algorithm distributing most products broadly across several output coordinates, or choosing a larger total paired count.

## Input-output transposed footprints

An analogous law holds if a footprint counts physical **left input vertices** instead of outputs. For a fixed left i, restrict tensor coefficients of its lane block against right neighbor entries (j,r) and **stack** the output-fiber index e incident to i together with the left lane l. This is a square `w deg(i)` identity (columns by (j,r), rows by (e,l)). A gate contributes a rank-one matrix with the one block on vector `a_{g,i}⊗c_{g,E(i)}` and the other on `b_{g,N(i)}`, so discount one rank each time the gate is active at such i. The same proof applies with q_i=(w deg(i)−p_i)_+ and H_i defined as the ℓ₁ contributions to this block coordinate test, at most `Σ_g ||a_{g,i}||₁ ||b_g||₁ ||c_g||₁`. Indeed in the Cauchy step `Σ_i ||c_{g,E(i)}||₁ ||b_{g,N(i)}||₁ ≤ ||c_g||₁ ||b_g||₁` since edge output neighborhoods partition the e coordinates by i on the left. The right transpose is identical. In particular (2) also holds discounting gates with physical input support ≤t on either named side; in each case summing the local block identities gives Ew required directions. The earlier edge-lane reshaping already forces nearly full w-dimensional input span for almost every gate at leading rank alone; this transpose is a complementary growth-sensitive statement, not an attribution of a new span lower. The substantive new dimension here is **output** footprint at moderate growth.

Prior context: the coefficient growth metric is the one from [Ballard et al.](https://doi.org/10.1137/15M1032168), not a direct rounding guarantee. Worst-case mean growth here is distinct from [Dai–Lim](https://arxiv.org/abs/2207.08769) Euclidean nuclear stability and from Miller's strong componentwise criterion. This proof only discounts local rank-one summands and uses finite inequalities, no public novelty claim and no direct user notification.
