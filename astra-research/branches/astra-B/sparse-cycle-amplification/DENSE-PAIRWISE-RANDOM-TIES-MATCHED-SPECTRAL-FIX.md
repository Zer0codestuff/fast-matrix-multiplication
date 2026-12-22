# The iid dense rank-one bias disappears by randomizing exact ties only

On the exact same independent, identically distributed two-factor inputs of ecb11c9d…, the deterministic nearest-even and nearest-odd balanced trees both have coherent norm error asymptotic to nμ in root ulps, μ=Ω(log w). Keep the same separately rounded products and the same binary tree, but decide each exact addition tie with an independent fair bit. Then mean error is zero relative to the routed stored products and the spectral norm error is **Θ(√n)** with high probability. Relative to the true stored-operand matrix product this still holds for n→∞ with n≤w^(3−δ) for fixed δ>0, in particular square n=w. Thus the matched two algorithms differ by Ω(√n log w) in operator norm on these iid data, without full stochastic rounding of nonties. This is a quantitative comparison on the prior hard family, not a new stochastic rounding method, a hardware or throughput claim, or a general guarantee for changing binades.

## 1. Minimal randomized rounding suffices on this one-binade tree

Use the H-unit routing from ecb11c9d…. Product rounding gives exactly H+X+Y; all subsequent normalized averages stay in the same binade, so each addition can be evaluated as an average of two integer counters. An average is either an integer or a midpoint. Nonties are exact; at a tie select either equally near output with probability 1/2 using fresh independent randomness. The direct p-grid error is zero or ±1/2, and is centered conditional on all operands and previously revealed rounding decisions.

For one output, an error at size m has weight m/w in output average-grid units (equivalently unnormalized root ulps w/H). Exposing the nodes from the bottom upward gives a martingale difference sequence bounded by m/(2w), with sum of squared bounds

    Σ_{m dyadic, 2≤m≤w} (w/m)(m/(2w))² = (1/4)Σ_m m/w < 1/2.

Thus the final error A_ij relative to the **exact mean of its routed integer products** is centered and uniformly sub-Gaussian conditional on the matrix operands, by the bounded-increment exponential estimate. Give different outputs independent coin streams. Then conditional entries A_ij are independent, centered and uniformly sub-Gaussian, even though their conditional laws vary and the unconditioned entries can share operands. For a fixed pair of unit vectors u,v, uᵀAv has an absolute sub-Gaussian scale by sum of squared weights ∑(u_i v_j)²=1. A fixed-size sphere net in each factor gives ||A||₂≤C√n except with probability exp(−c n), uniformly over all operands. There is no assumption of independent unconditional matrix errors.

## 2. A matching lower norm on the hard family

For any given operands the randomized output in average H-units is integer, with conditional expectation equal to its routed exact mean m. If f=m−floor(m), every unbiased integer-valued output has conditional variance ≥f(1−f). Indeed for a=floor(m), (output−a)(output−a−1)≥0 pointwise, and taking expectation gives the inequality. We show f lies a constant distance from 0/1 with a fixed positive probability in the latest rare-tail bridge of ecb11c9d….

Condition on the full hypothetical baseline rows and columns **before** the last factor replacement flags of one dot. Its pre-replacement mean m₀ may be arbitrary. The probability of no flags among the 2w leaves is ≥7/8 and of exactly one is ≥7/64, since w=4D and each flag has probability 1/(64D). If one flag occurs, the routed mean increases by (D/2−x)/w∈[1/16,1/8] for an original factor offset 0≤x≤D_previous/2. If dist(m₀,Z)≥1/64 then no flags give a good fractional distance; otherwise every one-flag outcome has distance ≥3/64 (apply the reverse triangle inequality on the unit circle, with shift ≥1/16 and ≤1/8). Thus unconditional probability f∈[1/64,63/64] is at least 7/64, uniformly over stages and n. In particular E A_ij²≥(7/64)(63/4096)>0.

The fourth moment is bounded uniformly by §1. Two entries with disjoint row and column have independent input rows, columns and coins; the variance of n^−2 Σ A_ij² is O(1/n) by counting only O(n³) potentially dependent ordered pairs and using Cauchy–Schwarz. With high probability ||A||_F²≥c n², hence ||A||₂≥||A||_F/√n≥c′√n. This uses exactly the same hard operand law, not another calibration distribution. It does not assert an exact spectral edge or circular law for the randomized tape.

## 3. Restoring the true stored product reference

Relative to the true original stored-operand product, the error is E=A−C where C_ij=(1/w)Σ X_il Y_lj/H is the omitted cross term in average-grid ulps. The bridge gives E X=μ/2 and E X²=O(D) (the same geometric second-moment estimate as d4f1e3c0…). The mean of C is μ²/(4H) and its variance is ≤(E X²)²/(H²w), by independent lanes for a fixed entry. With H≥2D² and w=4D this gives
 
    E||C||_F²/n ≤ C′ n (μ^4/w^4 + 1/w³).
 
For n≤w^(3−δ) and μ=O(log w) (the per-stage mean rise is bounded), the ratio tends to zero, so C perturbs norms by o_P(√n). If one also stochastically rounds the products faithfully using the dropped cross as their exact mean correction, the product-stage bias is exactly removed instead, but that is not needed for the minimal ties-only claim. The ordinary deterministic pairwise mean error is −μ+O(1) ulps on this family and its actual norm was nμ(1+o_P(1)). Relative to that deterministic tape the fair-tie spectral change is stronger than merely correcting a scalar average.

Relevant primary prior: [Connolly–Higham–Mary](https://doi.org/10.1137/20M1334796) on stochastic arithmetic and its avoidance of stagnation, and [Hallman–Ipsen](https://arxiv.org/abs/2203.15928) on summation trees. This proof specializes their neighboring ideas to an exact tie-only coin model, supplies an explicitly matched iid adversarial law with coherent deterministic bias, and verifies a lower as well as an upper spectral scale. No novelty is claimed for ordinary stochastic rounding itself.

## 4. Replay

Run python3 verify_dense_pairwise_random_ties_matched_spectral_fix.py. It checks exact conditional unbiasedness and finite variance floors for small trees via complete coin-law enumeration, verifies the one-replacement displacement and fractional-distance count logic, and performs separate diagnostic integer-rounded dense samples. Its diagnostic spectral values are not used in the proof.
