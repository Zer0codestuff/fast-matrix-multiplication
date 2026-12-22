# D843 — Exact variance-profile rate for DPS48/RandABC with exact linear maps

Let the public 48-product DPS recursion have k levels, N=4^k, exact dyadic linear maps and independent-in-history uniform RandABC orientations. Scalar leaves use stochastic rounding with relative variance parameter w, no overflow/underflow. For a fixed nonzero input norm product (S=\|A\|_F\|B\|_F\), write (v\) for the deterministic variance profile of its numerical error. Define the four numbers

    f00 = 43/384, f01 = f10 = 71/384, f11 = 49/128,
    K_r = (9 f00^r + 3 f01^r + 3 f10^r + f11^r)^(1/r),  1≤r<∞,
    K_∞ = f11.

The **sharp normalized geometric rate in every one of these norms** is (K_r\):

    sup_inputs ‖v‖_r/(w²S²) ≤ K_r^k,
    sup_inputs ‖v‖_r/(w²S²) ≥ (3/64) K_r^k  for actual independent adjacent-neighbor binary SR, 0<w≤1/16.

The upper permits arbitrary conditional variance-only arithmetic (with local conditionally centered independent-in-history orientation); the lower exhibits honest independent actual SR. Consequently the sharp Frobenius RMS growth is \((5/2)^{k/2}\) times wS up to constants, and the sharp fixed-entry RMS decay is \((49/128)^{k/2}\); at r=2 the variance-profile rate is \(\sqrt{1427/3072}\). These refer to norms of the variance profile: taking expectation of a random maximum is not the ℓ∞ variance profile. D829/D838 give different higher-moment statements. Sharpness is for this exact-linear program and normalization, not for all fast multiplication or finite rounded linear stages. For exact-linear shape the lower witness uses one nonzero entry per input, not a random input ensemble or a fictitious relative-injection arithmetic rule.

## Why the ambient pair spectral eigenvalue is not sharp

The twisting calculation of D825 genuinely produces a PSD pair matrix, but the **propagation** is only ever tested against a product of two input block Grams, not arbitrary PSD matrices on the pair space. Separate linearity reduces its optimum to two rank-one trace-one Grams. After fixing the external row i and external column ℓ of such a pure Gram pair, let a,b be the corresponding two inner length-4 vectors. In one physical class denote the inner invariant coefficients by A,B,C,D (diagonal-equal, cross-diagonal, diagonal-distinct, swap). The scalar on this separable pair is exactly

    C ‖a‖²‖b‖² + (A−C−B−D) Σ_j a_j² b_j² + (B+D)(a·b)².

This follows by separately summing equal and distinct ordered inner pairs. At the endpoints all displayed coefficients are nonnegative; check them from the exact four inner eigenvalues with (A=(\lambda_1+3\lambda_2)/4\), etc. Since the latter two terms are each bounded by \(\|a\|²\|b\|²\) and simultaneously attained on a common middle basis coordinate, the exact separable cap is A, not the ambient largest eigenvalue (A+3B\). Applied to each external class it gives the four stated f's. This use of separability is valid for **input-norm propagation**, not automatically for D842's exact-product forcing Gram; D843 does not replace that forcing cap by a separable one.

For an original output block take the weighted bilinear combination of the four f's by the two marginal input energy simplexes (as in D828). Its ℓ_r norm across the 16 blocks is separately convex in the two simplexes, hence maximized at vertex pairs, giving precisely the multiplicities (9,3,3,1). Apply Minkowski for the inner variance-profile norm and take the orientation expectation before measuring the norm of the concatenation. Since the linear stages are exact, there is no additive forcing. This gives the K_r^k upper bound with scalar base variance ≤w²S². The fixed-entry bound is the r=∞ statement (or follows for each given original marked output by the same norm argument). Input-index contractions in the exact case are not being replaced by a dimension-dependent source of noise.

## The same four numbers form an attainable local kernel

Use (A_0=B_0=E_{00}\) as matrices of scalar input coefficients and their k-fold Kronecker powers. Keep a single overall scale \(\zeta\in[1,2]\) on B. In every child with nonzero exact inputs the shorter normalized pair is still this same one-coordinate Kronecker pair, up to scalar signs/scales. For each original output block x, the expectation of the sum over terms of the squared exact local multiplier is precisely f_rc, with r and c indicating whether x is in the marked original row and column. This is the attained scalar diagonal A of the preceding quadratic form. For every fixed original output coordinate the expectation of the sum of squared complete leaf factors is thus the corresponding entry of the tensor power of this 16-entry nonnegative kernel. Correlations of different output coordinates are irrelevant to this variance profile because conditional on orientations the different leaf SR innovations are independent.

Concretely, at each fixed nonzero exact leaf product y (before the common scale), vary ζ uniformly in [1,2]. As in D832, the middle halves of complete rounding cells cover at least 1/4 of this scale interval for w≤1/16. On them the true adjacent SR variance is at least ((3/16)(w|\zeta y|)^2\), using cell fraction and spacing. Normalization by (S_\zeta=\zeta S_0\) cancels the scale. After summing the leaf variances times their squared output weights and averaging orientations, the ζ-average normalized variance profile is at least (3/64\) times the exact nonnegative tensor-power kernel coordinatewise. Convexity of ℓ_r and its monotonicity on the nonnegative orthant show existence of a deterministic ζ with profile norm at least (3/64\) times (K_r^k\); for any specifically marked entry use the corresponding linear coordinate bound. This is independent of the actual schedule/rounding realization. No input choice or scale depends on observed runtime errors. Finite exponent ranges may of course obstruct arbitrarily deep uniform normal range, as in D832.

## Finite linear precision: tighter certified upper propagation

At each nonzero endpoint test nonnegativity in the same class expression on the D825 exact eigenvalues. Keep **D842's separate exact-product and perturbation signed forcing** unchanged. The resulting exact recombination for conditional variance-only arithmetic (u for every primitive) gives:

| u cap | fixed-entry RMS /(uS) | Frobenius RMS /(uS) | variance profile ℓ₂ /(u²S²) |
|---|---:|---:|---:|
| 2⁻⁸ | 4.4 | (4.3(1.258)^{2k}\) | (6.2²\) |
| 1/16 | 4.4 | (4.2(1.273)^{2k}\) | (6.6²\) |

These replace D825/D842's earlier 1.318/1.332 Frobenius base caps and D842's 5 fixed-entry / 9 or 10 profile square-root caps. The Frobenius constant is allowed a slightly different prefactor to certify the appreciably smaller growth exponent. For D828 repetition the simultaneous dimension-independent threshold can consequently be taken as (8.8uS\). Normal range and ideal SR scope still matter; no deterministic RNE, hardware timing, or different rank claim. This finite-stage table is an upper bound only; the tight asymptotic rates above are in the exact-linear subcase.

`verify_D843_separable_variance_propagation.py` and its result JSON reproduce every amplitude and coefficient sign condition exactly, apply the distinct D842 forcing caps and verify all outward-rounded constants. Prior for RandABC is [Malik–Becker](https://arxiv.org/abs/1905.07439). The exact rates are for the specific DPS48 SLP coefficient tensor and the stated stochastic forward error, not for arbitrary signed-permutation schedules or all bilinear schemes.
