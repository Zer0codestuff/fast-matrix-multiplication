# Independent review and exact reproduction

**Conservative significance: 9/10 (pure real-variable analysis).** This is an explicit refutation of the 2000 whole-line conjugate-exponent equality proposal in equation (A) of Ditzian's survey, together with the sharp leading endpoint laws at both ends for the classical first/second derivative inequality. It is not a measured computing result, an exact formula at general interior exponents, or a conjecture resolution for unrelated half-line, finite-interval, higher-order, discrete-difference, or operator variants.

With C_p = sup ||f'||_p^2/(||f||_p ||f''||_p) and R_p = (C_p/2)^p, the paper proves

* p^(3/2) R_p tends to 4/sqrt(pi e) as p tends to infinity;
* log R_(1+epsilon) = epsilon log epsilon + (1/2 - log 4) epsilon + o(epsilon) as epsilon decreases to zero;
* C_(p/(p-1)) > C_p for every real p >= 2^42.

## Primary literature and scope

The named equality is stated directly in [Ditzian (2000), §1, equation (A)](https://files.ele-math.com/articles/mia-03-02.pdf) on the real line for conjugate exponents. The paper also distinguishes the half-line case, and its Theorem 1.1 equates the whole-line and periodic constants. [Gesztesy–Nichols–Stanfill (2021), Example 3.3](https://arxiv.org/abs/2102.00125v2) discusses the classical endpoint values and unresolved interior sharp constant. [Castro (October 2026), §2](https://arxiv.org/html/2610.40849v1) gives non-sharp inequalities, not these endpoint laws.

Important historical credit: [Franco–Kaper–Kwong–Zettl (1983)](https://doi.org/10.1017/S030821050001297X) already gave explicit bounds and refuted a different, earlier conjecture of Gindler–Goldstein. The publisher's official abstract was accessible, but the full original was not; no attempt was made to bypass access or to infer its full bounds. Kwong and Zettl's 1988 paper (DOI 10.1090/S0002-9939-1988-0958067-2, author-uploaded public text) cites an explicit older continuous upper bound in its equation (2.4). That older bound is credited; no priority for individual finite-exponent comparisons against those historical bounds is claimed. The 2000 proposal postdates that work. Current targeted historical and 2025–27 exact-scope searches did not locate an equal conjugacy refutation or these two sharp endpoint asymptotics. This is bounded prior-art checking rather than an absolute historical-priority guarantee.

## Mathematical checks

I independently checked the entire argument, including the potentially delicate near-endpoint optimizations, not merely the finite controls.

1. Monotone arcs partition the nonzero derivative set for smooth compactly supported real functions. The ordinate/speed change gives the three actual physical integrals; the arc inequality sums by Cauchy, with no omission of the complement. The constructive profiles produce actual periodic W^{2,p} functions with vanishing first derivative at joins, then work on the line by cutoff. Scalar rotated-real-part averaging extends the same constant to complex functions.
2. The two outer intervals at first and last level hits give the exact convex energy-width bound (6). The endpoint lower bound on A and integrated width upper bound on B give the uniform estimate, including uniform exclusion of unbounded energy after p^(3/2) normalization.
3. The transformation g=h^(1-1/(2p)) exactly converts the weighted energy to an ordinary derivative energy. At bounded energy, the layer-width limit and the symmetric endpoint beta-integral limit both hold uniformly in the shift c. Maximizing the resulting explicit scalar bound gives L_g=2, with equality asymptotically obtained by the literal linear g profile.
4. Near p=1 the running maximum replacement is legitimate on both sides of a maximum and does not increase weighted derivative energy. The monotone square-root profile is absolutely continuous (the monotone composition has the null-set property and bounded variation). The weighted variation estimate controls the defect E and rules out large shifts. The coarse lower profile genuinely attains the stated explicit lower bound.
5. The near-maximizer localization follows from (24): first E=o(1), then the sublinear logarithmic bound forces E comparable to epsilon and c=O(sqrt(epsilon)). Both low portions lie within O(sqrt(epsilon)) of their endpoints, so their unweighted defect is bounded as in (25). The two variation contributions in (26) and (27) are both necessary. Normalized, they contribute 1-delta+o(epsilon) and delta+o(epsilon), so no larger-order variation is lost. The sharp upper coefficient follows by exactly optimizing epsilon log E-E. The explicit inverse boundary ramp gives the stated sharp lower coefficient and has finite arc length and derivative energy.
6. The explicit p>=2^42 comparison follows directly from the two coarse estimates, with e^4<64. No asymptotic or numerical inference is substituted for that finite comparison.

## Reproduction

The Mac original survived the offline interval unchanged. Its literal SHA256SUMS digest is 09fd64338635042d3f3a0961ecbe81874fedeb481579e8744119f7c8fb9a06c6. All original file hashes passed independently. The default python3 -B verify.py output matched evidence.json byte-for-byte, recording 48,494 exact controls, including actual piecewise arc integrals, width and energy checks, beta integrals, rational boundary-ramp identities and the explicit threshold certificate. The finite controls check concrete identities and profiles; the analytic argument supplies the unrestricted quantifiers and asymptotic limits.
