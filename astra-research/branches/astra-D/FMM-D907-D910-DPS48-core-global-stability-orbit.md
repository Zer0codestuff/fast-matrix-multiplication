# Global stochastic-moment lower on the rational fixed-core arc and all real physical gauges

For every real regular point of the D901 48-product core curve, and every real invertible physical basis change on each of the three 4D spaces, the first two matrix-product legs satisfy

    Φ = Σ_i ||U_i||_F² ||V_i||_F² ||W_i||_F² ≥ 512,
    Φ + 2Ψ ≥ 896,   Ψ=Σ_i ||U_i V_i||_F² ||W_i||_F².

These are global along this curve and its full real GL4³ physical orbits. This is not a global Brent-variety theorem, a claim for a different order of the multiplication legs in Ψ, a deterministic forward-error/wall-clock guarantee, or a product-count reduction. The bound is attained at t=0 and at three removable finite-atom limits t=−1, +1 and ∞ independently materialized in D910. It is strict for all other regular values of t. No assertion that the four limiting decompositions are mutually inequivalent.

## 1. Reduction of all physical metrics to a simultaneous exact projector split

A physical basis change G_j is characterized for these objectives by SPD P_j=G_j^T G_j. The squared norm of the transformed U is tr(P_0 U P_1^−1 U^T), and analogous expressions apply to the other factors and to U V (the shared P_1 cancels in that product). Along any geodesic P_j(s)=P_j(0)^(1/2) exp(s X_j) P_j(0)^(1/2), each of these norm factors is a sum of exponentials in s with nonnegative coefficients: take real orthogonal eigenbases of the symmetric X_j and expand squared coordinates of the constant transformed matrix. Products and sums retain that form, so both objectives are geodesically convex on the product SPD space with its affine-invariant metric.

On the entire rational curve D909 checks 16 exact axis-preserving symmetries with scaled orthogonal physical maps. Slot rescaling cancels in the objectives; therefore they are invariant under these simultaneous orthogonal conjugations of the SPD metrics. Average the finite orbit of any given metric triple by its metric barycenter. It obeys every conjugation (uniqueness), and Jensen cannot increase either objective. This applies on the product of SPD Hadamard spaces, by [Sturm's metric Jensen theorem, §6](https://publish.illinois.edu/ymb/files/2020/04/Sturm-2003-Probability-measures-on-metric-spaces-of-nonpositi.pdf), and the standard SPD geometry, e.g. [Lawson–Lim](https://shb.skku.edu/_res/mao2016/etc/JLawson.pdf). This is metric/geodesic averaging, not Euclidean averaging of matrix logarithms.

The symmetric commutants at the three vertices have exact dimensions (3,2,3) and are spanned by disjoint rational orthogonal projectors; D909 verifies all identities and the dimension. Write the metric eigenvalues in these groups as exp(ℓ_a). In this reduction each objective is a sum Σ_b c_b(t) exp(b·ℓ) with nonnegative rational functions c_b, and at most 147 exponent vectors. D907 computes them by exact Frobenius norms of projector blocks, no floating eigendirections. In particular S=Σ_b c_b(0) is 512 or 896 and Σ_b c_b(0) b=0 exactly. For Ψ, orientation and physical cancellation are explicitly those of U V; the same number has not been claimed for permuted orientations.

For weights p_b=c_b(0)/S on the strictly positive base coefficients, weighted AM–GM gives

    (Σ_b c_b(t) exp(b·ℓ))/S ≥ ∏_b (c_b(t)/c_b(0))^p_b.

The exponential factor disappears exactly because Σ_b p_b b=0. Thus it remains to show the positive function R(t)=∏_b |c_b(t)/c_b(0)|^(2c_b(0)) is at least 1, all actual weighted coefficients being positive at regular t. The exponents of R are integers; checking it requires no arbitrary-precision log inequalities.

## 2. Exact one-variable lower

Normalize each univariate factor in R by its nonzero value at t=0. All factors of R other than t²+2t−1 and t²−2t−1 have no real roots; D908 checks this with exact Sturm division. At regular points the original positive-base c_b cannot vanish (the polynomial factors in their numerators all appear with positive weights, and possible cancellations are only against factors from the common denominator; these cancel factors only on excluded poles).

Exact logarithmic differentiation gives N(t)/M(t) for R on the real domains of positivity, with numerator degrees 107 and 211 and denominator degrees 110 and 214, respectively. M is squarefree; its only real roots are the four simple roots of (t²+2t−1)(t²−2t−1). In each case N is a nonzero constant times t(t²−1) times a strictly positive even reciprocal polynomial. The latter positivity is exact: express its signed degree-104 or degree-208 polynomial as t^(degree/2) times a polynomial in t²+t^−2−2 with all 27 or 53 integer coefficients strictly positive. Continuity/constant term suffices also at zero. Thus R rises from 1 at 0 up to the positive root √2−1, descends to 1 at +1, rises across the next positive interval up to √2+1, and descends again to 1 at infinity. Here only the signs of the derivative on each pole-separated interval matter, not the value at a pole. The negative half-line follows by the same sign analysis (or reflection); normalizations at −1,+1 and ∞ are checked by exact rational factor products. Consequently R≥1 and the desired inequalities follow, strict away from the listed endpoint values. 

Exact certificates:
- D907 coefficient arrays SHA 8871fc9c34cce78906828f5bdc280bb912814268981c172ff0daef8f94406f57.
- D908 exact one-variable proof SHA 90a4918f13a6896e7e2dc5c8132d6ca0dd82f7937f7119e1160d7c95c0a97db2.
- D909 full curve symmetry and projector replay SHA 63ecf573fa3268cdf1a68a2cd6f19cb826db0056b03368d879a44b937a5388a5 (12,288 polynomial factor-entry equalities plus the unchanged-anchor comparison).
- D910 finite-atom boundary tapes at 0,−1,+1,∞, with exact Brent, rank count and moments, SHA c8feca7e70875fdee480febcbbad9f7ce80dfafa15cfa708a0afa633e1dd3e70. All four have 48 nonzero terms and 48 distinct projective factor directions in each leg.

Unlike the earlier D877 local full-tangent stability, this argument is global in the real core parameter and the physical change of basis, but the fitting chart is only the one-dimensional fixed-32 rank-two arc. The product integral obstruction D902 is independent of these real moment inequalities.
