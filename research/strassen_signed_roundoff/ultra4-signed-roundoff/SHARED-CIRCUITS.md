# Signed Gram roundoff bound for shared addition circuits

The main bound in README.md treats direct signed trees. The extension here
permits an arbitrary causal add/subtract DAG for each encoder and output
decoder, including coefficients that are exactly zero only by cancellation.
This applies to the actual local **1,473-addition, 313-multiplication A257
program**, not just a sparse, unreused expansion of its factors.

## Building the certificate from a DAG

At a fixed run, hold every relative rounding coefficient fixed. Unroll the
linear map from its sources to a given output as a sum over signed paths.
The exact coefficient is the signed total, while the path mass is the sum
of absolute path weights. Either quantity is computed by linear propagation
through the original DAG without unrolling. With the local maximum path
depth q_X for circuit X∈{U,V,W}, its computed coefficient differs from
the exact one by at most η_X times its path mass, with

    η_X = (1+ε)^q_X − 1.

This remains valid if a computed or exact coefficient is zero, a wire is
shared, different downstream paths round differently, or a zero exact
coefficient is the cancellation of two positive path masses.

Pick a subset S of the three operations {U,V,W}. For a given output digit g,
define an auxiliary local Gram calculation:

- On the W side, use the magnitude of the exact output coefficients if
  W∉S, or the path mass if W∈S.
- On the U or V side, if the side is not in S, use its signed coefficients.
  If it is in S, use its nonnegative path-mass matrix instead.
- Multiply the left rank weights by positive λ, the right by reciprocal
  λ, as in README.md; choose independent diagonal Gram majorizers on
  both sides.
- Let β_S be the maximum, over g, of the square root of the product of
  the two diagonal traces. There are exactly eight numbers β_S.

Put

    B(ε) = Σ_{S⊆{U,V,W}} β_S ∏_{X∈S} η_X.

Then the general DAG forward bound at L stationary levels with scalar
leaf products is

    ||computed C − AB||_max
       ≤ [(1+ε) B(ε)^L − β_∅^L] ||A||_max ||B||_max.       (2)

The expansion against ε=0 has leading coefficient

    β_∅^L [1 + L Σ_X q_X β_{ {X} } / β_∅].

Thus the signed, exact Gram base survives even when the path supports
are larger than the exact supports. For finite ε, use the entire formula.

### Proof

Fix the output digits. Freeze the relative errors of that run, as before.
Fully expand each encoder stage and decoder coefficient into exact plus
perturbation, and group the terms by a sequence of masks S₁,…,S_L indicating
which of the three are perturbed at each level. Mask choices for U,V,W
are independent algebraic choices in this expansion, not assumptions on
the actual dependencies among rounding variables. Even when a coefficient
depends on suffix coordinates or on different branches, the corresponding
path masses and depths are uniform local upper bounds.

For a fixed mask sequence, use on each side the same weighted tensor
stage analysis as in README.md, with the Gram majorizer for that digit
and mask. A selected encoder perturbation is bounded in absolute value
entrywise by η_X times the path matrix, giving an operator norm ≤η_X
on its diagonal weighted domain. A selected W perturbation contributes
one η_W to its diagonal pairing norm after the path weights have been
split between the encoders. Unperturbed stages are norm contractions
by their signed Gram. The row weights may be zero: a term with zero
bound does not reach that output for this mask and is omitted.

The resulting bound for this mask sequence, with the noisy leaf multiply,
is (1+ε) times the product of β_{S_j} and the selected η factors.
In the all-empty mask term only the leaf multiply perturbs the exact
algorithm, so use ε instead of 1+ε after subtracting the exact result.
Sum the geometric expansion across all masks. This gives
(1+ε) B(ε)^L−β_∅^L as claimed. The argument does not require independent
errors and does not assume that accidental zeros remain zero after rounding.

## Verified application to A257

- Exact arithmetic counts: 401+457+615=1,473 signed additions and 313
  bilinear products. Every tensor coefficient has been checked.
- The max path depths are 7,9,16. There are **0, 44 and 268** source-to-target
  coefficients, respectively, whose exact coefficient is zero but whose
  absolute path mass is not. Ignoring these on the right or output
  would not be a valid error analysis of this DAG.
- β_∅ < 1676.145, compared with **2151** from the familiar coefficient
  magnitude bound for these exact factors. This comparison concerns
  exponential factors, not identical prefactors or measured errors.
- The eight exact β² values are in slp313.json; rounded values in order of
  binary masks (bits U,V,W) are 1676.145, 2026.758, 2078.653, 2513.462,
  1941.414, 2312.715, 2359.413, 2810.658 (upward).

Verification reads A257's original signed gates, propagates exact signed
matrices and absolute path masses independently, matches the A255 tensor
factors, checks all 194,481 tensor coefficients, recomputes the signed
triangle Gram certificates and reproduces the constants.

    python3 -B slp.py --verify
