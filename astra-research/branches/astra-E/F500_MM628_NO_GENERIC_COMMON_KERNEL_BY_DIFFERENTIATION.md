# Differentiating a common kernel forces at least 21 cross-kernel dimensions

An elementary exclusion, over any characteristic-zero coefficient field; applied below to the residual 6×2×8 rank68 chart over Q. No cryptographic or publication context.

Consider an exact (n,2,m) bilinear decomposition with output W:k^R→D⊗U and first/second left evaluations lambda_r(t)=a_r+t a'_r (as covectors on D), right perpendicular beta_r(t)=b'_r−t b_r (on U). The exact identities are
```
 W( (lambda_r(t)(x) beta_r(t)(y))_r ) = 0,
 W( (lambda'_r(t)(x) beta_r(t)(y))_r ) = x⊗y.
```
The second uses left input (0,x) and right input (−t y,y). These are identities over the rational function field in t.

Suppose that for generic t and a fixed generic pivot a₀ with all lambda_r(t)(a₀)≠0, the normalized physical J=D₀B_perp(U) has a nonzero common quotient-kernel vector n(t): all normalized first-column diagonal translates D_x n(t) lie in J. Choose it over the rational function field by ordinary linear algebra (even if the common space has larger dimension, one nonzero choice suffices). Strong normalization makes x↦D_x n(t) injective. Upon identifying J with U, this is a linear injection nu_t:D→U satisfying
  beta_r(t) nu_t(x) = κ_r(t) lambda_r(t)(x)
for some κ_r(t), since D_x acts by lambda_r(t)(x)/lambda_r(t)(a₀) on each slot and identifying with U divides by that same reference factor. Equivalently κ_r(t)=n_r(t)/lambda_r(t)(a₀)^2 in this convention.

Let S_t:Sym² D→k(t)^R be the map with rth coordinate the square of lambda_r(t), as a symmetric bilinear tensor (write its value at x,y as lambda_r(t)(x)lambda_r(t)(y)). Exact cross correctness after inserting nu_t says
  W diag(κ_t) S_t = 0.
Differentiate this exact rational identity in t (with x,y fixed). The other two terms on the derivative are, by the second exact identity,
```
 W ( κ_r [lambda'_r(x) lambda_r(y) + lambda_r(x) lambda'_r(y)] )_r
 = x⊗nu_t(y) + y⊗nu_t(x).
```
Thus W diag(κ'_t) S_t is the negative of this symmetrized injection. It has rank n(n+1)/2 in characteristic zero because nu_t is injective. But as rational functions a zero κ_r has zero derivative, so the support of κ'_t is contained in the support of κ_t. Therefore
  n(n+1)/2 ≤ rank(diag(κ'_t) S_t) ≤ rank(diag(κ_t) S_t) ≤ dim ker W.
This is the desired bound. No derivative of a moving pivot, strong normalization, or chosen coordinates appears in the differentiated expression: one differentiates the displayed identity in the fixed ambient coordinates, and both evaluations are the original physical affine pencils.

## Consequence for the final 6×2×8 chart

At hypothetical rational rank68, dim ker W=20, smaller than 6·7/2=21. Therefore the original common quotient kernel must be zero generically. But after F421/F427–F432, F445/F459/F492 and F497, the only surviving profile is l=6, rho=6, H=25 and h=8. For generic first quotient map F₁ onto W0, K₁=ker F₁ is two-dimensional. Its image I under the other quotient maps is a line: the five-dimensional skew annihilator projects injectively onto the first component and annihilates I, and zero I would already give a common kernel. If the scalar rows K₁→I span two, the skew identities force every component of every annihilator to kill I; in particular every actual output moment map kills I, which lifts an extra crossed direction beyond physical J, contradicting h8. Consequently the rows span one, and their common kernel in K₁ is a nonzero line. This contradicts the differentiation bound above. This final kernel argument is F493, restated here independently of the conic refinements.

Subject to the indicated chain of prior reductions, this gives rational **rank at least 69** for ⟨6,2,8⟩. The independent re-review must cover the prior scoped reductions, not just this short derivative step. This is not a border-rank bound, not an all-fields assertion, and not a solution of a prime-rank target elsewhere.
