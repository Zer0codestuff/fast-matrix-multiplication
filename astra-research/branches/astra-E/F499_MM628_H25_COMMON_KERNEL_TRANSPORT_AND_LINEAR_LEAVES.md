# Exact common-kernel transport and linear leaves in the residual H25 chart

Conditional 6×2×8 exact, hypothetical R68 with h8,H25. Work at generic contracted direction t. Fix one invertible diagonal pivot a₀, normalize the six-dimensional diagonal family to D containing identity, and identify right physical U with J=D₀ B_perp. The original common projected F kernel is a line N=k n by F493/F494; equivalently D n⊂J. The right identification at another generic pivot with ratio T∈D is J_T=T J and its normalized diagonal family is T⁻¹D.

## Physical common kernel varies linearly over every pivot

A physical right vector represented by j∈J belongs to the new common kernel if and only if D j⊂T J. This is equivalent to D(j/T)⊂J, since diagonals commute. The identity belongs to D, so the latter condition implies j/T∈J, and then j/T∈N. Conversely T n∈J because T∈D and D n⊂J. Thus in the fixed physical coordinates the new kernel is represented by T N, and in the normalized new J_T frame it is T²N. Strong normalization makes T↦T n injective on the six-dimensional D.

Equivalently there is an injective linear map nu_t from the physical six-dimensional left row space into the eight-dimensional physical right space, carrying a generic pivot to its common F-kernel line. In terms of the first-column evaluation pencils lambda_r(t) and right-perpendicular beta_r(t), it satisfies
  beta_r(t) ∘ nu_t = κ_r(t) lambda_r(t)
for each physical term r, for one scalar κ_r(t) (possibly zero). Indeed the symmetric coordinate identity is μ_t(a,nu_t(b))=μ_t(b,nu_t(a)), both equal a product of the two left diagonal evaluations times the same coefficient. This linear transport is specific to varying the left reference at fixed t; constancy of nu_t across contracted directions t is not asserted.

## The canonical conic space gives algebraic leaves by projective 3-planes

Let D'⊂D be the four-space containing the identity and annihilating the left binary conic projection of F494, and V⊂J its four-dimensional physical preimage. By F495 D'V=J. For any generic invertible pivot T∈D', put V_T=T²V⊂J_T (since T V⊂J). Then (T⁻¹ D')·V_T = T(D'V)=J_T. More importantly the rank-one conic itself is transported:
  F^T_d(T² v) = T d v mod T J
for v∈V and an original d∈D, where the left normalized operator is d/T. This equals T times F_d(v). Multiplication by T induces a well-defined injective linear map from the old two-dimensional conic output span to P/J_T: representatives are linear combinations of d v, their T-translates are in P because T v∈J, and T J=J_T. It is injective because T is an invertible diagonal. Consequently the rank-one conic is preserved, with the same four-dimensional unnormalized D' annihilator. The nonconstant-projecting rank-one curve was unique at generic pivot, so the canonical D' is constant along its general projective three-plane (away from nongeneric pivots). On the dense open of P⁵, these are the general fibres of the rational map a↦D'_a into the Grassmannian of four-spaces; a general fibre is exactly its D'_a plane because each leaf contains its pivot.

In particular the H25 residual chart imposes a linear-plane fibration together with the globally linear kernel map nu_t. These restrictions do not assume the planes arise from a linear projection, and do not yet exclude the residual rank68.
