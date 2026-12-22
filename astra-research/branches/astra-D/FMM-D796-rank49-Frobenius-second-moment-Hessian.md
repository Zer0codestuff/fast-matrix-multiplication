# D796 — Entire rank-49 tangent has nonnegative constrained second variation at balanced Strassen²

At the balanced Strassen squared formula, let (Phi=\sum_{t=1}^{49}\|A_t\|_F²\|B_t\|_F²\|C_t\|_F²), the Frobenius second-moment coefficient proxy of [Xie et al.](https://arxiv.org/html/2609.26077v1). Work on the real ordinary 4×4 multiplication Brent constraints, with 49 displayed atoms. By D795 this point is stationary against the **entire** Brent tangent, not only physical (GL_4^3) gauge directions. The exact constrained quadratic form on the **153-dimensional tangent modulo per-atom scalings** has inertia
```
(positive, negative, zero) = (99, 0, 54).
```
Thus every twice-differentiable real exact 49-product arc through this point has nonnegative quadratic coefficient in Φ; for a nonzero tangent outside the nullspace it strictly increases at order two. This does **not** rule out descent with a null tangent at order ≥3, arcs whose initial derivative vanishes, or any better large scheme away from this center; no local or global full-variety minimum is asserted.

## 1. Rational quadratic form on the entire tangent

Pull back the balanced matrices to the original integer Strassen² chart through (P⊗P) (P as in D786). There the physical squared Frobenius norm is induced by the rational metric (K(X,Y)=\operatorname{tr}(X^T S_4Y S_4^{-1})), (S_4=(P^TP)^{\otimes2}). Write (g(X)=K(X,X)). The D795 exact half-gradient covector Y for one digit tensorizes to (Y_4=Y⊗Y) in the reordered coordinate tensor, with (
ablamathcal L=0) at the point for the Lagrangian (mathcal L=Phi-2\langle Y_4,F\rangle), where (F=sum A⊗B⊗C) is the Brent map. Along any feasible arc (mathcal L-Phi) is constant.

For one atom, the coefficient of degree two on a local variation ((a,b,c)) is
```
g(a)g(B)g(C)+g(A)g(b)g(C)+g(A)g(B)g(c)
+4K(A,a)K(B,b)g(C)+4K(A,a)K(C,c)g(B)+4K(B,b)K(C,c)g(A)
−2⟨Y₄,a⊗b⊗C+a⊗B⊗c+A⊗b⊗c⟩ .
```
Sum these 49 disjoint atom blocks. The basis over Q after quotient comprises for each of the three shared physical edges: 9 simultaneous-active-digit generators (one element of (mathfrak{gl}_2/KI) per digit, tensor product), plus 21 first-only and 21 second-only generators (3 per fixed other-digit term label). These (3·51=153) classes are an exact basis by the complete D795 coordinate-mask argument. Rescaling directions removed here are genuinely in the radical: both Φ and the Brent map are invariant under per-atom scalings throughout the ambient factor space; differentiating this identity and using (
ablamathcal L=0) annihilates their mixed Hessian terms at the center.

The replay constructs the 153×153 rational symmetric form by exact FLINT matrix operations on the factor blocks, then computes inertia by rational symmetric eliminations (permutations, Schur complements, and the optional exact e_i+e_j pivot when a nonzero off-diagonal has all diagonals zero). No thresholded floating-point eigenvalues are used. It serializes the whole form.

## 2. Interpreting the 54 nulls

Across any shared axis, a one-digit orthogonal rotation has a one-dimensional skew generator in the balanced Euclidean metric. Conditional on the other digit, there are seven such first-only and seven second-only generators, all independent in their D795 mask components (14 total). The two-active mask contains four more skew generators: one skew factor and one symmetric traceless factor, in either digit (1×2+2×1). They span the two-active part of the full physical orthogonal group on the shared four-dimensional axis; the two remaining global axis skew generators are the uniform one-digit rotations already counted. Thus these are 18 independent skew-orbit directions per shared physical edge, 54 total across the three edges modulo term scaling. Each is the derivative of an exact constant-Φ curve: a conditional orthogonal gauge is applied only on a complete Cartesian fiber, which preserves that fiber's tensor and makes each constituent norm individually constant. The same holds for global orthogonal gauges. Since the restricted form is PSD, every such zero-square direction lies in its radical; 54 independent such vectors account for its entire nullspace by the computed inertia. They include 18 global physical orthogonal directions and 36 additional conditional ones after removing the global part. The **span** need not integrate as a single joint equality manifold; the individual curves are exact.

Trace/cost stationarity and tangent rank are D795, not a numerically guessed orienting point. [Vermeylen 2024 Table 4.1](https://lirias.kuleuven.be/retrieve/a5e77aaa-c639-4f2a-a87e-144df5457236) already gives the rank-2101 Jacobian count; the constrained coefficient Hessian result is a separate calculation. Xie's physical or product-orbit coefficient proof does not give a constrained quotient Hessian containing these additional non-isotropy directions.

Replay `verify_D796_rank49_coefficient_Hessian.py` SHA `7196ddbcbdf366ef9d9cb2f9b5f6c32106772df90a0685dddcd69680566c54db`; JSON SHA `871c955310bfa1cee8f46bf05d73bf2644b3267385d6018539f2649c3eb12961`.
