# Totally isotropic binary block: two explicit self-adjoint envelopes

Conditional exact 6×2×8, hypothetical R68 with h9 and the rank-one Hessian curve of F486/F487. Treat the previously omitted case where its two-dimensional E is totally isotropic for the chosen nonsingular symmetric scalar slice. Over the algebraic closure, use a Witt basis E (2), u (1, norm1), F (2 dual to E). The subspace Λ₀ of the commutant killing E has dimension3 and generic image E^⊥ under evaluation (F487), and is closed under the Jordan product. In blocks each member has form
```
 N = [ 0   v   A ]     A=A^T (2×2), c scalar;
     [ 0   c  vᵀ ]     every N is self-adjoint in the Witt pairing.
     [ 0   0   0 ]
```
Its square is w w^* where w=N u=(v,c,0), because the middle line alone contributes to the product. If the image of Λ₀→E^⊥ under N↦N u had dimension at least2, the squares of its elements would span the full symmetric square of that image. If dimension>2 this exceeds dim Λ₀. If dimension2, it equals Λ₀ and all operators have image in a fixed two-plane, contradicting generic evaluation onto E^⊥ dim3. Image zero would itself force all images inside E. Therefore this image is exactly one line. The kernel consists of a 2D subspace A₂ of Sym²E.

Every S in the full Hessian subspace preserves E and E^⊥ and is self-adjoint, so it has form
```
 S = [ R   b   B ]    B=B^T, lower-right Rᵀ,
     [ 0   s  bᵀ ]    and R A = A Rᵀ for each A∈A₂.
     [ 0   0  Rᵀ ]
```
A₂ contains an invertible symmetric matrix, since a two-dimensional space of symmetric 2×2 matrices cannot consist entirely of rank≤1 (any two independent squares have a rank2 sum). Normalize it by congruence, so the possible R form a 2D monogenic algebra: symmetric centralizer of the other nonscalar symmetric matrix.

* If the one-dimensional middle image contains a vector with c≠0, that image vector is nonisotropic and its squared projection belongs to Λ₀. Replace the middle u to be that vector after normalization. Then Λ₀=span(P_u)⊕A₂ and commuting with P_u forces b=0. Thus the S envelope has 2+1+3=6 dimensions.
* If c=0 on the middle image, choose v=e₁. The square of a representative N₀ implies e₁ e₁ᵀ∈A₂. Commuting with N₀ imposes Rv=s v (indeed all allowable R preserve kv by commuting with the square), and imposes the single skew equation R A₀−A₀ Rᵀ+b vᵀ−v bᵀ=0. It determines one independent linear component of b. Thus the envelope again has dimension 2+1+3=6, now with s prescribed by R and b constrained modulo kv.

If the enlarged max rank is five, S(Z) already has dimension six, so in either shape it is exactly the entire stated space. If the enlarged max rank is four and scalar quotient covectors are independent, S(Z) is a five-dimensional subspace of the envelope containing Sym²E and identity. The intermediate case where the restriction of the form to E has rank one is not treated here, and these are necessary structures, not an unconditional rank exclusion.
