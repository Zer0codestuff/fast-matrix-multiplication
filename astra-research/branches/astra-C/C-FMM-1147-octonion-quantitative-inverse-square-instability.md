# C1147. Explicit inverse-square blow-up for any near-real rank-17 octonion formula

Let O be the real octonion multiplication tensor in orthonormal coordinates. Suppose a real tensor

    T = Σ_{i=1}^r η_i a_i⊗b_i⊗c_i,    r≤17,    |a_i|=|b_i|=|c_i|=1

satisfies Δ=||T−O||_F≤1/(2√3). If Δ=0 there is no such tape; if Δ>0 then

    max_i |η_i| ≥ 1/(104448 Δ²).

This is a norm bound on actual simple summands (invariant under factor rescaling), not merely a formal valuation obstruction, not a forward-error or bit-model theorem, and not an unconditional Euclidean border rank 18 lower bound. Jain's known ordinary rank ≥18 is [arXiv:2608.16649v1, §§1–2](https://arxiv.org/html/2608.16649v1); the result here addresses even non-exact near-sequences if they exist. Neither compactness nor a bound on the signs or relative magnitudes of summands is needed.

## 1. Uniform numerical scalar pairing on every five-term cut

Cut any five chosen terms in any one mode by taking a real orthogonal three-space U perpendicular to their short factors. All mode permutations are allowed because fixing any one argument of the octonion trilinear form gives a similarity on the other two. In the C1081 orthogonal long gauge, the target short wedge map is the symmetric real K with K²=K+2I, hence ||K^{-1}||₂≤1. The perturbing wedge map E has

    ||E||₂ ≤ Σ_{j=1}^3 ||ρ(e_j)||₂ ||E_j||₂ ≤ √3 Δ,

since the cross-product matrices have norm one and the three short slice errors have total squared Frobenius norm at most Δ² after the restriction and orthogonal gauges. Therefore K+E is invertible and ||(K+E)^{-1}−K^{-1}||₂≤2√3Δ by the inverse resolvent identity. This is uniform in U. It forces r=17: if r≤16 the five cuts leave ≤11 simple wedges, rank≤22<24 (r is already ≥8 by any invertible real fixed slice). Likewise every six term factors in a mode are independent, else some three-space would kill all six. In particular every requested five-cut has exactly twelve nonzero projected terms.

The invertible approximation on U factors squarely through the twelve two-dimensional short wedge spaces. Its inverse compressed between different term spaces is zero, and on a term's own adapted two-space its block is skew, exactly as in C1081. For any survivor pair i,j take a real unit w perpendicular to both projected short factors. The exact compressed diagonal test on w⊗b_i,w⊗V(U)c_j is zero for this approximating inverse, including i=j; V(U) is the orthogonal output gauge. For the target inverse, K^{-1}=(K−I)/2, the skew cross-product part gives zero and the remaining entry is −⟨b_i,V(U)c_j⟩/2. Unit lengths and the inverse difference bound give

    |⟨b_i,V(U)c_j⟩| ≤ 4√3 Δ,     i,j outside the cut.          (*)

The estimate does not divide by the angle between the two short factors.

## 2. Small singular direction in each full factor matrix

Let C_all be the n=8 by 17 matrix of primitive unit C factors, of row rank eight because T has an invertible slice. Select eight actual columns forming a submatrix of maximal absolute determinant. Any C_all column is a linear combination of these selected columns with all coefficient magnitudes ≤1 by Cramer's rule. Choose any one unit B factor and cut five labels disjoint from it and all eight selected C labels. Applying (*) to that B factor gives a single unit C covector v with |vᵀc_j|≤4√3Δ on the chosen columns, so |vᵀc_j|≤32√3Δ on every column. Consequently

    σ_min(C_all) ≤ ||C_allᵀ v||₂ ≤ 32√51 Δ.

Cyclically this holds for all three full factor matrices. This coalescence bound uses actual maximally selected bulk columns, not a conditioning assumption on a prescribed basis. It is the numerical companion of the extreme Smith inequalities.

## 3. Combine two weak directions with the full target isometry

Choose unit directions a,c attaining the smallest singular values in their modes. The target contraction with a,c has norm one in the remaining input by normed multiplication's similarity property. Choose its unit maximizing direction b, so |O(a,b,c)|=1, and |T(a,b,c)|≥1−Δ≥1/2. On the other hand, using |b_i·b|≤1 and Cauchy–Schwarz on the 17 terms,

    |T(a,b,c)|
       ≤ (max |η_i|) ||A_allᵀ a||₂ ||C_allᵀc||₂
       ≤ (max |η_i|) · 52224 Δ².

This proves the explicit bound. Applied to a normalized convergent formal tape it recovers the 2m pole threshold, but it does not require the approximate formula to lie on an analytic arc, nor does it provide an upper construction.

## 4. Optional all-pairs singular-value envelope

The same argument is not limited to σ_min. In the top k orthonormal right-SVD rows of B_all select k columns of maximum absolute determinant. If E is their k×k submatrix, the whole top row array is E F with |F_ij|≤1 and orthonormal rows, so ||E^−1||₂≤||F||₂≤√(17k). For any unit vector in the span of the selected actual B columns, its top left-SVD coordinates have norm ≤1; writing that vector as a combination of the selected columns therefore costs an ℓ¹ coefficient norm ≤k√17/σ_k(B_all). Repeat for ℓ=9−k actual C columns and cut five labels avoiding both sets. Their dimensions sum to nine, so the two selected spans meet nontrivially after the long V(U) rotation. Taking unit vectors in this intersection and using (*) gives

    σ_k(B_all) σ_{9−k}(C_all) ≤ 68√3 k(9−k) Δ.

This holds on every pair of modes. It is not needed for the better constant in §3.
