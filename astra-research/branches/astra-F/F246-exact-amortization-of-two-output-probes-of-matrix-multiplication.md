# F246 — Exact multiplication count for two linear output probes of matrix multiplication

**Scope.** For X of shape a×m and Y of shape m×a, compute only two specified scalar linear probes of XY, not the full product. Let their coefficient matrices be U,V∈Mat_a(F_q); assume some combination of U,V is invertible. Normalize to (I,T), and let k be the number of invariant factors of T not dividing (x^q-x), and (g=sum_{lambda∈F_q}dimker(T-lambda I)), counted with geometric multiplicities. Then the exact bilinear rank of the two-output task is

    am + max(m k, ceil(m(a−g)/q)).

This gives exact cross-inner-lane savings over taking each rank-a pencil independently, including simultaneous exact matching lower bounds. Over Z_p, if the residue probe pencil has no projective root, the exact formula lifts at every level and to Z_p, with k equal to the number b of nonconstant invariant factors of the normalized residue T. No full square-matrix multiplication rank or exponent implication.

## Translation and proof

Write (x_j) for the j-th column of X and (y_j) for the transpose of the j-th row of Y. Then (XY=sum_j x_j y_j^T). The two probes are by definition (P_U=sum_{i,k} U_{ik}(XY)_{ik}=sum_j x_j^T U y_j) and analogously for V. Ordering the inputs by j, the scalar-pair tensor is exactly the pencil with m direct copies of the rotated U,V. Its first normalized slice is (I_{am}), and its second is (I_m⊗T). This is a linear reindexing and invertible changes of inputs and outputs, so preserves exact tensor rank.

The normalized residue operator's nonconstant invariant factors are the invariant factors of T each repeated m times. Indeed primary elementary blocks at every irreducible factor repeat m times, so sorting the exponent lists and aligning them at their high ends repeats each invariant factor m times. The numbers k and g therefore multiply by m. F245 now gives the formula exactly; F244 gives it over the p-adic integers and every finite level in the no-base-root case. This does not assume additivity of tensor rank under repeating pencils; quite the contrary, the count tracks precisely what can be saved.

For one lane, the count is (a+max(k,lceil(a-g)/q
ceil)). If (k≥(a-g)/q), there is no product saving from cross-lane batching. Otherwise batching gains exactly (mlceil(a-g)/q
ceil-max(mk,lceil m(a-g)/q
ceil)) products, which is positive precisely when the uncompensated per-lane ceiling is expensive enough. The asymptotic per-lane scalar product count is (a+max(k,(a-g)/q)) (limit as m→∞, with a,q fixed).

## Concrete p=2 probes

Take (a=3), U=I, and V the integral companion of (x^3+x+1), irreducible modulo 2. The exact two-probe count over F2, every Z/2^j and Z₂ is (3m+lceil 3m/2
ceil). Separate lane evaluation would use 5m. For two lanes the exact count is **9, not 10**; for three it is **14, not 15**; for even m the savings are m/2. Integer high-digit mixing of the full two-slice tensor is additionally allowed if the same residue holds, by F244, though generic such mixing no longer corresponds to applying fixed U,V to XY.

For this specific companion family the same lower and upper hold over **Z**, not just over Z₂. The direct sum of the (x^3+x+1) companion banks gives a unimodular starting basis. In each balancing transfer the missing-coordinate coefficient is a+c with a integral, so choose the integer c=1−a; the determinant remains a unit over Z. Split blocks have length ≤2 and tags 0,1, hence unimodular Vandermonde change of basis over Z. The same n+s tape therefore works without division, and binary reduction still proves optimality. This integral strengthening is specific to the companion family/tags, not every p-adically liftable pencil.

The tapes can even be **strict ternary** in this companion family: in the one-lane chains use tags (−1,0) and (−1), and in the two-lane chains use (−1,0),(−1,0),(0,1). The factors then all belong to {−1,0,1}; concatenate paired lanes and an optional singleton to preserve the same exact optimum for every m.

The accompanying script `f246-replay/check_f246_probes.py` constructs the literal exact integer tapes, tests 1,692 coefficients across lane counts 1,2,3,4,8 and emits all product factors for either one or two lanes. It checks each coefficient directly against the physical grouping as a probe of XY. The rank comparison is a product count for the specified probe task only, not a comparison of arbitrary dense full matrix multiplication or additive circuit cost. No publication.
