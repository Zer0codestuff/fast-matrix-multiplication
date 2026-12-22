# Exact Brent tangents under Kronecker products, and the 15 mixed DPS×Strassen directions

For each integer h≥1, the completely unrestricted ordered-factor Brent tangent space at the h-fold tensor power of the standard Strassen decomposition has dimension
[
  3,10^h-7^h
]
over every characteristic. In particular Strassen² has tangent dimension 251 and Strassen³ has 2,657, not just the physical-gauge dimensions. At the ordinary accurate rational DPS48×Strassen rank-336 seed, the full tangent dimension is exactly **1,639** (rank 62,873 on 64,512 variables). The quotient by all outer-only and inner-only tangents and full 8-dimensional physical gauges has dimension 15. We exhibit 15 individually exact noncentral arithmetic arcs whose tangents span that quotient. These are tangent/local statements, not product-count improvements, not a simultaneous integrability claim, and not a classification of the whole local component.

## General transfer

For a fixed three-factor decomposition let (S_i) be the tangent-image subspace obtained by varying **only** factor i. For example (S_1=Aotimesoperatorname{span}_j(b_jotimes c_j)) when the mode-1 factor space is A. Define (d_i=dim S_i), (p_{ij}=dim(S_icap S_j)), (g=dimigcap S_i), and the inclusion–exclusion defect
[
 delta=sum_i d_i-sum_{i<j}p_{ij}+g-dim(S_1+S_2+S_3).
]
Primes designate corresponding quantities for a second decomposition. The Kronecker decomposition has tangent-image spaces (S_iotimes S'_i) after a fixed permutation of indices. Their dimensions and pair/triple intersection dimensions are (d_id'_i,p_{ij}p'_{ij},gg'), respectively. Its defect is (delta,g'+g,delta'), hence its full derivative rank is
[
 sum_i d_id'_i-sum_{i<j}p_{ij}p'_{ij}+gg'-delta g'-gdelta'.
]
This reduces repeated products to small local ranks; multiple factors' defects combine without dividing by the (g)'s.

Here is an elementary proof of the defect formula, based on the familiar classification of a triple of subspaces (the three-subspace (D_4) problem). Split off the common intersection using any linear projection onto it. Split off each remaining pair intersection by a projection onto that intersection that vanishes on the third mode, possible since their intersection is now zero. This preserves the three subspaces as direct sums and leaves them pairwise disjoint. In that case express (S_3cap(S_1+S_2)) uniquely as (x+y); both maps to (x) and to (y) are injective, so a basis produces independent 2D blocks with lines (Ke,Kf,K(e+f)) assigned to modes 1,2,3. Complete the three complements and the ambient space to obtain 1D pieces with any set of modes present. Each 2D block contributes one defect; each 1D piece contributes zero. On products of these pieces the defect of the synchronized sum is zero for two Boolean pieces; it is one for a 2D piece times a 1D piece with all three modes present, and zero otherwise. For two 2D pieces, the three diagonal line products are independent (the third has a nonzero cross-coordinate), so the defect is zero. Summing proves the formula in every characteristic.

## Exact instantiations and checkpoints

For standard Strassen, (d_i=28,p_{ij}=10,g=7,delta=0). D1073 independently checks unit minors in all seven relevant smaller rank matrices plus a block matrix giving the triple intersection, and the exact integer ranks; its JSON hash is `e86207aa4839e43ee5d1dd0843b0b2b6a3f24dbc60dcb800fe64550bf10cbf0d`. The higher rank minors vanish integrally and the selected unit minors stay nonzero in all fields. Tensor powers then have tangent derivative rank (3,28^h-3,10^h+7^h), while the ordered-factor ambient dimension is (3,28^h).

For the accurate DPS48 tape, (d_i=768,(p_{12},p_{13},p_{23})=(64,65,65),g=48,delta=5); the D873 integer gauge and tangent basis provide exact rank bounds, and D1067 computes the intersection ranks using exact integer nullspaces of that small exact tangent matrix. The resulting 8-by-8 Jacobian rank is `3*768*28-194*10+48*7-5*7=62873`. More generally accurate DPS48×Strassen^h has tangent dimension (194,10^h-43,7^h) in characteristic zero. The D1067 JSON hash is `aa54a1d343af5c478d513339b741379754005cdc0be583ff96083a8f8a476172`. The prior art for Brent Jacobian dimensions and gauge lower bounds includes [Li–Bao–Zhang](https://arxiv.org/abs/2303.09754). The exact base DPS nullity 151 was also reported by [Li–Wang–Hu](https://arxiv.org/abs/2607.15069v2), so it is only an input, not a claimed new result; D873 replays it exactly. Neither reference is used as a claim about the full rank-336 solution component.

## Mixed quotient and exact arcs

For each of 48 outer slots, separately vary the 7-term Strassen factorization (23 tangent dimensions). For each of 7 inner slots, separately vary the 48-term outer factorization (151 tangent dimensions). These first-order spaces of dimensions 1104 and 1057 intersect precisely in the 672 reciprocal individual product rescalings: per factor, the images allowed by both are the line of the original simple Kronecker factor, and complete atoms are independent by pair-product independence. Their sum has dimension 1489. Project each variation of (Xotimes Y) to ((K^{16}/KX)otimes(K^4/KY)). The kernel inside the tangent is exactly that sum: its image has dimension at least 150 by the following independent 150-minor, and 1639−1489=150. Modulo these projections, entangled physical gauges add exactly 135 dimensions: D1068 gives rank 135 mod 1009 (minor residue 726; JSON `6417cba613a2d7f87ef112f7c4b892e429db8f1b7d63650f748c55753cda6094`), and the 57-dimensional separated gauge input space (mathfrak{gl}_4otimes1+1otimesmathfrak{gl}_2) in each of the three vertices is killed by projection.

For each of the five D887 scalar vertex parameters, choose a single nonzero matrix value (sH) in its own 2×2 vertex coefficient algebra, leaving the other scalar parameters zero; take (H=E_{12},E_{21},operatorname{diag}(1,-1)). Each curve is exact via independent-vertex evaluation D1054, regular at zero (its univariate formal denominator is a unit at zero); the base factors are rescaled to D873 normalization. These 15 directions together with the entangled physical columns have rank 150 mod 1009 (minor residue 151, D1072 JSON `a4f2af1ac14a5fb683f3a315d1b8d543653f6f8b7f77556756a5b26c6de2ad8c`). Thus each new basis direction integrates separately and their quotient really spans all 15 dimensions. Combining two parameters at the same vertex by arbitrary **noncommuting** matrices is not covered; second-order constraints then require a separate calculation.
