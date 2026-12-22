# C1133. The real octonion saturated pole threshold is at least twice the error order

The hypotheses and primitive conventions are those of C1132. In every 17-term real Laurent presentation of T_O+O(ε^m),

    P=max_i(−ν η_i) ≥ 2m.

This strengthens C1132's 3m/2 without requiring a balanced pole chart, distinct reduced heads, or integer weight spacing. It is not a real border-rank 18 theorem. The known ordinary-rank lower 18 in [Jain, arXiv:2608.16649v1, §§1–2](https://arxiv.org/html/2608.16649v1) remains separate.

## 1. The two sides of the Smith constraints

Let A,B,C be any ordering of the modes. For each k, C1132 §1 gives

    s_A(k)+s_C(9−k) ≥ m.

In particular s_B(8)≥m by pairing it with the unit exponent s_A(1)=0. Here is a different inequality, which uses the entire uncut target and is valid for any nonsingular target with the same primitive normalization (it does not itself need saturation):

    P ≥ s_B(8)+s_A(k)+s_C(9−k).                       (1)

In an integral Smith left frame P_X of each primitive factor matrix, let ξ_{X,j} be its dual row covectors. Every ξ_{X,j}(x_i) is divisible by ε^{s_X(j)}. Fix ξ_{B,8}; in the other two slots take the O-spans of covectors with indices at least k and 9−k respectively. If the right side of (1) exceeds P, every trilinear contraction with those choices has positive valuation on the approximant; its reduction on the target must vanish. The two reduced variable spaces have dimensions 9−k and k. The fixed reduced B covector is nonzero, so the resulting pairing is perfect by normed multiplication's nonsingular contraction property (in any mode), impossible for annihilating subspaces whose dimensions sum to nine. This argument uses reduced **dual** Smith spaces, not a division by a term angle or an assumption that all top-order term residues are nonzero. Apply (1) together with the lower pair inequalities to conclude P≥2m.

## 2. Equality forces a common symmetric spectrum and a normed extremal multiplication

Suppose P=2m. Applying (1) in all mode orders with k=1 shows s_A(8)=s_B(8)=s_C(8)=m, since all three are at least m. Then (1) for every k says every pair sum from §1 is exactly m. Comparing AB against AC and cyclic repetitions, all three Smith lists are identical, s_j=s_X(j), with s_j+s_{9−j}=m.

Choose the Smith frames orthogonal, not merely invertible: integral Gram–Schmidt on the columns of P_X produces Q_X R_X with R_X upper triangular and positive unit diagonal. For D=diag(ε^{s_1},...,ε^{s_8}), D^{-1}R_X D is integral invertible because s_j≥s_i for j≥i. Thus the orthogonal left frame Q_X preserves the actual Smith divisibility. The dual coordinates in §1 now identify with the Euclidean vectors in that frame. Denote by X_0 and X_m the respective reduced exponent-0 and exponent-m spaces. Their common dimension t is also the reduced head rank of each of the three primitive matrices. They are perpendicular because m>0.

A contraction with two arguments in exponent m and the third in any strictly positive exponent space reduces to zero: its valuation is at least m+m+(positive)−2m>0. Therefore multiplication X_m×Y_m in any two slots has its adjoint output in Z_0. As the restricted norm identity still holds, fixing a nonzero vector in either domain is a similarity and is onto this t-dimensional target. An equal-dimension three-space normed multiplication can be made unital by isometries: for chosen unit inputs u,v, the two restricted maps R_v,L_u are isometries onto Z_0; define z⋆z′=μ(R_v^{-1}z,L_u^{-1}z′), whose two-sided unit is μ(u,v). Hurwitz then gives t∈{1,2,4,8}; t≤4 already by the cyclic pair head-rank sum. Thus the exact-threshold extremal graded block is a real normed cross product of dimension **1, 2, or 4**. This does not imply a globally graded composition-algebra structure on the arc.

## 3. Scope and cross-checks

No valuations of coefficient sums are assumed sharp: every claimed zero uses only a lower bound strictly greater than zero. Reusing the role B at the top exponent is legitimate in either input or output slot by C1132's norm-similarity argument. The proof holds unchanged for quaternion multiplication at the corresponding saturated count seven (cut one short term to a 4×4×3 triple), but C1075 already excludes that real border count by other methods. It does not import the char-zero signature into characteristic two. The equality route now has a concrete residual structure, but P>2m arcs remain outside any equality-only exclusion.
