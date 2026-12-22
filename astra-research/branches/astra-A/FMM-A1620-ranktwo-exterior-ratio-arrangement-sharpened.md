# A1620 | Extended order-10 commutators cut the generic exterior ratio arrangement

Scope: an actual rank-14 A1463 completion U of the active 21-slot core, in characteristic zero. The statement covers rank-two as well as rank-one exterior slices, for all δ, and improves the finite ratio arrangements A1552. It is not a rank-152 algorithm or global lower bound.

Use the A1552 normalized flags in held mode A. Assume a_A is not proportional to L_A. Let v be an A-exterior-active inner ratio, and W=span(L_A,a_A,v); below we only discuss v outside span(L_A,a_A). Use bars for classes modulo L_A. Let G_i be the six 3D matched-cover spaces, M_ij the 2D span of the old missing-corner diagonal characters, and χ_k the nine diagonal character rays. Let b′=a_B−δ_Bδ_C L_B. In the fixed normalized coordinate basis write b′_r1,b′_r2 for its values at the two omitted rows other than the original corner row.

1. For **every** b′, W mod L must meet at least one of the six G_i. Thus the two spare row/column character pairs and the original corner-character pair in A1552 are not needed in this nontrivial ratio branch.
2. If at least one of b′_r1,b′_r2 is nonzero and W mod L contains no diagonal character ray, then W mod L meets at least three G_i **or** meets M_ij.
3. Suppose further that the class of a_A avoids all pairwise sums G_i+G_j and M_ij. Then every exterior-active ratio lies modulo L_A in the union of span(a_A,χ_k), span(a_A,d_A), and span(a_A,M_ij), all taken in quotient coordinates. Here d_A is the same explicit infinity direction as A1584/A1607. This includes v in span(a_A,L_A). The consequence uses that the only nonzero triple intersections of the six G_i in each rotation are four copies of the ray d_A, verified exactly in A1620.

## Use the exterior row and column rather than discarding them

First shear the B,C exterior coordinates as in A1577, but allow a general c′=a_C−δ_Aδ_C L_C. Then send s_A to −v, killing its actual product; the 9×10×10 tensor has rank ≤13. For a held functional x its slice has block form
```
[ C′_x − x(v)L_B(c′)^T      x(L_A)b′ ]
[ x(A′)L_C^T               δ_B x(L_A)−x(v) ],
```
with A′=a_A−δ_Aδ_B L_A and C′ as in A1577. Consider f0,y,z in the annihilator of W, with C_f0 invertible, and a reference fε in the annihilator of L_A,a_A approaching f0 with fε(v) nonzero. Its order-10 reference is block diagonal, with upper block C_fε−fε(v)L_B(c′)^T and bottom scalar σ=−fε(v). For small nonzero ε both blocks invertible. Normalize and take the commutator of x+t z with y. The y-operator is block diagonal with zero last entry. Multiply the last column of the commutator by σ: rank stays ≤6 for ε≠0 and this scaled matrix has a limit as ε→0.

In that limit the top block is the normalized old 9×9 commutator with x-slice corrections, the off-diagonal blocks are
```
top-right = −x(L_A) Y b′,
bottom-left = x(A′) L_C^T C_f0^(-1) Y ,
bottom-right = 0 .
```
Use A1552's change of basis in the old rows/columns when reading these formulas. At the selected omitted column s2 of the bottom-left block the normalized L_C coefficient is nonzero, and the column is diagonal for Y; hence this entry is nonzero for x(A′) nonzero on the appropriate generic y. At omitted row r1 or r2, the top-right reads a nonzero diagonal entry times x(L_A)b′_r, when the two factors are nonzero. Neither block receives terms from t z. Choose x with x(L_A)=1, x(v)=0 and x(A′) nonzero; these conditions are independent by the assumptions on v and a_A.

- With six good cover spaces, choose all six matched rows and columns plus last row and column s2. The t^6 coefficient of the seven-minor is the product of the exact supported six-pivot determinant and the nonzero bottom-left entry. All diagonal directions are covered by the matched cover spaces, so f0 and y can be chosen in the necessary nonempty opens.
- With five good covers, choose those five matched rows/columns and the bottom row/column and r,s2. The t^5 coefficient uses a 2×2 corner with bottom-right zero and both off-diagonals nonzero. Every corresponding five-matching is still unique: an alternative would extend to an alternative original matching.
- With four good covers, choose those four matched rows/columns and the bottom row/column and i,r,j,s2, for r one of r1,r2 with nonzero b′_r. The t^4 coefficient uses the 3×3 residual on rows i,r,bottom and columns j,s2,bottom. In column j both row r and the bottom row are zero: the old exceptional corner is only (i,j), the shifts with L_C vanish in column j, and x(v)=0 kills the remaining perturbation. If W misses M_ij the (i,j) entry survives by the old corner character difference. The determinant is the product of this entry and the two earlier nonzero off-diagonals. Again the four-matching is unique. All coefficients contradict rank≤6.

For item 3, if a_A avoids pairwise sums, the intersection of two or three spaces G_i+span(a_A) is their original intersection plus span(a_A). Triple intersection calculation then reduces to d_A. If a_A avoids M_ij, meeting M_ij puts the ratio in its span with a_A; likewise for any diagonal character. This proves the claimed finite union.

**Scope clarification:** throughout the ratio sharpening assume a_A not on L_A (in particular A′ and L_A are independent), as is automatic in the generic item 3. The aligned branch was handled separately by A1610. The statements concern each actual product separately and do not claim these ratio conditions are sufficient or globally impossible.

Artifact: FMM-A1620-ranktwo-ratio-arrangement-replay-result.json and fmm_a1620_ranktwo_ratio_arrangement_replay.py eliminate numerical basis assumptions, verifying the missing row/column supports, corner, all submatchings and triple-intersection lines in all rotations.
