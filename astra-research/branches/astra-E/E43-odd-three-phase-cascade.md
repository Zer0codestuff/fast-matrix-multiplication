# A three-phase cubic cascade in the odd source

Choose 1≤u≤ℓ≤k≤d−4 and nested lower-label sets S2⊆S1⊆S0 of the respective sizes u,ℓ,k, all containing 3. This is a structural rank construction, not a claim that the resulting three-way-truncated formats beat the project closure.

Start from the strong E35 two-X-cut scheme and perform E40's first/second shears. On axis2, copy each C lower row d+h, h∈S2, from C row d, and remove lower columns d+h from retained B rows. The intersection of deleted row/column coordinates is unobservable. Set original B ghost coordinate (d+h,d+j) to zero for different h∈S1,j∈S2, and set (d+j,d+j) to −(B[j,j]+B[j,L]+B[j,X]) in the normalized adapted basis. This is exactly −ell_j, where ell_j=X0(j,j)+X2(j,j), and is independent of the B ghost row. On any off-diagonal entry with incoming j∈S2 the ghost contributions to upper/lower raw rows vanish except at i=j, where they give the adjustment to b_j. Consequently B's off-diagonal colours on those columns are also (a,−a,c,−c). The product identity is preserved: A's complementary columns on the ghost rows are zero, and B retained rows have third-axis deleted columns zero.

The new B incoming edges i→j have zero slots2/7 and B boundary j slots24/25. New C outgoing edges j→i have zero slots1/4 for i∉S0 by the C row copy and star, boundary j slot16, and barred tri(3,0,2) and tri(3,h,2) for h∈S2∖{3} by the fresh gamma anchor. Thus u(4d−2k+2) raw zeros beyond the elementary two-shear palette, of which u−1 overlap D's E38 site edge(0,h),slot7 (h∈S2∖{3}). Earlier A physical fills preserve the already-counted opposite-colour/diagonal conditions. B has ℓu physical coordinates fixed in the cross-ghost block, so choose an independent subset of E40's B pivot rows (rank remains full on the free columns); this costs ℓu products versus E40. C also admits an upper-only physical fill u(d−1), by the same P-chart as B's E38 A fill. Use anchor L instead of 0; synthetic cubes (L,h,D), real cubes (L,h,j) except j=L uses (2,h,L), protected row3 omissions (3,0),(3,2), and free-gamma cube (0,2,L). All C pivots miss the S0 pure-triangle supports, and are disjoint from E40's A and B pivots (where vertex0 or1 appears, orientations are opposite). C's analogue of the weighted extra t0 drop overlaps E39's earlier A-col zero, so it is not counted.

## Three exact per-orientation drops

Fully selected triples in S2 have balanced A, B and C colours. For one cyclic orientation of such a triple:

1. Apply E38's A substitution, pivoting on the unbarred cube. Edge corrections can be shared across triangles because they only alter A.
2. Apply E41's B substitution on the remaining pure terms, pivoting on the barred cube. The pre-substitution pure A⊗C relation has coefficients q=−1 on the two cubes and +1 on the six triangles. Its restriction stays zero after the A substitution because q²=1 and the unweighted sum of the eight C vectors is zero in balanced coordinates.
3. For each of the three cyclic placements let P_i be A0+A2 on arc e_i and Q_i be B0+B2 on arc e_i, with indices mod 3. After the first two substitutions the six surviving A,B pairs (unbarred, barred) are:
       A_unbar_i=P_(i+1),           B_unbar_i=−Q_(i+1)−Q_(i+2),
       A_bar_i=P_i+P_(i+2),         B_bar_i=−Q_i.
   The signed difference of barred and unbarred pair sums is exactly zero by reindexing. Hence one more C pivot. All supports in steps 2/3 are pure triangle tags, so different triples never interfere. There are two orientations.

Thus subtract 2 C(u,3) more than in E41, on top of E43's other terms. In total the E41 double-axis bound decreases by
    u(5d−2k−ℓ)+1+2 C(u,3)
at the format (2d−k,2d−ℓ,2d+1−u). (The +1 is from explicitly including 3 in S2.)

## Physical verification and limits

E43_odd_triple_axis_ABC_fill.py and E43_odd_triple_axis_cubic_replay.py give d=16 k=ℓ=u=3 rank 13,943 in format 29×29×30, full exact 636,552,900 Brent coefficients zero and three block trials; SHA be6bd345eb0f6f4070fea03e97128ce0276efdd01faec4c0e309eb2915affeeb. The three phases each remove two terms from the rank 13,949 physical source; expanded pair checks 4,680/656/72. This concrete geometry is dominated by other scoped recipes. Cap128 E43 comparison in compare_E43_three_phase_expanded_closure.py.

## Unbalanced residual identities (separate)

The E38 pair identity on unrestricted C has residual Σ over consecutive arcs e→f of
    −(B0+B2)(e)(C0+C1)(f) + (B1+B3)(e)(C2+C3)(f).
Rank 6 on each oriented pair packet, three disjoint arc blocks of rank2. Pivoting cyclically invariant A cube0 makes its product with the residual aggregate on m real labels a single rectangular trace M_(r,m,2m) plus at most 2(m+r)(m−1) local products, r the number of unbalanced columns C. This follows by partitioning the three edge placements of the A cycle sum: one uses the unused directed edge and yields trace, the other two use a repeated directed edge and sum out the free vertex. For a third-phase C cube pivot after E38 and E41, there is an analogous **one-colour** residual with fixed Bsum=B0+B1+B2+B3 on the following edge. E42_third_mode_residue_search.py establishes a cyclic C cube pivot where this residual is the rank1 pair (A0+A2) times Bsum per consecutive block. This residue needs no balancing if corrected nonlocally by one ordinary trace plus 2m(m−1) repeated-edge products. The retained B upper coordinates in a two-axis scheme make Bsum genuinely variable; completing only B ghost rows cannot remove it. Numeric comparisons here are palette bounds, not replacements of the better general E33 nonlocal trace algorithm.
