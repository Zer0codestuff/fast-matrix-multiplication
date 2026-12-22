# F377 — Which graph-CW tensors retain the minimum border product count?

Use the **edge-block sum** tensor of F376, not the graph tensor product of pair EPR states. Keep one z corner at each of m vertices. Every edge \(ij\) now carries an invertible q×q pairing \(B_{ij}\), with \(B_{ji}=B_{ij}^\top\); nonedges have zero block. At least one edge is assumed (the edgeless W case has border rank 2 for m≥2). The max physical dimension is \(D=q+2\).

**Canonical unweighted classification, over every field.** Formal split border rank equals \(D\) if and only if all edges lie in one star or one complete graph, with any number of isolated vertices. Otherwise geometric border rank is already at least \(2q+2\), independently of extension. The upper is polynomial over the base field; stars with ≥3 total vertices attain minimal leading power 1 at border cap. We do not settle larger caps outside the classification.

**Weighted refinement.** Stars allow arbitrary invertible edge pairings. A clique with at least three vertices allows border \(D\) exactly when its edge pairings have a common symmetric normalization \(B_{ij}=R_i S R_j^\top\) with every \(R_i\) and \(S=S^\top\) invertible. This condition is already base-field, and equivalent to explicit triple/four-vertex tests below. An edge alone always qualifies. Empty-spectator positions do not affect these tests. No claim about dense MM border/exponent.

### 1. Lower from cross flattenings: every matched quadruple must be complete

For a nontrivial cut \(L|R\), group legs on each side. The flattening contains an independent degree-one block \(B_{L,R}\), with one generator subspace per vertex and the edge matrices as entries. All edges on one side and all z corners enter one degree-two vector on that side tensored with the all-0 word on the other. The two sides' degree-two vectors are each nonzero due to their z corners, and these two off-diagonal entries in the weight \(0/2\) blocks give rank 2 independently of the weight \(1/1\) generator block. Therefore the exact flattening rank is
\[
                        2+\operatorname{rank} B_{L,R}.
\]
In canonical form it is \(2+q\operatorname{rank}(\mathrm{Adj}_{L,R})\), over the native field. If two disjoint edges on four vertices do not induce a full clique, select a cross cut on those vertices with the two edges on its block diagonal and an absent edge in one off-diagonal block. Such a missing edge necessarily pairs endpoints from the two different matching edges, and orienting one edge gives the prescribed cut. The resulting block triangular submatrix has rank \(2q\), even with arbitrary invertible pairings. Alternatively the four contracted matrix determinants of any split rank-D tape satisfy \(\det S_{ab}\det S_{cd}=\det S_{ac}\det S_{bd}=\det S_{ad}\det S_{bc}\); an invertible matching and an incomplete matching also contradict this identity.

If a graph has no matching of size two, its nonempty edge set is a star or triangle: every edge meets a fixed edge, and if both endpoint families occur, their outside vertex must coincide. If it has such a matching with every matched quadruple complete, take the component's K4 and grow it: any vertex adjacent to a member of its clique must be adjacent to every other, by matching that incident edge against edges among the other clique vertices. Any second edge-bearing component also makes a forbidden disjoint matching. This proves necessity and the quantitative bound for all other combinatorial patterns. It is not a classification of the ordinary rank (F376).

### 2. Weighted clique compatibility, sufficient and necessary

For a clique with at least four vertices, on every four distinct indices \(i,k,j,\ell\), exact border \(D\) requires
\[
             B_{ij} B_{kj}^{-1} B_{k\ell}=B_{i\ell}.
\]
This follows already from cut flattenings: the 2×2 block cross submatrix on those vertices must have rank at most q, its nonzero middle pairing is invertible, and the block Schur complement must vanish. If all these equalities hold, fix a reference vertex r and for \(i,j\ne r\) distinct set \(C_{ij}=B_{ir}^{-1}B_{ij}B_{rj}^{-1}\). The test with \(\ell=r\) makes \(C_{ij}\) independent of i for each j. Since \(C_{ji}=C_{ij}^\top\) and there are at least three vertices other than r, all these matrices are one nonsingular symmetric \(S\). Put \(R_i=B_{ir}\) for \(i\ne r\), \(R_r=S^{-1}\). Then \(B_{ij}=R_i S R_j^\top\) for every edge. No extraction of a matrix square root or field extension is hidden.

With three vertices, normalize \(B_{12}=B_{13}=I\) by independent base-field leg changes; then the remaining pairing is \(S'=B_{12}^{-\top}B_{23}B_{13}^{-1}\) in these normalized coordinates (right side uses pre-normalization matrices). Contract all other modes on 0. The mode-1 unit slice is the invertible block matrix \(H\) with generator block \(S'\) and 0/z exchanged. In any split rank-D degeneration near this target, right normalization by the unit slice makes all the other slices commute, because they share the exact D one-dimensional projectors. For normalized generator slices \(A_i=M_i H^{-1}\) at the target, \(A_i A_j=(S'^{-1})_{ij} E_{0z}\); their commutation forces \(S'\) symmetric. Conversely given symmetry the same common-pairing normalization follows directly (or use \(R_1=I,R_2=R_3=S'\) and \(S=S'^{-1}\) after normalizing the first two edges). This proof remains valid in characteristic two. Failure of either clique test obstructs even geometric border \(D\).

### 3. Base-field constructions, and a broader completion upper

**Star with spectators.** Put center factors \(Z_c\), \(X_{i,c}\) for each i, and \(X_{0,c}\) beside one, q, and one constant/derivative products respectively. For the \(X_i\) product the leaf factors \(0+tX_i\) apply on actual neighbors only; \(X_{0,c}\) uses \(0+tZ\) on *all* other legs (including isolated vertices). Subtract each baseline pure 0 into the **same** product with center factor \(t Z_c-X_{0,c}-\sum_iX_{i,c}\) and all-0 elsewhere. The resulting D polynomial products have leading \(t T_{\mathrm{star},q}\). Any invertible weights are absorbed by independent leaf-coordinate changes before the construction. For m≥3 the ordinary rank F376 is >D, except a pure edge with no other legs at m=2; thus no order 0 at cap D. This uses exactly the base field in every characteristic.

**Clique with spectators.** Compatible weights reduce to a common symmetric form S. A diagonal nondegenerate form \(\operatorname{diag}(b_i)\) is realized by the weighted classical identity
\[
 t\sum_i b_i\,\bigotimes_{\rm clique}(0+t X_i)\otimes 0_{\rm iso}
 -\bigotimes_{\rm clique}(0+t^2\sum_i b_i X_i)\otimes 0_{\rm iso}
 +(1-t\sum_i b_i)\bigotimes_{\rm all}(0+t^3 Z),
\]
whose leading is \(t^3 T_{G,S}\), as direct expansion shows. Nonalternating symmetric forms diagonalize even in char two: when an alternating complement remains after splitting nonisotropic lines, take the already split line w with self-pairing a nonzero, and a hyperbolic plane e,f with pairing a; \(w+e,w+f,w+e+f\) split it as three orthogonal self-pairings a. For an alternating S in char two, q is even, and circuit points \(0,e_1,\ldots,e_q,\mathbf1\) with all weights one have nonsingular alternating moment \(I+J\), congruent to S over the base field. At the clique legs use generator profiles \(t p_s\) and at *every* leg the same socle representative supported at one node with weighted value 1 and scale \(t^2\); at isolates omit the generators. Constant/linear sums vanish, giving a leading-two tape. This proves base-field sufficiency even for the finite fields where F363's canonical leading-two route need not exist.

More generally if a canonical unweighted G admits a symmetric diagonal completion \(M\) of its adjacency matrix of rank r, then \(T_{G,q}\) has border rank at most \(qr+2\), over the field of that completion (r=0 is W). Factor \(M=F^\top S F\) on its rank-r quotient using an invertible symmetric S. Build a \(qr+2\) circuit with pair moment \(S\otimes I_q\) by either diagonal weighted construction or the alternating one. Project the first-order generator component in leg i onto the \(q\) generator variables via the i-th column of F tensored with identity. Every pair moment becomes \(M_{ij}I_q\), and the free diagonal entries do not occur because each slot appears in only one leg of a pair. This supplies a general bracket
\[
  2+q\max_{L|R}\operatorname{rank}(\mathrm{Adj}_{L,R})
    \ \le\ \underline R(T_{G,q})
    \ \le\ 2+q\min_{\rm diagonal\ choices}\operatorname{rank}M.
\]
It does not equate the two matrix statistics, nor assert that nonminimal cap tensors must come from diagonal completions. Some graphs may have a gap between them.

### Verification and source fit

Run python3 f377-replay/verify_multiway_CW_graph_min_border_classifier.py: all 33,867 labeled graphs through six vertices tested for the matching equivalence, 2,550 exact weighted triangle commutator cases over four prime fields, and 47,028 exact coefficient checks for the star and diagonal clique polynomial tapes. The published trilinear commutativity criterion is classical Strassen, and [Brand et al. 2026 Appendix C](https://arxiv.org/html/2602.11975v1#A3) already has the unweighted full clique border bound. The matching equivalence, base-field star construction, and weighted classification are scoped to this *edge-block sum with z corners*; the standard graph product tensors are different. Bounded prior check, no publication.
