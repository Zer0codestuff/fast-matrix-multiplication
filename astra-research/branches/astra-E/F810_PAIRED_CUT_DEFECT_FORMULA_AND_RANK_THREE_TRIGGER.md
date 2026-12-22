# F810. Rank-three overlap is enough; general defect formula for paired cuts

Private extension and strengthening of F809. At width t under the hypothetical geometric border budget 3t, two B-term cuts and two strictly disjoint C-term cuts already contradict the budget if their genuine limiting physical-block partial-transpose matrix M has rank at least 3. Full invertibility of the residual Koszul operator is NOT required. This is equivalent to the projected Koszul operator having rank > 6t−8 at some center. It does not show existence of such term limits in every approximating arc.

## 1. Exact nullity formula, any equal cut dimension k

Use F808 with two arbitrary k-planes, so A,B,C,D are k-by-k matrices and M=[A C; B D] is 2k-by-2k. At invertible center alpha put D_alpha=alpha^T ⊗ I_k and M_alpha=D_alpha M. The uncut projected Koszul operator is invertible, of size 6t. The doubly cut projected operator has size 6t−3k. Its nullity equals that of the 3k-by-3k intersection matrix K_alpha built from the same L(S_ij alpha) blocks, by the inverse-image intersection calculation.

Let N_R=ker M, N_L=ker M^T, both of dimension d. Let X_R and X_L be the respective spans of the two physical projections of these kernel spaces into cut coordinates, of dimensions x_R,x_L. Choose a section G of M from im M to its domain (extend arbitrarily linearly to a 2k-by-2k matrix). Put Y=X_L^⊥, and set

    E_alpha : Y -> k^k/X_R,
    v |-> ptr(G D_alpha^(-1)) v mod X_R.

This is independent of the extension of G, because D_alpha^(-1)(v,0) and D_alpha^(-1)(0,v) both belong to im M precisely when v∈Y. Any two sections differ by a map into N_R, which also disappears modulo X_R. The allowed v-space Y is independent of alpha because its two-by-two action only mixes the two physical projections.

As in F809, the K_alpha equations on (x,y,z) arise from

    M_alpha (x,y) = (v,0),    M_alpha (z,x) = (0,-v).

For a fixed permitted v, the two affine solution sets before identifying the x coordinates have homogeneous directions N_R⊕N_R. Their equality in the repeated x coordinate is soluble iff E_alpha v=0. The fiber dimension of the homogeneous solution set over each soluble v is 2d−x_R, namely the nullity of the difference of the two physical projections from N_R⊕N_R to X_R. Thus exactly

    nullity K_alpha = 2d − x_R + k − x_L − rank(E_alpha).

All operations are over the base field; when searching a center one can extend to its algebraic closure. Since alpha^(-T) ranges over invertible 2-by-2 matrices, the maximum rank of E_alpha equals the generic maximum over all linear combinations of its four blocks. The pencil works in every characteristic. If 2k distinct terms are removed, the criterion for contradicting border 3t is nullity K_alpha < k.

## 2. Two-plane application including rank three with decomposable kernels

Set k=2. At d=0 the rank-four case of F809 gives invertibility. At d=1, x_R,x_L are each 1 or 2. If at least one is 2, the displayed nullity formula immediately gives nullity at most 1 (and exactly zero if both are 2). It remains to take x_R=x_L=1. The source and target of E_alpha are now both lines. Suppose E_alpha were zero for all invertible alpha. Their scalar coefficients would all be zero, by density, so each of the four blocks of G takes Y into X_R. It follows that

    G(k^2⊗Y) ⊂ k^2⊗X_R.

Both spaces in this inclusion have dimension 2; the source is inside im M by the definition of Y, and G is injective there. Hence the image would be all of k^2⊗X_R. But this target contains the nonzero kernel N_R, whereas G(im M) has zero intersection with N_R. This contradiction proves rank(E_alpha)=1 for some invertible center. The exact nullity formula then gives 1.

If d≥2, 2d−x_R≥2 already, so no invertible center gives nullity below 2. Therefore partial-transpose rank at least 3 is the exact criterion for the two-plane cut to furnish rank >6t−8 at an invertible center. A non-invertible center giving this rank would also give it at an invertible center by openness of the rank inequality. For t=8 this is rank at least 41, enough to contradict the post-cut border upper 20 in a length24 arc. No counterexample at higher arc order changes this criterion; it can still preclude its antecedent (F808).
