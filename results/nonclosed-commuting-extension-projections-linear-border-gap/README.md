# Commuting-extension projection is nonclosed throughout a broad overcomplete range

**Theorem, 28 December 2026.** This resolves the nonclosedness direction of the projection question in Ganesh–Koiran–Oliveira, arXiv:2608.10179v1, Remark 4.8 and §4.3/Corollary 4.12, for every low-excess pair format n+1 <= r <= (3n-2)/2. It also gives an explicit linear-size gap between border tensor rank and the dimension required by any actual commuting extension, not merely a symmetric or orthogonal extension. All extension lower bounds are over C and allow arbitrary nonsymmetric complex extensions. No ordinary MM exponent or measured hardware claim.

For an n-by-n pair (A,B) let cext(A,B) be the smallest m>=n for which (A,B) is the top-left principal n-by-n compression of a commuting m-by-m pair. Let pi_{m,2,n} denote this projection on the commuting pair variety C(m,2). For any integers k>=1, n>=2k+2, and 1<=b<=min(k,floor((n-2k)/2)), we construct an explicit real symmetric pair such that
    border-rank(I_n,A,B) = n+k,
    cext(A,B) >= n+k+ceil(b/2),
    cext(A,B) <= n+k+b.
There is an affine LINE of tensors (I_n,A,B+epsilon A^2) on each of the b bad blocks (other blocks fixed) of rank <=n+k for all but finitely many complex epsilon, so the specific limit even has error degree <=1 despite possessing no commuting extension of size n+k. In particular pi_{n+k,2,n}(C(n+k,2)) is not closed for every n>=2k+2. With n=4k,b=k, the dimension gap is at least k/2, i.e. every actual extension has dimension >=(11/10) times the border rank. The individual 4-by-4 gadget has border rank 5 and cext exactly 6.

## 1. Two explicit gadgets and an exact degenerating line

Write J=[[0,1],[1,0]], D=diag(0,1). The bad block is the four-dimensional pair, with 2-by-2 block coordinates U,V,
    A_bad=[[J,I_2],[I_2,0]], B_bad=diag(D,D).
Its commutator is C_bad=diag([J,D],0_2), where [J,D]=[[0,1],[-1,0]] is nonsingular. Thus im C_bad=U, and the commutator vanishes on V.

Put B_bad(epsilon)=B_bad+epsilon A_bad^2. The commutator is unchanged. For positive epsilon let t=sqrt(epsilon), and in the original four-dimensional coordinates take x=t^(-1)e_2 and z=t e_1 (the two displayed e_i are in U). The extensions
    A'=[[A_bad,x],[x^T,0]],
    B'=[[B_bad(epsilon),z],[z^T,1+epsilon]]
are real symmetric and commute. Check the three block identities directly:
(i) top-left [A_bad,B_bad]+x z^T-z x^T=0;
(ii) A_bad z-B_bad(epsilon)x=-(1+epsilon)x (V components both t e_1, U components differ by the stated scalar);
(iii) x^T z=z^T x=0, and the bottom-left follows by transpose. Hence they diagonalize simultaneously over R for every positive epsilon. This is a genuine literal extension of size five, although its entries can diverge as epsilon tends to zero.

The good block is the two-dimensional pair A_good=J,B_good=D with full-rank skew commutator [J,D]. It has a real symmetric commuting extension of size 3 using x=e_2,z=e_1 and both scalar lower-right blocks zero: the top-right equation is J e_1-D e_2=0, and the same top-left cancelation holds.

Take the block-diagonal direct sum of b bad blocks and k-b good blocks, and n-(4b+2(k-b)) zero one-dimensional padding coordinates (nonnegative by hypothesis). Let A,B be their direct sums with epsilon=0; to make the approaching family perturb only the bad B blocks as above. Write U for the direct sum of the two-dimensional bad U's and all good coordinates, so dim U=2k. Write U_b for the bad top coordinates and V_b for the bad bottom coordinates, each of dimension 2b, and retain all other coordinates. Then C=[A,B] has rank 2k, its image and row support are exactly U, and its U_b-by-U_b block is the nonsingular direct sum of b copies of [J,D]. The block-diagonal approaching extensions give commuting pairs of size n+k for positive epsilon, with exactly the prescribed top-left coordinates after simultaneously permuting the added coordinates to the end.

## 2. Arbitrary complex extension lower: linear gap, with no symmetry assumption

Suppose an arbitrary commuting pair of size n+h extending (A,B) exists, written
    A'=[[A,X],[Y,alpha]], B'=[[B,Z],[W,beta]],
where X,Z are n-by-h, Y,W h-by-n, and alpha,beta h-by-h. These matrices and their off-diagonal blocks need not be real or symmetric. The top-left condition gives
    C = ZY-XW = [X Z] [-W;Y].
In particular h>=k. Put a=rank[X Z]-2k and a'=rank[-W;Y]-2k. Both are nonnegative, and Sylvester's rank inequality gives
    2k=rank(C) >= (2k+a)+(2k+a')-2h
    a+a' <= 2(h-k).
Since im C=U lies in im[X Z], the rank of the column factor projected off U is exactly a. Dually the row-space dimension of the row factor restricted to columns outside U is a'. In particular rank[X_Vb Z_Vb]<=a and rank[Y_Vb;W_Vb]<=a', where row subscripts are used for X,Z and column subscripts for Y,W.

Let D_b be the direct sum of b copies of D, acting on V_b. The top-right commutation condition is
    A Z+X beta-B X-Z alpha=0.
Take its V_b rows. The A block from U_b to V_b is I_{2b}, the V_b-by-V_b A block is zero, and B has only D_b on those rows. This gives
    Z_Ub = D_b X_Vb - X_Vb beta + Z_Vb alpha .
Its column space lies in the sum of col[X_Vb Z_Vb] and D_b col(X_Vb), so rank Z_Ub<=2a. Independently the bottom-left equation is
    Y B+alpha W-W A-beta Y=0.
Take its V_b columns, using the transposed identity A_Ub,Vb and the same D_b. This gives
    W_Ub = Y_Vb D_b + alpha W_Vb - beta Y_Vb .
Its row space lies in the sum of row[Y_Vb;W_Vb] and row(Y_Vb)D_b, so rank W_Ub<=2a'. No symmetry, positivity or complex orthogonal gauge is invoked.

The U_b-by-U_b block of the original commutator is invertible of order 2b. Its factorization as Z_Ub Y_Ub-X_Ub W_Ub yields
    2b <= rank Z_Ub + rank W_Ub <= 2(a+a') <= 4(h-k),
hence h>=k+ceil(b/2). In the saturated h=k case this is particularly transparent: both V_b factor projections are zero, so Z_Ub and W_Ub vanish, contradicting the nonzero C block. The conclusion excludes all complex commuting extensions of size n+k, not only symmetric extensions.

## 3. Existence upper at size n+k+b

For any square pair (M,N) where N=UV has rank at most j, with U n-by-j and V j-by-n (zero padding allowed), one has a commuting extension of size n+j:
    M' = [[M,-M U],[-V M,V M U]],
    N' = [U;I_j] [V,I_j].
Indeed M'[U;I_j]=0 and [V,I_j] M'=0, so both products are zero. This uses arbitrary matrices, not positivity. For the individual bad block B_bad=diag(D,D) has rank2, so cext<=4+2=6, and the lower above gives equality. Every good block has the earlier size3 extension. Their direct sum with padding has size n+(2b+(k-b))=n+k+b, as claimed. This upper does not assert that the lower is attained on multiple bad blocks.

## 4. Border rank and failure of closedness

For positive epsilon the literal symmetric commuting extension of size n+k simultaneously orthogonally diagonalizes over R (pairwise commuting real symmetric matrices). Its tensor with slices I_{n+k},A',B' has exact rank n+k by the resulting diagonal decomposition. Compression on both matrix modes gives a rank <=n+k decomposition of the tensor with the approaching slices (I_n,A,B(epsilon)). Taking epsilon to zero proves border rank <=n+k. Conversely Strassen's commutator rank inequality gives border rank(I_n,A,B)>=n+rank([A,B])/2=n+k. For clarity that inequality follows from the rank factorization of the top-left block of a commuting extension on each rank-r approximant with invertible first slice, then passes to the limit by closed matrix-rank conditions; existence of a size-r commuting diagonalizable extension for a rank-r tensor with normalized invertible first slice and nonzero first slice coefficients in its summands is the Koiran construction, also used in GKO Theorem 4.7. One can perturb the first slice coefficients of the approximation to be nonzero before normalization, without changing its limit. Thus no unproved assertion about closure of the projection is used for the lower.

The family of compressed pairs lies in pi_{n+k,2,n}(C(n+k,2)) for every positive epsilon, but its limit does not, by Section 2. Hence this projected variety is not closed, either in the ordinary complex topology or Zariski topology. This is an explicit counterexample for every n>=2k+2, and a linear quantitative gap on a concrete infinite family. It does NOT characterize the remaining near-generic and larger excess ranges n<2k+2.

The tensor curve is affine-linear in epsilon. The rank<=n+k locus is constructible over C as the image of the polynomial parameterization by n+k rank-one summands. Its inverse image under this affine line is constructible in C. Since it contains infinitely many positive epsilon, it is cofinite (nonempty one-dimensional constructible subsets of the affine line have finite complement). Since the initial border rank is n+k, this is a genuine error-degree <=1 curve in GKO's definition, even though no size-(n+k) exact commuting extension exists. The sufficient commuting-extension assumption in their Theorem 4.11 cannot be made automatic via closedness in this range.

## 5. Direct primary prior gate, exact evidence, and scope

* Ganesh–Koiran–Oliveira arXiv:2608.10179v1, https://arxiv.org/html/2608.10179v1 , Remark 4.8, Corollaries 4.9 and 4.12, §4.3: explicitly characterize border rank for three slices by the CLOSURE of the commuting-extension projection, and inquire for which n,r that projection is closed. Their Theorem 4.11 assumes an ACTUAL commuting extension for polynomial degree/order. Our counterexample targets precisely this distinction and gives a linear size gap. No claim to resolve arbitrary 3-slice debordering affirmatively.
* Koiran 2024, https://arxiv.org/abs/2401.01302 , uniqueness/algorithms for commuting extensions of three or more matrices under additional rank/genericity hypotheses. Koiran 2025, https://arxiv.org/abs/2404.07801 , overcomplete tensor decomposition and extension representation. Strassen/Koiran commutator rank inequality is credited and is only the starting lower mk; this proof's additional inequality uses both off-support block equations and Sylvester on the two ranks.
* Degani–Schiff–Tannor 2005, https://arxiv.org/abs/math/0408076 , and author's examples https://u.math.biu.ac.il/~schiff/allm.html , discuss pairs with rank-two commutator that need larger symmetric commuting extensions and related cubature obstructions. In particular a rank-two commutator alone need not suffice for symmetric extension. The present distinction is an explicit FAMILY in the projection with limit outside it, lower against ALL complex commuting extensions, an exact border-rank determination of the limiting normalized tensor, and quantitative linear gap over arbitrary low-excess dimensions. Do not claim novelty merely for a counterexample to commutator-rank sufficiency.
* Recent direct searches covered arXiv, GitHub, 2025–26 preprints, historical commuting extension literature, and Ganz hexagon:2612.05056v1 (https://hexagonmath.org/pdf/2612.05056v1 , smoothability and equations for general finite algebras). No equal-scope explicit nonclosed family and quantitative arbitrary-complex extension gap was identified. Priority search is bounded, not an absolute guarantee.

Exact Python fixture checks literal commuting TRUE for the bad family at rational squares, good blocks, equality of top-left blocks, correct commutator rank and off-support block identities across the full parameter range tested, and the universal extension upper with rank-two factorizations. Integer ceiling arithmetic verifies the quantitative lower ledger. The mathematical rank argument is the lower-bound proof; no numerical impossibility search is advertised. The proof and finite exact fixture were independently reviewed and replayed byte for byte.
