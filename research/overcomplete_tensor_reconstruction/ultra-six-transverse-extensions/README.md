# Recovering an overcomplete tensor from three commutator pencils

For the even-dimensional endpoint \(r=3n/2\), use the [separate determinant-factor method](ENDPOINT.md).

Let (nge3), (1le k<n/2), and (r=n+k). Over characteristic zero, a generic (4	imes n	imes n) tensor given by a sum of (r) rank-one terms has rank (r), has a unique minimal decomposition, and can be reconstructed by exact linear algebra followed by one simple-spectrum eigenproblem of size (r). The arithmetic part takes polynomially many field operations. In particular it reaches (r=\lfloor(3n-1)/2\rfloor) with the smallest mode fixed at four.

"Generic" means outside a proper Zariski-closed subset of the input rank-one parameters. The attached tests also verify specific rational tensors. We do not claim a bit-complexity bound for exact algebraic eigenvalues, a numerical stability result, or any improvement of matrix multiplication rank itself.

The commuting-extension method is due to Strassen and Koiran. [Koiran's extension algorithm](https://arxiv.org/abs/2401.01302) uses triples of commutator images whose span has dimension (3k), hence (r\le4n/3), including in its many-matrix theorem. [Koiran's constructive tensor uniqueness theorem](https://arxiv.org/abs/2404.07801) inherits that range with a smallest mode of four. [Kothari, Moitra and Wein](https://arxiv.org/abs/2411.14344) approach (2n) when the smallest mode is larger; the published sufficient bounds in Theorem 2.8 and Appendix B are not four-slice guarantees. The improvement here is to use each **whole commutator pencil**, rather than just its two endpoints. This is a fixed-smallest-mode comparison with those guarantees, not a priority claim against all related tensor-identification work.

## Recover the hidden spaces

Normalize the first invertible slice by right multiplication so it is (I_n); call the other slices (A_1,A_2,A_3). On a generic rank-(r) decomposition all its first-slice coefficients are nonzero. Rescale them to one. Then the slices have the form (A_i=B D_i C), where (BC=I_n) and the (D_i) are diagonal (r\times r) matrices. Choose a basis of (\ker B) and adjoin it to the columns of (C). In this basis the (D_i) are commuting extensions of the form

    E_i = [ A_i  L_i ]
          [ R_i  N_i ].

For any pair, the top-left commutator identity is

    [A_i,A_j] = L_j R_i − L_i R_j.

An observed commutator of rank (2k) has column space (\operatorname{im} L_i+\operatorname{im} L_j) and row space (\operatorname{row} R_i+\operatorname{row} R_j), both direct sums. For fixed (i), take the remaining indices (j,l) and intersect the corresponding column spaces over

    [A_i,A_j+t A_l],   t=0,1,…,k.

Likewise intersect the row spaces. When each observed rank is (2k) and each intersection has dimension (k), the intersections recover (operatorname{im}L_i) and (operatorname{row}R_i) exactly. Also require the three original pair commutators to have rank (2k).

## Exact completion and uniqueness

Choose bases (U_i) for the recovered column spaces and (V_i) for the row spaces, with (U_i) of shape (n\times k) and (V_i) of shape (k\times n). Write (L_i=U_iX_i), (R_i=Y_iV_i), where (X_i,Y_i) are invertible. Express each measured commutator in the unique bases ([U_i,U_j]) and ([V_i;V_j]). The two diagonal blocks must vanish. With the signs given above, the off-diagonal blocks determine (K_{ij}=X_iY_j) and (K_{ji}=X_jY_i); they are invertible. The graph of ordered unequal pairs is bipartite, with the three (X)'s and three (Y)'s as vertices, and is connected. Fix one (X) to (I_k). Walk the graph, solve each edge product by inversion, and check all remaining edges. Any completed solution is unique up to (X_i\mapsto X_iG), (Y_i\mapsto G^{-1}Y_i) with a single (G). A failed edge is a rank obstruction, not a failure of a numerical search.

The upper-right commutation equation is

    [L_i, −L_j] [N_j; N_i] = A_j L_i − A_i L_j.

Its left matrix is injective by the pair rank hypothesis. Thus it either has no solution or uniquely determines those blocks. Check consistency across pairs, and directly check every completed (E_i) commutes. If there is a solution it is unique up to the hidden change of basis (G). If one (E_i) has simple spectrum, its eigenvectors simultaneously diagonalize the entire family. Restrict its rank-one spectral projectors to the upper-left (n\times n) block. Their eigenvalues on each (E_j) give the slice coefficients. Undo the reference normalization to recover the original tensor. The rank-(2k) commutator is independently a lower bound of (n+k) on tensor rank.

There is one point in turning this into uniqueness for *all* decompositions of the generic input, not just decompositions with every reference coefficient nonzero. Suppose another minimal decomposition vanishes on the selected reference at some slot. Move the reference to (z+\epsilon w), with (w) chosen to avoid the finitely many zero forms. Over the Laurent-series field each term now gives the commuting extension described above. At (epsilon=0) the reconstruction uses nonzero fixed minors in all the necessary linear solves. Specialize those minors to the same nonzero values: the computed extension matrices are regular at zero. By uniqueness up to hidden basis, their characteristic polynomials agree with those of the extension from the other decomposition. Some eigenvalue would have a pole (lambda_i/(lambda_z+epsilonlambda_w)) on a slice where that slot is nonzero. A root of a monic polynomial with power-series coefficients cannot have negative valuation. Thus it cannot vanish on the reference. Every candidate decomposition then yields the recovered extension, whose simple eigenbasis gives the same projective terms and weights.

The same regularity gives a negative border-rank test: on a chart where the required commutator ranks are (2k) and the intersection solves have the indicated maximal minors, a failed consistency check cannot lie in the rank-(r) closure. Clear the nonzero minors in the rational computations. Near such a point inside the closure, ranks cannot jump past (2k), and the hidden-space intersections cannot fall below (k), since the corresponding incidence bounds hold on the dense rank-(r) locus. Hence the recovered equations are necessary there too. Commuting but non-diagonalizable output alone does not settle border rank.

## Why the pencil ranks are generic even when (n<3k)

Use the planted model (E_i=S^{-1}D_i S). It is enough to exhibit a nonzero minor for each desired open condition in the diagonal parameters and the similarity matrix; finitely many nonempty open conditions then hold simultaneously. Our individual demonstrations need not use the same diagonal choices.

Choose (r=n+k) distinct rational numbers (t_1,\ldots,t_r). In the diagonal coordinate space choose the (k)-dimensional hidden space (H) of evaluation vectors of polynomials of degree less than (k). Use its orthogonal complement as the visible space. Over the rationals the dot product restricts nondegenerately to both spaces. These rational nonsingular forms remain nonsingular in characteristic-zero extensions. In this fixed decomposition the images of the (L_i)'s are the images of (D_iH) in the quotient by (H). As diagonal matrices are self-adjoint, the row conditions are equivalent to the column conditions under the two fixed nonsingular Gram forms.

For an original pair (i,j), choose the two diagonal masks on disjoint (k)-element coordinate sets. They map (H) onto their respective coordinate subspaces by Vandermonde invertibility. The direct sum of those coordinate subspaces has zero intersection with (H): a polynomial of degree less than (k) supported there would vanish at (r-2k=n-k\ge k+1) distinct points. This verifies the pair condition for this witness.

For a fixed (i) choose a (k)-point mask (D_i), and mod out by (operatorname{im}L_i) as well as by (H). This deletes those (k) coordinates and identifies the quotient with evaluations at the remaining (n) points modulo polynomials of degree less than (k). On those remaining points choose (D_j,D_l) to be multiplication by (t^k,t^{k+1}) respectively. Since (2k<n), the monomials (t^k,\ldots,t^{2k}) stay independent in this quotient. The image of (L_j+sL_l) is the (k)-dimensional pencil in their (k+1)-dimensional span with columns

    e_0+s e_1, e_1+s e_2, …, e_(k−1)+s e_k.

Its normal in this span is (((-s)^k,(-s)^{k-1},\ldots,1)). At (s=0,1,\ldots,k) the normals span the entire dual by a second Vandermonde check, so the intersection is zero after taking the quotient. Before that quotient it is exactly the desired (k)-dimensional space. Each pencil commutator has rank (2k), since its two column spaces and its two row spaces are direct sums. This establishes all the desired nonempty open conditions for each mode label. The first extension's simple spectrum is another nonempty open condition. It follows that generic planted diagonal extensions satisfy every reconstruction hypothesis.

Finally every member of the invertibly normalized generic rank-(r) tensor parameterization comes from the same planted model, by the basis extension at the start. The open conditions are functions of the observed slices and are witnessed by planted examples. They therefore hold on a nonempty open subset of the rank-one parameterization itself. This gives the stated generic four-slice result.

## Exact replay

    python3 -B pencil_examples.py
    python3 -B replay.py

The primary [pencil results](pencil-examples.json) test (n=5,7,8,9,11,13), with (r=7,10,11,13,16,19). For all six, using only the two endpoint commutators overestimates the hidden spaces; intersecting the full pencil recovers them. The program reconstructs the commuting extensions and the rank-one terms and checks **2,036 tensor coefficients** in exact rational arithmetic. The [small examples](results.json) illustrate separately the diagonal-block and cycle checks on a fixed list of commutators. They are not counterexamples to using all linear combinations in classical commutator tests.

All files are local. This is a tensor decomposition result relevant to exact certificates and constrained FMM search; it does not lower a matrix multiplication product count.
