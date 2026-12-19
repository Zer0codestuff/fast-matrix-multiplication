# Exact recovery at rank 3n/2

For even (n=2k\ge4), the generic rank-(3k) tensor of format (4\times n\times n) can be reconstructed from four slices. The method below uses polynomial factorization in three variables, exact linear algebra, and eigenproblems of size (3k). It returns the unique minimal decomposition generically for (n\ge6). For (n=4) it returns both generic decompositions: their number was previously proved by [Chiantini and Ottaviani](https://arxiv.org/abs/1103.2696). It asks for no eigenvalues of the intermediate commutator pencils. At the endpoint the [pencil intersection method](README.md) with full-rank commutators does not recover the spaces, since those commutators already have full dimension.

“Generic rank-(3k)” refers to generic input among sums of (3k) terms, not to the generic rank of an unrestricted ambient tensor. Arithmetic is over the algebraic closure of a characteristic-zero field. The local code verifies a supplied factorization on exact rational fixtures; it does not implement a general multivariate factorizer. The full method can use a standard absolute factorization step, but no claim about exact eigenvalue bit complexity is made.

## The determinant has two factors

Use normalized nonidentity slices (A_1,A_2,A_3) and a commuting extension (E_i) with off-diagonal blocks (L_i,R_i), as in [the main proof](README.md). Put (C_{ij}=[A_i,A_j]). Form the ternary determinant

    F(w) = det(w12 C12 + w13 C13 + w23 C23).

For (w=x\wedge y), the matrix inside is the commutator of the two slice combinations. Since (n=2k),

    F(x wedge y) = det[L_x,L_y] · det[R_x;R_y].

The signs cancel: the inner block exchange is (left(\begin{smallmatrix}0&-I\\I&0\end{smallmatrix}\right)) of determinant one. Each factor is homogeneous of degree (k) in (w). For example, choose the ambient basis so (L_1=(I,0)^T, L_2=(0,I)^T, L_3=(P,Q)^T). The left polynomial is a nonzero constant times

    det(w12 I + w13 Q − w23 P).

To check it, on (w_{12}\ne0) choose (x=(1,0,-w_{23}/w_{12})) and (y=(0,w_{12},w_{13})), then use the determinant identity for a rank-(k) update of (operatorname{diag}(I,w_{12}I)). The right factor is the same construction on the transposed block family. Every nonzero (w) in three variables arises as (x\wedge y). Denote the two factors by (F_L,F_R).

## Recover each hidden space by reduction of cofactors

Factor (F) over the algebraic closure. Generically (F_L,F_R) are irreducible and distinct; the only ordering choice is a global swap. For fixed (i), let (j,l) be the other two labels and restrict the factors to the projective line of (e_i\wedge(e_j+t e_l)). Write the affine polynomials (f_L(t),f_R(t)); each has degree (k), simple roots, and no roots in common.

At a root of (f_L), ([R_i;R_j+tR_l]) is invertible, so the column space of (C_i(t)=[A_i,A_j+tA_l]) is exactly (operatorname{im}[L_i,L_j+tL_l]). Its rank is (n-1), since a matrix pencil of rank at most (n-2) has all cofactors zero and cannot have a simple determinant root. The intersection of these (k) column spaces is exactly (operatorname{im} L_i): quotient by (operatorname{im} L_i), and the (k) left null lines of the resulting square pencil with simple finite eigenvalues span the dual of the quotient. On the other roots, the same argument gives the row space of (R_i).

There is no need to evaluate the roots. For a rank-((n-1)) matrix (W), (ker(operatorname{adj} W)=operatorname{im}W). Reduce each entry of (operatorname{adj}(C_i(t))) modulo (f_L(t)). Stack the coefficient rows and take their common kernel, obtaining the intersection in one exact linear solve: a polynomial of degree less than (k) vanishes at all (k) distinct roots only if it is zero. Transpose the construction and use (f_R) for the row space. Try both global assignments. Then use the off-diagonal block consistency and upper-right linear equations of the main proof. An extension passes only if every completed block commutes. A simple spectrum gives its minimal rank-(3k) decomposition. A full-size (2k) commutator proves the matching lower bound.

## Why the hypotheses are generic

For a planted diagonal family in dimension (3k), split its coordinate positions into three groups of size (k). Let the hidden column frame be ((I,U,V)^T) with (U,V) invertible. Let its complementary visible space be the kernel of an independently chosen (k\times3k) row frame (T), requiring only perfect pairing between the two frames. The left determinant polynomial depends on the hidden column space alone up to a nonzero scalar; the right polynomial depends on the row frame alone up to scale, by applying the same quotient construction in the dual. Choose (D_1,D_2) as coordinate masks on groups two and three. If (D_3) is zero on group one, the normalized (P,Q) above are freely chosen independent diagonalizable matrices: (P=U^{-1} D_{3,2} U, Q=V^{-1} D_{3,3} V). To witness irreducibility, take (P) diagonal with distinct (a_i), (Q) a cyclic permutation with simple spectrum. The factor is (prod_i(w_{12}-a_i w_{23})\pm w_{13}^k), irreducible by Eisenstein at (w_{12}-a_1w_{23}) as a polynomial in (w_{13}). Reducibility of homogeneous polynomials of fixed degree is a closed condition. The dual proof gives a nonempty open irreducibility condition for the other factor.

For simple disjoint roots along a selected pencil, use the same (D_1,D_2) masks and let (D_3) have distinct values (a_i) on group one and distinct values (b_i) on group three with all (b_j-a_i) nonzero and pairwise distinct; take (U,V=I) for the column frame. Take the third block of the transposed row frame to be a fixed-point-free permutation, with its other two blocks identity. Perfect pairing holds because (2I) plus the permutation is invertible. The two determinant polynomials on the line (e_1\wedge(e_2+t e_3)) then have root sets (-1/(b_i-a_i)) and (-1/(b_{pi(i)}-a_i)), both simple and disjoint. This works for (k\ge2). Permuting the measured slices witnesses the other two lines. All desired pencil properties and distinctness are therefore nonempty open conditions. Combining them with irreducibility, original commutator ranks (2k), and simple extension spectrum uses irreducibility of the planted parameter space. The rational normalized tensor parameterization comes from that space as in the main proof.

## Which global swap survives?

For (n=4), Chiantini and Ottaviani's two-decomposition theorem, together with the preceding exhaustive two-assignment recovery, shows both generic assignments succeed. The exact four-by-four fixture confirms both extensions have simple spectrum. Its two absolute determinant factors are nondegenerate conics.

For (n=6,8), the saved exact fixtures show the wrong assignment fails an invertible-block cycle check. This propagates to all (k\ge3). Use the (k=3) failure as a direct-sum block, and add blocks of sizes (k=2,3) as necessary; (k=4) uses the separate exact fixture. A generic independently chosen change of the three slice coordinates in each additional block keeps its pencil roots simple and avoids the finitely many roots already present in all three lines. This is possible because the induced projective action on commutator coordinates is transitive, so evaluation of a nonzero determinant at any prescribed projective point is not identically zero under that action. The overall determinant factors of the planted left and right frames are the corresponding products. On each relevant root, one block loses rank one and all the other blocks have full rank. Therefore each wrong-space recovery is the direct sum of its wrong-space recoveries within the blocks. Compute the edge blocks in concatenated bases. All are block diagonal, so a failed edge cycle in the original (k=3) block remains a failure after padding. The consistency calculation is rational in the planted parameters on this simple-pencil chart. Failure at the padded point witnesses generic failure, even though its global ternary determinant factors are reducible before moving to generic parameters.

To cover decompositions with a zero coefficient on the initial reference, choose another generic reference for the comparison. The determinant chart conditions and the rejection of the wrong branch are open and hold at the original reference of a generic input. Their intersection with the reference choices avoiding all zero forms of any two proposed decompositions is nonempty. The same exhaustion then compares those decompositions in the new chart. At (n=4) one can choose a reference simultaneously good for any proposed third decomposition and the other two. Thus the restrictions of the normalization do not introduce a loophole in either count.

## Exact replay

    python3 -B boundary.py

[Endpoint examples](endpoint-examples.json) give (n=4,6,8,10), ranks (6,9,12,15). The code first verifies the determinant identity on a full interpolation grid (which determines the homogeneous polynomial), checks all pencil roots are simple and disjoint by exact polynomial gcds, reconstructs the hidden spaces via adjugate remainders, and checks all 864 tensor coefficients of the reconstructed decompositions. At (n=4) the alternate extension's rational characteristic polynomial is squarefree; at (n=6,8,10) the wrong cycles have exact unequal entries.

This reaches the exact (3n/2) endpoint at four slices. It is not a new scalar-product count for matrix multiplication.
