# C1054. Threshold P=m excluded: torsion of the auxiliary complex on the commutator conic

This excludes the entire **threshold-pole case \(P=m\)** for an even-width saturated \(3t\)-term matrix multiplication arc, conditional only on the already proved overlap bounds F825/F826 and their C1048–C1053 reductions (all fields). Equivalently no exact rank \(3t\) triangular perturbation \(X\otimes I_t+\Delta_X\) of the C1048 single-cross type exists. It does **NOT** exclude \(P>m\), so it does not prove full width-eight border rank 25.

By C1052–53 the only remaining exact triangular alternative has two equal extreme blocks \(L,H\), each of width \(t/2\), no neutral directions. Its only nonnative block is H←L. Put \(\mathfrak A=\mathrm{Mat}_2/KI\) after algebraic closure, \(\dim\mathfrak A=3\); normalize \(M_I=I\), \(D_I=I\) in the exact \(3t\)-term factorization, as in C1053. The normalizations preserve the triangular type. Every term crosses: its B coefficient has nonzero L component and its C coefficient has nonzero H component (C1050). Use \(W,B,K,U_X,V_X\) from C1053: \(M_X=W D_X B\), \(D_X=\begin{bmatrix}M_X&U_X\\V_X&S_X\end{bmatrix}\) in \(\operatorname{im}B\oplus K\), \(K=\ker W\) of dimension t. Left and right physical block spaces \(L_{\rm phys},H_{\rm phys}\) have dimension t each.

## 1. One finite failure sheaf of length exactly t

On \(G=\mathrm{Gr}(2,\mathfrak A)=P^2\), let \(\mathcal S\) be the tautological rank-two plane; \(\det\mathcal S^*=O_G(1)\). Form the global bundle complex
\[
  H_{\rm phys}\otimes O_G \xrightarrow{d_1} K\otimes\mathcal S^*
     \xrightarrow{d_2} L_{\rm phys}\otimes O_G(1),
\]
where in a frame \(X,Y\) of \(\mathcal S\), \(d_1=(V_X^H,V_Y^H)^\top\) and \(d_2=(-U_Y^L,U_X^L)\). Invariantly the second map takes wedge with the auxiliary \(U^L\), up to a harmless overall sign. Both maps well-defined modulo I. The wrong L←H diagonal-auxiliary commutation gives a complex. As in C1053, it is exact away from the reduced commutator conic \(\mathcal Q\) of \(\det[X,Y]=0\), and at the generic point of that conic (both full ranks there by C1053 §2). It is therefore exact in codimension ≤1. \(d_1\) is injective as a sheaf (source locally free and generically injective), its image is reflexive, and \(\ker d_2\) is reflexive by the depth lemma for kernel into a torsion-free image. The two coincide globally by their codimension-one equality. The only possible cohomology \(\mathcal F=\operatorname{coker}d_2\) is finite length. In K-theory
\[
 [\mathcal F]=t[O(1)]-t[\mathcal S^*]+t[O]
              =t([O(1)]-2[O]+[O(-1)]),
\]
since \(0\to O(-1)\to\mathfrak A^*\otimes O\to\mathcal S^*\to0\). Its exact length is t.

More importantly \(\mathcal F\) is annihilated by the *reduced* conic ideal: in any local frame \(X,Y\), compose \(d_2\) with \((V_X^L,V_Y^L)^\top\), now taking auxiliary maps on the L input. The result is the physical diagonal commutator on L, up to sign, \( [X,Y]\otimes I_L\), by the LL block of \([D_X,D_Y]=0\) and the upper triangular form of M. Compose with the physical adjugate tensored with \(I_L\), obtaining \(\det[X,Y]\) times identity on the target. Thus multiplication by the local defining quadratic kills the cokernel. Consequently one can compute its length pointwise entirely on the smooth conic, by the transpose of the restricted last map. On local frames the transpose of d₂ stacks \(U_X^{L,T},U_Y^{L,T}\), with sign/order irrelevant.

## 2. At every failure point the torsion Smith factors on the conic are simple

A conic point corresponds to the Borel modulo I of its physical common invariant line. Conjugate so this line is \(e_1\). In the affine Grassmann chart let \(A=E_{11}, B_0=E_{12}, C=E_{21}\) and write the plane as \(\langle A+sC,\ B_0+nC\rangle\). The commutator is \(\begin{bmatrix}-s&1\\-n&s\end{bmatrix}\) and its determinant is \(n-s^2\), including char2. Thus on the conic use parameter s and \(X(s)=A+sC,\ Y(s)=B_0+s^2 C\). Their common invariant line is spanned by \((1,s)\); for the transposed pair its special-line continuation is \((-s,1)\), with eigencharacters \(0,-s\) on X(s),Y(s), respectively.

Let \(w_0\ne0\) lie in the special fiber kernel of the stacked transpose, and suppose it lifts to a kernel \(w(s)\) modulo \(s^2\) on the conic. For the transposed exact matrices, the physical \(L^*\) space is invariant and the cross vanishes; their diagonal lifts give
\[
 D_{X(s)}W^Tw(s)=W^T(X(s)^T\otimes I)w(s),\qquad
 D_{Y(s)}W^Tw(s)=W^T(Y(s)^T\otimes I)w(s)\pmod {s^2}.
\]
Commuting the diagonal matrices and applying \(B^T\) yields \([X(s)^T,Y(s)^T]w(s)=0\). This step only uses \(B^T D_X W^T = M_X^T\), and does not assume the auxiliary conditions also hold after applying another slice to w(s). The commutator has a unit entry on this conic chart, so its kernel is exactly the common physical left eigenline even over \(K[s]/(s^2)\). Therefore \(w(s)=(-s,1)\otimes z(s)\) modulo \(s^2\). The two diagonal equations now say for each i
\[
 (a_i(X(s))-0)(W^Tw(s))_i=0,\qquad
 (a_i(Y(s))+s)(W^Tw(s))_i=0\pmod{s^2}.
\]
At s=0 the support of \(W^T w_0\) lies in the index set \(J(e_1)=\{i:a_i(A)=a_i(B_0)=0\}\). For every i in this set \(a_i(Y(s))+s=s+s^2 a_i(C)\); the linear coefficient is 1 in every characteristic. The second equation forces \((W^T w_0)_i=0\) on that support, contradiction to injectivity of \(W^T\). Thus **no nonzero fiber kernel vector lifts mod \(s^2\)**. Since the stacked transpose has full generic column rank on the conic (C1053), any positive Smith exponent ≥2 in its local DVR would give just such a primitive lift. All its positive exponents are therefore exactly 1. The local length of \(\mathcal F\) is the fiber kernel dimension of the stacked transpose at this point (transpose has the same elementary divisors and \(\mathcal F\) is a conic module). This argument applies at every point by physical conjugation.

## 3. The finite lengths span the active long dual, forcing all short factors rank one

For any line u in the physical two-space, any fiber kernel vector of the stacked transpose lies in the left common eigenline tensored with widths (commute and apply \(B^T\) as above at s=0). Its image under \(W^T\) is supported on the indices \(J(u)\) where normalized \(a_i|_{\mathrm{Borel}(u)}\) equals the **quotient** eigencharacter. For a fixed i this membership is possible for at most one line u and forces \(a_i\) to be rank one in the physical 2×2 sense. Proof in a basis adapted to u: \(a_i(E_{11})=a_i(E_{12})=0\), \(a_i(E_{22})=1\), and the last coefficient is free. This is a rank-one short functional. Write it \(a_i(X)=\beta_i(Xv_i)\) with \(\beta_i(v_i)=1\). The quotient-character restriction on an upper triangular algebra is then equivalent to \(u=\ker\beta_i\), as is seen by testing \(E_{11},E_{12}\). Thus the sets \(J(u)\) are pairwise disjoint and contain only rank-one short terms.

Since \(W^T\) is injective, the fiber failure subspaces of the t-dimensional \(L_{\rm phys}^*\) are a direct sum over their disjoint supports. Section 2 identifies the sum of their dimensions with the total length of \(\mathcal F\), exactly t by §1. They therefore span all of \(L_{\rm phys}^*\). Any term not having a rank-one short factor is absent from every \(J(u)\); its coordinate of \(W^T\) consequently vanishes on all \(L_{\rm phys}^*\), contradicting the fact that its B factor has nonzero L component. Hence **all** terms have rank-one short factors. Splitting the physical short head into its two indices and flattening crosswise (C1053 §3) makes the triangular tensor an invertible width-triangular matrix of size \(4t\); each such rank-one short-factor summand contributes rank at most one. Contradiction.

## Checks / comparator / scope

No invertible auxiliary pivot assumption, no general-position hypothesis at the failure points, and no use of semicontinuity of *ordinary* rank in a singular direction. The finite failure length is computed in the actual bundle complex on the Grassmannian, and the absence of thickening in the conic normal direction uses the physical adjugate, not just set-theoretic support. The tangent calculation uses quotient eigencharacter and has linear coefficient +1 even in char 2. The background commutator and F825/F826 remain essential. This closes only the entire \(P=m\) case; combining F826 \(P\ge m\) now forces **strict \(P>m\)** for a hypothetical saturated even-width arc, not a global new border bound.
