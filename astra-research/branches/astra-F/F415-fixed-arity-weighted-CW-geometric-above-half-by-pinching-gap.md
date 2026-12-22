# F415 — Fixed-arity weighted CW with a geometric border gap above half the generator count

For the fixed arity \(m=128\), every sufficiently large integer generator width w, and any fixed prime p, there exists a symmetric-block weighted CW tensor with **integer weights**, all physical mode dimensions \(w+2\), concise geometrically in characteristic zero and in characteristic p, such that
\[
 \underline R_{\overline{\mathbb F}_p}=w+2,\qquad
 \underline R_{\mathbb C}\ge 64w+2+\left\lceil\frac{64w}{257}\right\rceil .
\]
The p-rank is also exact for the base-field split model, and the same reduction can be imposed at any prescribed finite list of primes. The integer weights need not be bounded as w grows and this is **not** a literal 0/1 family. The construction exceeds \(m/2\) by a positive constant in geometric characteristic contrast at a fixed even arity, unlike the physical-cut-tight ratio m/2 from F392. It proves neither an MM claim nor a statement about powers. It is an existence theorem: it imports the standard existence of constant-degree unitary expanders, not an efficient deterministic procedure for finding the resulting large integer instances.

The main step is an all-complex obstruction, not the formally real anisotropy of F412: a pair of finite symplectic decompositions induces an actual Hilbert–Schmidt expansion gap on traceless operators, which forces a linear deficit in every common isotropic plane.

## 1. Two Hermitian symplectic decompositions with a uniform pinching gap

Use [Hastings, Random Unitaries Give Quantum Expanders, equation (3) and following main statement](https://arxiv.org/abs/0706.0556). In every sufficiently large w there exist four unitaries (including their inverse choices) whose conjugation average has Hilbert–Schmidt operator norm ≤\(7/8\) on traceless w-square matrices: the Hermitian degree-four asymptotic bound is \(\sqrt3/2<7/8\). Only this existence and strict absolute spectral gap are imported.

On the symplectic Hermitian space of dimension \(2w\) with real standard skew-unitary \(J_0=\begin{psmallmatrix}0&I\\-I&0\end{psmallmatrix}\), replace U by \(\operatorname{diag}(U,\overline U)\), a symplectic unitary. Let \(P=\operatorname{diag}(iI,-iI)\). First average conjugation by I and P, killing both offdiagonal blocks. Then apply the doubled four-unitary average to the diagonal blocks. Finally average conjugation by I and \(J_0\), swapping the two diagonal blocks. On globally traceless matrices the scalar parts of the two diagonal blocks have opposite signs and vanish at this last step; the traceless parts have already contracted by at least 7/8, and the Hilbert–Schmidt norm of the average cannot increase. Thus the product of those three channels is a uniform list of 16 symplectic unitary conjugations whose traceless norm is ≤7/8. The average of their inverses has the same norm since it is the Hilbert–Schmidt adjoint.

Take \(G=\mathbb F_2^6\), \(b=64\). At the 16 slots \(C=\{x_1=x_2=0\}\) put those sixteen unitaries in a fixed order. At the other 48 slots put \(U_x=\sigma(x)I\) with
\[
                  \sigma(x)=(-1)^{x_1x_3+x_2x_4+x_5x_6}.
\]
Let \(H\) be the real normalized Walsh matrix on G tensored with \(I_{2w}\), \(D=\operatorname{diag}(U_x)\), and \(U_*=H D H\). These are symplectic unitaries on \(\mathbb C^{128w}\) for the direct sum \(J=I_b\otimes J_0\). Let \(P_i\) project to the b coordinate sites and \(Q_j=U_*P_jU_*^\dagger\) be their conjugates. All are Hermitian orthogonal projections and selfadjoint for the complex **bilinear** alternating J. Let \(E_P,E_Q\) be the Hilbert–Schmidt orthogonal projections (pinchings) to the block-diagonal commutants of these respective decompositions.

Under conjugating a block-diagonal matrix by H, it becomes block-circulant with entries \(Y_h\) at difference \(h=x+y\) (the group is over F2). Its Hilbert–Schmidt norm square is \(b\sum_h\|Y_h\|_F^2\) and its trace is \(b\,\operatorname{tr}Y_0\). After D-conjugation, orthogonal projection back to block-circulant averages each orbit, so the compression from the P commutant into the Q commutant acts at h by
\[
                        K_h(Y)=b^{-1}\sum_x U_x^\dagger Y U_{x+h}.
\]
On traceless Y₀ the zero shift has norm ≤\(48/64+(16/64)(7/8)=31/32\). For any h≠0, the product \(\sigma(x)\sigma(x+h)\) is a nonconstant affine character in x because the polar pairing of the displayed quadratic is nondegenerate. There are 32 signs of each kind among all x. For x in neither \(C\) nor \(C+h\), the maps are exactly \(\pm I\) on the operator Y. If h∈C then the removed set is C of size 16, so at least 16 of each sign remain. If h∉C, that character is nonconstant on C: the polar perpendicular \(C^\perp=\operatorname{span}(e_3,e_4)\subset C\). Each removed coset then contains equally many of the two signs, again leaving 16 of each. Cancel 32 summands pairwise and bound the rest by unitary invariance, giving \(\|K_h\|\le1/2\). Hence on the traceless matrix space \(\|E_Q E_P\|\le \rho=31/32\). No strong freeness theorem for two random pinching algebras is needed.

For orthogonal projections E,F on a Hilbert space, \(\|E+F\|\le1+\|EF\|\) when both are nonzero: realize the norm via the product of the concatenation of the inclusions of their ranges and its adjoint, whose other ordered product is the two-by-two block operator with identity diagonal and offdiagonal block equal to the overlap map of norm \(\|EF\|\). Thus the averaged pinching \((E_P+E_Q)/2\) has traceless norm at most \((1+\rho)/2\).

## 2. A complex common isotropic plane has linear deficit

Let \(L\subset\mathbb C^N\), \(N=128w\), be common isotropic for \(J,J P_i,J Q_j\) in the bilinear convention. Let \(\ell=\dim L=N/2-\delta\) and R its Hermitian orthogonal projector. The J-perpendicular of L is the Hermitian perpendicular of the antiunitary image \(\mathsf K L\), where \(\mathsf K x=J\bar x\) up to harmless overall sign. Isotropy of L makes \(L\) Hermitian-orthogonal to \(\mathsf K L\). Thus
\[
       L^{\perp_J}=L\oplus E,\qquad
       E=(L\oplus\mathsf K L)^{\perp_H}, \quad \dim E=2\delta.
\]
For each of our projectors B (in either family), \(B L\subset L^{\perp_J}\), so \((I-R)BR=E_BBR\) with \(E_B\) the Hermitian projector onto this **same** E. Since B and R are Hermitian,
\(\|[R,B]\|_F^2=2\|E_BBR\|_F^2\). For a whole orthogonal projection family,
\[
 \sum_B \|E_BBR\|_F^2
   = \sum_B\operatorname{tr}(E_BBRBE_B)
   \le \sum_B\operatorname{tr}(E_BBE_B)=2\delta
\]
using \(0\le R\le I\), \(B^2=B\) and \(\sum B=I\). Each family's total commutator energy is therefore at most \(4\delta\); there is **no factor b** lost in this estimate.

Set \(R_0=R-(\ell/N)I\). The angle bound gives
\[
 \frac{1-\rho}{2}\,\ell(1-\ell/N)
 \ \le\ \langle R_0,(I-(E_P+E_Q)/2)R_0\rangle
 \ =\ \tfrac14\sum_{B\ \text{in both families}}\|[R,B]\|_F^2
 \ \le\ 2\delta .
\]
Here the energy identity is just the orthogonal block decomposition: one family's squared offdiagonal mass is half its summed commutator norm. Since \(\ell\le N/2\), \(1-\ell/N\ge1/2\). With \(1-\rho=1/32\), this gives \(\ell\le256\delta\) and therefore \(\delta\ge N/514=64w/257\). The geometry lower concerns complex subspaces, although a Hermitian metric was used to bound those spaces; no assumption of real or positive tensor coefficients enters.

## 3. Realize arbitrary two such decompositions as the CW normalizing pencil

Take a J-Lagrangian Y invariant under the P family by choosing a Lagrangian in each symplectic P-block. There is a Q-invariant J-Lagrangian X transverse to Y. Choose Darboux coordinate pairs in each symplectic Q-block. Among the two coordinate functionals of each pair, choose one so the selections are independent on Y: any a chosen pairs have joint restriction rank ≥a since their kernel inside Y is isotropic in the complementary symplectic \(2(N/2-a)\)-space. The vector transversal criterion now applies. Brief proof of that criterion: if a proper nonempty subfamily is tight, solve it by induction then quotient its span and apply the rank inequalities to the remaining families; if none is tight, choose a nonzero vector for the first family and quotient that line, which decreases each proper remaining joint rank by at most one. The common kernel of the chosen functionals in the whole space is an X spanned by one coordinate vector per Darboux pair and transverse to Y. It is Q-invariant and Lagrangian also.

Use \(V=X\oplus Y\) and \(J=\begin{psmallmatrix}0&B\\-B^\top&0\end{psmallmatrix}\). The P-projectors preserve Y, and their diagonal actions on \(V/Y=X\) are coordinate projectors \(D_i\) after choosing the X basis by their quotient spaces. Similarly the Q family preserves X, and its actions on \(V/X=Y\) are coordinate projectors \(G_j\) in its own quotient bases. Every quotient site has width w: an invariant Lagrangian splits across the corresponding symplectic blocks, whose internal isotropic dimensions are at most w, and these sum to the full half dimension, hence all attain w.

Selfadjointness forces
\[
   P_i=\begin{pmatrix}D_i&0\\ B^{-1}C_i&B^{-1}D_iB\end{pmatrix},
   \quad
   Q_j=\begin{pmatrix}B^{-\top}G_jB^\top&B^{-\top}C_j'\\0&G_j\end{pmatrix},
\]
where \(C_i,C'_j\) are alternating (for instance \(J(x,P_i x)=J(P_i x,P_i x)=0\)). Idempotence forces \(D_i C_i+C_i D_i=C_i\) and \(G_j C'_j+C'_j G_j=C'_j\), so these only have offdiagonal blocks incident to their indicated site. Their sums are zero because each projection family sums to I. Thus there are symmetric zero-intrasite blocks \(A_X,A_Y\) with \(C_i=D_iA_X-A_XD_i\) and \(C'_j=G_jA_Y-A_YG_j\): for a pair of groups use the first group's incident block, and alternation plus zero sum give its prescribed transpose in the other block. Put \(A=\begin{psmallmatrix}A_X&B\\B^\top&A_Y\end{psmallmatrix}\). By the F411 sign computation its site forms are \(\Omega_{X_i}=-JP_i\) and \(\Omega_{Y_j}=JQ_j\), with J their Y-side sum. So the common isotropic deficit applies to exactly this weighted CW tensor, giving the stated geometric lower. The invertible B cut also implies concision at every site. This is a converse construction from the pencil; we are not asserting that an arbitrary CW normalizing operator is Hermitian.

## 4. Integer weights and selected characteristic drops

For fixed w, the coefficients of a symmetric block-offdiagonal A form affine space over the integers. By the common-isotropic incidence F411, the strict complement of every sufficiently low geometric rank sublevel is Zariski open. The complex construction supplies a point satisfying the above rank lower and the open condition on B. In any fixed congruence class of integer coordinates, the integer lattice is Zariski dense even over C: a nonzero multivariate polynomial cannot vanish on a product of infinite arithmetic progressions, by induction on the number of variables. Choose A in this open set with every cross-site block \(A_{ij}\equiv I_w\pmod p\) (or modulo a squarefree product of any chosen finite primes). Complete the diagonal blocks to \(I_w\) there. This is an all-ones site matrix tensored with \(I_w\), of rank w, while each generator slice injects into a neighboring site. Therefore the exact split/geometric border in that characteristic is w+2 by F383 and concision. The integer construction is existential and need not give inexpensive coefficients or a polynomial-time search.

Matched ingredients: Hastings gives the standard expander, F383/F411 the exact graph-CW transfer, and F392 the balanced physical-cut-tight separation. The new statement is a fixed-arity geometric beyond-half gap, using the explicit two-family realization and signed Walsh filter. No public dissemination.


Local routing replay: python3 f415-replay/verify_symplectic_pinching_toy.py. PASS: all 63 nonzero shifts, exact Gaussian-integer symplectic-unitary and inverse-average checks for 64 slots using a two-dimensional Pauli twirl, all 16 zero-shift matrix units, and 42 whole-Walsh contractions. Computations use Gaussian integer entries of absolute value far below 2^53 until the explicit common normalization, and no spectral sampling supports the general proof. The full uniform dimension range uses the stated primary Hastings theorem.
