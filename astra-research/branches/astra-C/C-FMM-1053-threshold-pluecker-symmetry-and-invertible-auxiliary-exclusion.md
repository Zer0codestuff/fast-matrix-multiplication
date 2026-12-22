# C1053. Threshold triangular saturation: unequal extreme blocks and invertible auxiliary pivot excluded

Assume a prospective ordinary rank \(3t\) triangular tensor from C1048, after C1052 removed all neutral widths. Thus the output-only extreme H and input-only extreme L partition the width, with dimensions \(h+l=t\), and the only error block is H←L. Two new obstructions:
1. **\(h=l\)**, by complementary primitive polynomial Plückers. At t=8 this kills extremes (3,5) and (5,3), leaving only (4,4).
2. In the equal split the cross auxiliary pencil described below is **everywhere singular**; a single invertible pivot forces all short factors rank one and hence rank ≥4t by an ordinary four-axis flattening. This is a strict necessary condition, not yet an exclusion of all singular pencils or any \(P>m\) arcs.

## 1. Complement exactness and a determinant prime

Write the actual rank-\(3t\) factorization \(M_X=W D_X B\) with diagonal D. After choosing an invertible short slice avoiding the finitely many short-factor zeros, changing X by physical left multiplication, and multiplying long output by an inverse cross shear, assume \(M_I=I\) and \(D_I=I\). This preserves the single-cross shape; the cross-shear removes only \(\Delta_I\). Then \(WB=I\) and the term space splits as \(\operatorname{im}B\oplus K\), \(K=\ker W\) of dimension t. Write the diagonal lift in compressed blocks
\[
 D_X=\begin{bmatrix} M_X&U_X\\ V_X&S_X\end{bmatrix}.
\]
Superscripts H and L on the auxiliary maps denote restriction to the physical H input for \(V_X^H\), or projection to the physical L output for \(U_X^L\), and similarly on other sides. All auxiliary maps vanish at I. The wrong block L←H of \([M_X,M_Y]\) is zero, so the commuting D's give \(U_X^L V_Y^H=U_Y^L V_X^H\). Let \(q(X,Y)=\det[X,Y]\) where brackets here are the physical 2×2 commutator. If \(q\ne0\), the two diagonal physical commutator blocks of M are invertible. Their usual auxiliary factorization implies the following is exact (the dimensions add because \(h+l=t\)):
\[
 0\longrightarrow K_{\rm field}^{2h}
 \xrightarrow{\binom{V_X^H}{V_Y^H}} K\oplus K
 \xrightarrow{[-U_Y^L,\ U_X^L]} K_{\rm field}^{2l}
 \longrightarrow0 .
\]

The polynomial q on the two three-dimensional short quotient variables modulo scalars is irreducible, with degree 4. In coordinates \(X=\begin{bmatrix}x&y\\ z&0\end{bmatrix}\) and primed Y, the physical commutator has entries \(\begin{bmatrix}p&q_1\\q_2&-p\end{bmatrix}\) with three 2×2 minors \(p=y z'-y'z,\ q_1=x y'-x'y,\ q_2=z x'-z'x\). Its determinant is \(-p^2-q_1q_2\), a nonsingular plane conic in the minor coordinates, also in characteristic two. Over nonzero minors the wedge map on ordered pairs has Zariski locally trivial fibers SL₂ (choose an oriented basis of the corresponding plane regularly on each nonzero-minor chart). The inverse image of the nonzero conic cone is irreducible and reduced; dependent pairs have codimension two and supply no extra hypersurface. This proves q is prime, with multiplicity one, including char2.

## 2. Both complementary Plücker vectors are primitive, even on the commutator divisor

The maximal minors of the two consecutive maps in the exact sequence produce complementary Plücker vectors, after a fixed volume on \(K\oplus K\), and hence are rationally proportional. A common divisor of either vector could only be q (full ranks off that hypersurface). In fact both maps have full ranks at a generic q=0 pair.

To see this, choose a generic physical line u, and let \(X,Y\) be generic in its Borel (the upper triangular algebra in a basis adapted to u). They do not commute, have \(q=0\), and the one-dimensional kernel of the physical commutator is u; its transpose analog is the annihilator line. These pairs are dense in the divisor: the parameter of u contributes dimension 1, each Borel modulo scalars contributes 2, and the noncommuting pair identifies u uniquely. The two line-eigenvalue functionals are the two diagonal characters of the Borel. For each normalized short linear form \(a_i\) (with \(a_i(I)=1\)), the locus of lines u on whose Borel \(a_i\) agrees identically with either prescribed character is proper closed: for a fixed rank-one projection of eigenvalues 0,1, choosing its two invariant lines forces opposite answers if that equality held for all lines. Exclude these finitely many bad loci. Then generically neither pair of evaluations of \(a_i\) on X,Y equals the corresponding pair of eigenvalues for either character, simultaneously for every i.

Suppose \(v\in H_{\rm phys}\) is killed by \(V_X^H,V_Y^H\). Then \(D_X Bv=B(Xv)\) and \(D_Y Bv=B(Yv)\), since M acts natively on H. Commute D's and apply W to deduce \([X,Y]v=0\); note that one need not assume V vanishes again on \(Xv\), since applying W kills the auxiliary part of each composite. Thus v lies in the common eigenline times widths, and each coordinate of \(Bv\) is simultaneously an eigenvector of scalar values \(\chi(X),\chi(Y)\). The generic evaluation choice forces every coordinate zero, so v=0. For the other map use the transpose argument on the invariant physical L dual, with the other diagonal character, proving full row rank. This generic test did not require invertibility of any rank-one slice or distinct short factors.

Hence both Plücker polynomial coordinate vectors are primitive. Over the UFD their rational proportionality therefore has nonzero constant scalar, so their degrees \(2h\), \(2l\) must coincide. This proves \(h=l\).

## 3. Invertible auxiliary pivot would force rank-one short factors

Now \(H_{\rm phys},L_{\rm phys},K\) all have dimension t. Exact complementary minors include the identity \(\det V_X^H=c\det U_X^L\) for a nonzero constant, by comparing the all-first-row Plücker coordinate with its complement in the second map. If either polynomial is nonzero, pick a generic X with both auxiliary maps invertible. Since the auxiliary maps ignore addition of I, pass to a rank-one idempotent scalar representative A (choose distinct physical eigenvalues, subtract one eigenvalue then rescale); conjugate physically to \(A=E_{11}\). Identify the auxiliary K with \(H_{\rm phys}\) via \(V_A^H\), and define \(D'_X=(V_A^H)^{-1}V_X^H\). The wrong-block commuting relation and invertibility of \(U_A^L,V_A^H\) imply \(D'_A=I\) and pairwise commutativity of all \(D'_X\):
\[
 U_X^L V_A^H=(U_A^L V_A^H)D'_X,\qquad
 (U_A^L V_A^H)(D'_X D'_Y-D'_Y D'_X)=0 .
\]

The physical H commutator, using \(U_X^H V_A^H\) as the other auxiliary family, yields
\[
 [X,Y]_H=[A,Y]_H D'_X-[A,X]_H D'_Y
\]
by eliminating \(U_X^H V_A^H,U_Y^H V_A^H\) from their relations with A and using commutativity. For \(X=E_{12},Y=E_{21}\), set \(P=D'_{12},Q=D'_{21}\). In the two physical channels the equality reads
\(\operatorname{diag}(I,-I)=-E_{21}P-E_{12}Q\), so
\[
 P=\begin{bmatrix}0&I\\ C&D\end{bmatrix},\quad
 Q=\begin{bmatrix}E&F\\-I&0\end{bmatrix}.
\]
Commutativity gives \(CF=FC=-I,\ E=-FD\); in particular \(PQ=-I\). It also gives \(A P=E_{12}\) and \((A-I) Q=E_{21}\) directly from the fixed block rows, with all signs valid in characteristic two.

Finally restrict the decomposition factors to the H input. Denote the row of B there by \(c_i\); it is nonzero for **every** term by C1050 §1. The equality between native action and the diagonal lift with its auxiliary component gives rowwise
\[
 a_i(X)c_i=c_i\bigl(X+(a_i(A)I-A)D'_X\bigr).
\]
Indeed \(D_A B_H-B_H A\) is the inclusion of K composed with \(V_A^H\), so substitution into the analogous equality for X proves the formula. Thus
\[
 a_i(E_{12})c_i=a_i(A)c_iP,\qquad
 a_i(E_{21})c_i=(a_i(A)-1)c_iQ.
\]
Using \(PQ=-I\), this implies \(a_i(E_{12})a_i(E_{21})=a_i(A)(1-a_i(A))\). Since \(a_i(E_{22})=1-a_i(A)\), every short coefficient is a rank-one physical \(2\times2\) matrix. Split the short leg into its two physical indices and flatten crosswise, with rows (short second index, old long output physical coordinate/width) and columns (short first index, old long input physical coordinate/width). Native coefficients give an invertible 4-by-4 permutation block at each width, and the perturbation lies in the single disjoint offdiagonal width block H←L. Thus this cross flattening has rank \(4t\); every rank-one short-factor term contributes flattening rank at most one. Contradiction to \(3t\).

The remaining equal-width case has a linear pencil of \(t\times t\) auxiliary matrices \(V_X^H\) and its paired pencil \(U_X^L\), both everywhere singular but with full pair stacks on the dense noncommutator divisor as well. This rank-space problem cannot be removed by assuming a generic pivot is available.
