# C1013. Exact obstruction to the native negative quotient in the width-eight punctual profile

Private scoped criterion / obstruction to a method. Not a width-eight border rank 25 proof. Work over the geometric field, all characteristics. The F759/F760/F766 profiles and standard sheaf conventions are assumed. In a hypothetical width-eight rank-24 saturated degeneration in the single (4,4)-divisor profile, let \(Y\) denote the punctual ideal on the major label, and \(Z_j\), \(j=1,2,3\) the high punctual ideals. In the Borel-fixed chart all are supported at \(p_0\) and their four lengths sum to 4. Put \(S=\mathcal O_D(-1,-4)\), \(L=\mathcal O_D(3,0)\), and let \(P_{Z_j}\) be the actual preimage of \(i_*I_{Z_j}L\) inside the width bundle \(F_w=(\Lambda^2Q)^2\).

Delete the four native plain width sources and the major source as in F766 (the last inclusion is a sheaf injection irrespective of the major defects). The DVR-flat quotient has special fiber
\[
  \overline H_0=J\oplus N,\qquad
  J=\bigoplus_{j=1}^3 P_{Z_j},\qquad N=i_*(I_Y S).
\]
Its generic fiber is still a quotient of a sum of \(Q\)'s; \(\operatorname{Hom}(Q,N)=0\). Native high source maps identify the blockwise injections \(G_w\hookrightarrow P_{Z_j}\), with exact cokernel \(i_*I_{Z_j}L\). The Ext obstruction to lifting the negative quotient works as follows.

## 1. Cohomology and Ext calculation

Let \(N'=i_*S\). Then
\[
 H^{0,1}(D,Q_D^*\otimes S)=H^{0,1}(D,(\Lambda^2Q)_D^*\otimes S)=0 .
\]
For \(Q_D^*\) this is the dual Euler injection in \(A^*\otimes S\), since \(S\) has \(\mathcal O(-1)\) on its first ruler, \(H^0(S(1,1))=0\), and \(H^1(S)=0\). For \((\Lambda^2Q)^*=Q(-1)\), use the Euler sequence with middle \(A\otimes\mathcal O(-2,-5)\) and first line \(\mathcal O(-3,-6)\). Both have zero \(H^0,H^1\). The map on \(H^2\) is injective by duality: its dual is the onto polynomial multiplication \(A^*\otimes H^0(\mathcal O(0,3))\to H^0(\mathcal O(1,4))\). This checks all field scopes.

For a high \(Z\), \(\operatorname{Hom}(P_Z,N')=0\), by restricting to \(G_w\) and \(\operatorname{Hom}_D(I_Z L,S)=0\) (extend from the punctured smooth surface). The same sequence and \(H^1(Q_D^*\otimes S)=0\) give
\[
  \operatorname{Ext}^1_X(P_Z,N')\cong \operatorname{Ext}^1_X(i_*I_Z L,N').
\]
Cartier change of rings identifies the latter with \(\operatorname{Ext}^1_D(I_Z,\mathcal O_D(-4,-4))\), since the normal contribution \(\operatorname{Hom}_D(I_Z,\mathcal O_D(-2,-2))=0\). The degree-one exact sequence here applies to the ideal \(I_Z\): use the derived Cartier restriction to \(D\) with the two Tor terms, followed by \(\operatorname{RHom}_D(-,S)\). Surface duality in the point exact sequence identifies this Ext group with the dual of the cokernel of
\[
 H^0(\mathcal O_D(2,2))\longrightarrow H^0(\mathcal O_Z(2,2)).
\]
In the Borel-fixed monomial list of length \(\le4\), this cokernel is zero except for the x- or y-curvilinear length-four ideals, where it has dimension 1. These are actual lengths of the Ext groups, not upper estimates.

If \(Y\ne\varnothing\), each high length is at most 3. Thus
\[
  \operatorname{Ext}^1_X(J,N)
  \cong \operatorname{Hom}_X(J,i_*(S|Y))
\]
via the connecting map, with the analogous identification for each \(Q\)-source, using \(0\to N\to N'\to i_*(S|Y)\to0\) and the vanishings just proved. Naturality makes the kernel of all native high tests equal
\[
    \operatorname{Hom}_D\left(\bigoplus_j I_{Z_j}L,\ S|Y\right).
\]
Adding further liftable \(Q\)-maps into \(J\) tests this kernel by their literal image in \(\bigoplus_j I_{Z_j}L\) on D.

## 2. Sharp local test interface and limits

For \(Y\ne\varnothing\), precomposition with native and added tests is injective **if and only if** their projected additional images generate \(\bigoplus_j I_{Z_j}L\) at \(p_0\). Necessity is important: any nonzero cokernel at this point has a residue-field quotient by Nakayama and hence a nonzero map into the socle of \(S|Y\); conversely generation near its support kills every such map. This works even if the liftable additional test vectors are not weight-separated.

For any nonempty high \(Z\), no set of extra \(Q\)-source tests can meet this criterion. Indeed, global maps \(Q\to i_*L\) are the sections of \(Q_D^*L\). Writing them in the Euler embedding, for each fixed V coordinate they are the pair \((u_1 p(u),-u_0p(u))\) with \(p\) binary homogeneous of degree two. In the affine chart \(u_0=v_0=1\), every coefficient depends only on x, the U ruling coordinate. Imposing \(I_Z\) therefore gives only multiples of \(x^a\), where \(a\) is the smallest positive integer with \(x^a\in I_Z\) (or nothing if \(a>2\)); it cannot generate the independent y-dependent ideal generators of a nonempty finite monomial ideal. This failure is intrinsic to the chosen source type, even granting every special map from \(Q\) lifts. It is not a counterexample to the full border-rank claim, since the actual formal obstruction need not occupy all of the surviving Ext kernel.

If all four punctual lengths are on the major slot, \(Y\ne\varnothing\) but all \(Z_j\) empty. The condition reduces to rank 3 of the additional maps \(Q|_{p_0}\to L^{\oplus3}|_{p_0}\) on the normal directions modulo the native source. For weight-separated actual liftables this means one extra map with nonzero L fiber value in each of the three high width labels. No higher-jet guard is needed even for a curvilinear major ideal. This is a sufficient focused new test, not yet proved for all actual degenerations.

If \(Y=\varnothing\), \(\operatorname{Ext}^1(Q,N)=0\) itself, so no extra \(Q\)-tests can remove a nonzero obstruction group. The Ext group on J is zero for all high monomial allocations except for a single length-four curvilinear ideal. Where zero, the F766 negative-quotient induction gives the F760 exclusion by a shorter route (there is no need to lift and extend an inclusion into a fixed high bundle). At an exceptional curvilinear allocation the rank-one obstruction cannot be ruled out by more \(Q\)-tests; a different source or actual deformation constraints are needed.

For a possible new test source \(\mathcal O(-k)\), \(k=0,1,2,3\), the generic \(H^0(\overline H_\eta(k))\) is respectively \(32,114,264,500\), since the deleted source has 10 copies of Q and \(H^1(Q(k))=0\). The special excess (when high finite restrictions are surjective) equals \(h^1(N(k))\), namely \(|Y|,|Y|+2,|Y|+2,|Y|\); \(H^0(N(k))=0\). Thus a raw dimension count of extra liftable line-source tests is not enough: for a single obstruction the possible rank of the obstruction test map reaches at most that same excess. Simultaneous graded multiplication or paired-deformation constraints, rather than a single such count, would be necessary.
