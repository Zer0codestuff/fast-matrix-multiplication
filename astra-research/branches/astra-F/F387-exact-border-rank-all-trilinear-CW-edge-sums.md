# F387 — Exact border rank of every trilinear weight-two CW edge tensor

Let \(K\) be any field, and let the three modes be \(K0_i\oplus G_i\oplus Kz_i\). Put coefficient one at each of the three single-socle corners; the \(AB,AC,BC\) two-generator coefficient blocks are arbitrary bilinear matrices \(P,Q,M\), respectively. All other coefficients vanish. Generator dimensions can be unequal, and every block may be singular, empty, or zero. Then

\[
 \underline R_K^{\rm split}(T)=\underline R_{\overline K}(T)
 =2+\frac12\operatorname{rank}_K
 \begin{pmatrix}
 0&P&-Q\\-P^\top&0&M\\ Q^\top&-M^\top&0
 \end{pmatrix}.
 \tag{1}
\]

Here the first measure is the fixed-residue Laurent-polynomial border rank. Over R the same formula also gives **real Euclidean border rank**, so this trilinear class has no extension-field/real-complex gaps at fixed characteristic. There can be a large gap **between** characteristics on the same integral data. This is a closed form for a whole linear family of trilinear MM auxiliary tensors, not a global dense-MM bound or an ordinary-rank formula. The upper is constructive and needs no extension of K (leading order ≤3, or ≤2 over the algebraic closure using the F383 tape).

### 1. One alternating linear flattening

For any tensor \(U\) of the stated physical mode sizes, form the block skew matrix on the **full three modes**, zero on each same-mode diagonal block. For the upper blocks use \(+U_{AB|0_C},-U_{AC|0_B},+U_{BC|0_A}\), the two-mode slices against coordinate 0 in the omitted mode. Take opposite lower blocks by negative transpose and enforce diagonal entries zero also in characteristic two. For a simple tensor \(a\otimes b\otimes c\), this matrix factors through the three disjoint vectors \(a,b,c\) in the corresponding modes with a \(3\times3\) alternating middle matrix, whose upper entries are \(c_0,-b_0,a_0\). That alternating matrix has rank at most two over **any** field; zero coordinates need no special case. Thus on rank ≤r the linear flattening has rank ≤2r, and the same holds in every border sense by minors.

For T the full matrix splits between its generators and its six zero/socle labels. The generator block is \(A\) in (1). The latter block, after arranging all zero labels and then all socle labels, is \(\begin{psmallmatrix}0&J\\-J^\top&0\end{psmallmatrix}\) where \(J\) is the \(3\times3\) cyclic alternating matrix with upper entries \(1,-1,1\), thus rank 2 in every characteristic. That block contributes rank 4 exactly. This proves the lower, with no normalization, smoothability or 1-genericity assumptions.

### 2. A cross pivot and its canonical surviving alternating form

Choose the BC pairing \(M\) of rank \(d\), even if \(d=0\). Separate its left/right radicals \(B_0,C_0\), leaving nondegenerate partners \(B_1,C_1\) which we identify dually so that \(M|_{B_1\times C_1}=I_d\). Let \(p(a)\in B_1^*\), \(q(a)\in C_1^*=B_1\) be the two profile rows at A (interpret \(q\) as a column under the dual identification), and let \(D\) denote the combined linear map \(a\mapsto (P(a,\cdot)|_{B_0},Q(a,\cdot)|_{C_0})\) of rank \(m\).

In the adjacency \(A\) of (1), pivot on the \(2d\) active BC slots (\(\begin{psmallmatrix}0&I\\-I&0\end{psmallmatrix}\)). The Schur residual on \(G_A,B_0,C_0\) has A block, up to overall sign, \(\Omega(a,a')=p(a)q(a')-p(a')q(a)\), cross block \(D\) up to signs/transposition, and zero \(B_0,C_0\) block. For a matrix \(\begin{psmallmatrix}\Omega&D\\-D^\top&0\end{psmallmatrix}\), split off the \(m\) active pairings of D; the residual A form is exactly \(\Omega\) restricted to \(\ker D^\top\) when D is displayed as the A-row cross matrix. Indeed the pivot inverse restricted to the active A rows has zero A/A block, so surviving A/A entries do not change. With \(A_*=\ker(a\mapsto D(a))\), set \(2s=\operatorname{rank}(\Omega|_{A_*})\). Invariantly
\[
             \frac12\operatorname{rank}A=d+m+s.
\]
There is no choice of edge or active complement dependence in that sum. Normal signs in the Schur formula do not matter in the alternating restriction or its isotropy.

### 3. Exact-cost upper by a Lagrangian and two complementary deletions

First delete \(m+s\) generator directions in A, retaining an isotropic subspace \(A'\subseteq A_*\) of codimension \(s\) in \(A_*\) (include the radical and choose one vector in each hyperbolic plane of the alternating form). In particular all surviving A-to-\(B_0,C_0\) couplings vanish. The A profiles \((p(a),q(a))\) for \(a\in A'\) then span an isotropic subspace of \(B_1^*\oplus B_1\) with the canonical alternating form. Extend it to a Lagrangian \(\mathcal L\) over K, by adding independent vectors in its orthogonal complement until dimension \(d\). This works also in characteristic two.

Let \(H=\mathcal L\cap B_1^*\) and \(V=\mathcal L\cap B_1\), of dimensions \(h,v\). They annihilate one another. Choose \(B_1=U_H\oplus V\oplus U\), where \(V\oplus U=\operatorname{ann}(H)\) and \(H=U_H^*\) in the dual splitting. Every \((p,q)\in\mathcal L\) has \(p|_V=0\), \(q\in V\oplus U\). Modulo \(H\oplus V\), the \(\mathcal L\) relation lies on \(U^*\oplus U\) and has no pure vector on either side: if one coordinate's U-part is zero, subtract its \(H\) or \(V\) part inside \(\mathcal L\), giving a pure vector in \(H\) or \(V\), so the other U-part is zero too. Dimension is \(u=d-h-v\), so the relation is the graph \(q_U=Lp_U\) of a nonsingular symmetric \(L:U^*\to U\); symmetry is precisely Lagrangian isotropy.

In B delete \(U_H\) and in C delete \(V^*\), paying \(h+v\). In the survivors, the \(V\) of B, the \(U_H^*\) of C, and both original BC radicals are now isolated. The active BC block on U/U* is identity, independent of \(L\); A profiles are \(p_U,q_U=Lp_U\). They admit a rank-u symmetric completion: use common moment \(L^{-1}\) and row-embeddings \(f_B=I,\ f_C=L,\ f_A(a)=p_U(a)^\top L\) when \(p_U(a)\) is a column. Then their cross forms are respectively \(I,p_U^\top,(Lp_U)^\top\). If u=0 this is the empty completion. Thus delete-and-complete cost is
\[
            (m+s)+(h+v)+u=m+s+d.
\]
Use the **upper construction** in F383: a symmetric completion of rank u realizes the retained pairs and all three socle corners in u+2 common Laurent atoms, and each deleted coordinate supplies an oriented first derivative while cancelling its singular term inside an existing anchor. This costs one atom per deleted coordinate, over the given K including the alternating characteristic-two case. Only that explicit upper tape is needed here; the general F383 negative-pivot lower is not being reused.

### 4. A literal binary coefficient family with maximum possible balanced leading ratio

Take any even w≥2 and \(M=I_w\). Use repeated independent 2-blocks in \(P,Q\), with blocks
\[
      P_2=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad
      Q_2=\begin{pmatrix}0&1\\1&1\end{pmatrix}.
\]
Both are unimodular, so all three mode flattenings are concise of dimension \(w+2\) in every characteristic. The same literal target has only 0 and 1 coefficients. Here \(m=0\) and \(\Omega\) on each 2-block has offdiagonal entries \(\pm2\). Thus the exact border is \(w+2\) in characteristic two and \(3w/2+2\) in **all** other characteristics. On any fully concise balanced equal-width tensor from this class the ratio cannot exceed \((2+\lfloor3w/2\rfloor)/(w+2)\): the narrowest field has flattening lower \(w+2\), and (1) over every field has upper \(2+\lfloor3w/2\rfloor\). For even w the example achieves that largest possible ratio exactly. This contrasts with the fixed-characteristic real/complex separation at six modes (F385); one should not try to transfer it to this three-leg class merely by grouping sites.

### 5. Prior and replay

Primary nearby work: [Coppersmith–Winograd 1990](https://doi.org/10.1016/S0747-7171(08)80013-2) for the CW framework, and [Landsberg–Ottaviani §2](https://theoryofcomputing.org/articles/v011a011/) for rank-controlled alternating/Koszul and commutator flattenings. Formula (1) specializes to standard CW, and the lower is a direct alternating linear flattening, not a claim that such flattenings are new generally. Bounded prior lookup did not supply the exact arbitrary-rectangular/singular characterization, nor the matched leading characteristic ratio above. Independent critical audit pending. Run python3 f387-replay/verify_trilinear_CW_alternating_border.py; 480 constructive cases over F2/F3/F5/F7, 24,976 exact Laurent coefficient checks, 400 rank-one flattening checks, and 48 literal-gap witnesses. All replay cases are exact, and the field-independent proof is not an inference from the finite fixtures.

