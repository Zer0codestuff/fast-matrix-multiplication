# Complete condition-independent high-relative signed definite-pencil eigensystem at the matrix multiplication bit rate

December 25, 2026.

**Theorem.** Let \(H=H^T\) be an arbitrary real integer symmetric matrix of order \(n\), not necessarily positive semidefinite or nonsingular, and \(G=G^T\succ0\) a real integer positive definite matrix of the same order. Ordinary common-grid dyadics are included after exact scaling. Write \(b\) for the ordinary input bit height plus \(O(\log n)\), \(0<\epsilon<1/10\), and \(p=1+\lceil\log_2(1/\epsilon)\rceil\). For any admitted fixed-slack exact bounded-integer matrix multiplication exponent \(a\), in soft-\(O(n^a(b+p))\) actual bit work return all generalized eigenvalues of \(H x=\lambda Gx\) to individual relative accuracy, their exact signs and exact multiplicity of zero, and one finite represented invertible physical frame \(Y\), with compact signed diagonal \(\Lambda\), satisfying
\[
  \|Y^TGY-I\|_2\le\epsilon,\quad
  Y^THY=\Lambda+|\Lambda|^{1/2} E |\Lambda|^{1/2},\qquad \|E\|_2\le\epsilon. \tag{T}
\]
Zero columns in this second form have exactly zero cross terms and actual \(HY_i=0\). There is an actual finite represented near-isometric paired bank \(Z\), for the NONZERO columns only, so that
\[
      HY_+=G Z\Lambda_+,\qquad
      \|Z^TGZ-I\|\le\epsilon,\qquad
      \|G^{1/2}(Z-Y_+)\|\le\epsilon.                         \tag{R}
\]
In this notation \(+\) denotes all nonzero modes, including negative eigenvalues. The physical frame has matched forward cluster angular accuracy in the \(G\)-energy metric, at the same relative-gap resolution interface as the high-relative spectral theorem (if an extra relative gap \(g\) is requested, include \(\log(1/g)\) in the working precision). In particular there is an exact near-identity congruence witness for its normalized spectral reconstruction: for \(\mathcal H=G^{-1/2}HG^{-1/2}\) and \(V=G^{1/2}Y\), \(V\Lambda V^T=(I+\Delta)\mathcal H(I+\Delta)^T\), \(\|\Delta\|\le\epsilon\) after tightening internal tolerances. This is not a merely additive or chordal error bound, and neither \(H\) nor \(G\) needs to have a well-conditioned spectrum.

Deterministic if \(H\) is nonsingular; otherwise certified Las Vegas rank machinery, with no numerical rank cutoff. The signed eigenvalue list uses exact signed quotients of positive compact dyadic singular magnitudes (and literal zero), or compact dyadic relative approximations for reporting. The exact identities above use the quotient list, not an independently rounded list. The frame and paired bank are finite factor expressions, including a specified constant-depth set of inverses of uniformly well-conditioned bounded matrices; the key physical factors are actual variable-height dyadics. Exact rational projector products and compact scalar reciprocals need not be expanded into ordinary coordinate mantissas. Total stored bit size soft-\(O(n^2(b+p))\) with the stated gap guard. No arbitrary independently encoded dense floating-point input, singular \(G\) or general indefinite \(G\), claim of exact expanded rational coordinates, new ordinary MM exponent, or hardware claim.

## 0. Literature and scope

Classical symmetric definite reduction by Cholesky, generalized eigenvalues/GSVD, saddle point Schur complements, and relative perturbation theory are credited. [Chandrasekaran, SIMAX 2000](https://doi.org/10.1137/S0895479897316308) gives a stable complete algorithm for symmetric-indefinite/symmetric-positive-definite pairs; [Stewart, SIMAX, 10.1137/24M162916X](https://doi.org/10.1137/24M162916X) uses spectral transformation of symmetric semidefinite generalized problems, with conditional shifted/inverted backward error and residual guarantees depending on the shift. These are important equal-domain numerical predecessors, not the condition-independent complete relative bit complexity and represented congruence asserted here. [Demmel–Dumitriu–Holtz, Fast linear algebra is stable, arXiv:math/0612264](https://arxiv.org/abs/math/0612264) proves fast normwise stable operations, including generalized eigenvalue problems. [Demmel–Dumitriu–Schneider, arXiv:2505.21917](https://arxiv.org/abs/2505.21917), fast structured definite-pencil divide-and-conquer, uses a positive Crawford number and additive/chordal error. [Demmel–Dumitriu–Schneider, arXiv:2306.03700](https://arxiv.org/abs/2306.03700) generalized pseudospectral shattering is an exact-arithmetic approximate factorization, not this high-relative finite-bit theorem. [Zwaan, arXiv:1912.08518](https://arxiv.org/abs/1912.08518) cross-product-free quotient SVD pencil formulations; [Fang–Jia, arXiv:2608.04360](https://arxiv.org/abs/2608.04360) refined partial GSVD; [Zhou–Tisseur–Webb, arXiv:2606.28069](https://arxiv.org/abs/2606.28069) mixed precision relative eigenvector and singular-vector gaps. Fresh Dec25 primary arXiv/GitHub 2025–26 gates found no matching complete, arbitrary signed symmetric definite pair with explicit relative actual bit complexity, exact signs/zero and matched energy-relative frames. [Li, relative perturbation theory II](https://doi.org/10.1137/S0895479896298506) and [Dopico–Molera–Moro, SIMAX 2003](https://doi.org/10.1137/S089547980139371X) are credited for signed high-relative eigensystem machinery.

Use the independently reviewed and published [matrix-multiplication-rate high-relative spectral decomposition](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/a9b2d1a1c5bac69c7498754074fc9c2d003e605b/results/matrix-multiplication-rate-relative-spectral-decomposition), core §§1–7 and signed-and-clusters §§1–4, including actual (before independent short output rounding) banks \(T V=U D\) with \(U,V\) near-isometric and compact positive common-cluster magnitudes, also matched true singular subspace frames, with actual \(V=X_TD\) and actual \(U=T X_T\). For arbitrary rank the same identities hold after exact rowspace compression/lift, with no small-scale loss. Use its bounded-result integer modular lift and SPD integer mass whitening. Use the [deterministic finite-bit Hermitian eigensolver](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/763fb37734261ad0e9dc17b56b9110c869ee5ed9) for ordinary bounded gap subspace operations. The [relative dense functions and simultaneous PSD pair/GSVD](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/3bc6381db78424c4f08511203e46b0526cf78d53/results/relative-dense-matrix-functions-and-generalized-pencil-frames), pair §§1–4, establishes the common PSD relative frame mechanism in ordinary compact-grid inputs; this proof applies a new bounded rational Schur-complement extension of that mechanism on an exact graph constraint. Prior public theorem explicitly excluded an indefinite numerator. We use only ordinary integer matrices in these dependencies. No claim of novelty for Schur complements or the classical generalized spectral normalization separately.

## 1. An exact graph with bounded compact mass and feature restrictions

Define
\[
  C=[\,H,-G\,],\quad M=\operatorname{diag}(G,G),\quad K_0=M+C^TC\succ0.
\]
All are ordinary short integer matrices of order at most \(2n\), up to a constant-factor height increase. Whiten \(K_0\) using the actual dyadic bank \(X\) from the published algorithm, so \(X^T K_0 X\approx_\eta I\) on a known short common fractional grid. Throughout choose a working \(\eta\) inverse-polynomially small in \(n,1/\epsilon,1/g\) (and the prescribed log-squared precision guard of the adaptive kernel); all additional tolerances logarithmic in these quantities.

Use bounded-result centered modular recovery to compute EXACT compact dyadic matrices
\[
  D=C X,\quad A=X^T\operatorname{diag}(G,0)X,\quad
  B=X^T\operatorname{diag}(0,G)X,\quad
  J=X^T\begin{bmatrix}0&G/2\\G/2&0\end{bmatrix}X.              \tag{1}
\]
Indeed \(A,B,D^TD\succeq0\), \(A+B+D^TD=X^T K_0X\), and \(- (A+B)/2\preceq J\preceq (A+B)/2\), so all actual products are uniformly bounded. The common dyadic grids of the products are known; modular residue extraction and center-lift give the actual signed \(J\) and other compact forms, not approximations obtained by cancellation of independently rounded huge matrices. If the factor \(1/2\) is desired in (1), compute the doubled integer form then rescale. The constraint \(D\) has exact row rank \(n\) since \(G\succ0\) and \(X\) invertible. Whiten \(DD^T\) using ordinary exact short-grid scaling; obtain an actual dyadic near-isometric \(Q\) spanning \(\operatorname{range}(D^T)\) EXACTLY by the bounded lift \(Q=D^T X_Q\). Its rank is known full, so this step is deterministic.

Let \(R=Q^TQ\approx I\) exact bounded dyadic. Obtain a short nearly isometric \(N\) approximating the orthogonal complement from \(I-QQ^T\) by bounded gap deflation, and represent
\[
     P_0=I-Q R^{-1}Q^T,\qquad L=P_0 N.                       \tag{2}
\]
The inverse denotes the exact rational inverse of the actual stored short \(R\); only the factor expression is stored. \(L\) is an actual exact finite rational full-rank chart of \(\ker D\), close to a Euclidean isometry. The graph chart is \(X L\); all its actual vectors satisfy \(CXL=0\), hence if written as \((x,y)\), precisely \(Hx=Gy\). Define the exact rational restricted symmetric matrices \(A_L=L^T A L,\ B_L=L^T B L,\ J_L=L^T J L\). Their sum \(M_L=A_L+B_L=L^T(X^T K_0 X)L\approx I\) because \(DL=0\) exactly. \(A_L\succ0\) (on the graph, \(x=0\) implies \(y=0\)), \(B_L\succeq0\), \(J_L\) signed. Their norm is bounded by an absolute constant; they have not been materialized as long rational matrices.

For the proof only, take true \(G\)-orthonormal generalized eigenvectors \(x_i\) of the real symmetric definite pencil. Then \(y_i=\lambda_i x_i\) and normalized graph vectors
\[
      w_i=\frac{(x_i,\lambda_i x_i)}{\sqrt{1+\lambda_i^2}}
\]
are an exact isometry in the graph metric \(M\). Consequently in the normalized graph coordinate \(M_L^{1/2}\) the three symmetric matrices \(A_* = M_L^{-1/2} A_L M_L^{-1/2}\), \(B_* = M_L^{-1/2} B_L M_L^{-1/2}=I-A_*\), \(J_* = M_L^{-1/2} J_L M_L^{-1/2}\) commute and have joint eigenvalues
\[
     \theta_i=\frac{1}{1+\lambda_i^2},\quad
     \phi_i=\frac{\lambda_i^2}{1+\lambda_i^2},\quad
     \mu_i=\frac{\lambda_i}{1+\lambda_i^2}.                  \tag{3}
\]
No eigenspace or square root of \(G\) is needed as an oracle. These are mathematical reference forms. Every \(\theta>0\), \(\phi=0\) iff \(\lambda=0\), and the sign of \(\mu\) is the original sign.

## 2. Bounded rational Schur complements by SHORT integer signed embeddings

Here is the key exact extraction mechanism for \(S=L^T V L\) for ANY of \(V=A,B,J\), where \(V\) is actual compact symmetric. Put
\[
 E=Q^T V N,\quad F=Q^T N,\quad V_Q=Q^T V Q,\quad V_N=N^T V N,
 \quad
 K=\begin{bmatrix}V_Q&R\\R&0\end{bmatrix},\quad
 W=\begin{bmatrix}E\\F\end{bmatrix}.
\]
All these are actual short dyadics, exact ordinary compact matrix products. \(K\) symmetric nonsingular with uniform bounds on its norm and inverse norm, since
\[
     K^{-1}=\begin{bmatrix}0&R^{-1}\\ R^{-1}&-R^{-1}V_Q R^{-1}\end{bmatrix}.
\]
By expanding (2) exactly,
\[
 S = V_N-W^T K^{-1}W .
\]
Thus for dyadic integer \(t=2^k\) of inverse-polynomial tolerance size (encoded bits \(O(\log(n/\eta))\)), the actual SHORT symmetric matrix
\[
 T=\begin{bmatrix}t^2K&tW\\t W^T&V_N\end{bmatrix}
 =
 \begin{bmatrix}I&0\\t^{-1} W^T K^{-1}&I\end{bmatrix}
 \operatorname{diag}(t^2K,S)
 \begin{bmatrix}I&t^{-1}K^{-1}W\\0&I\end{bmatrix}.             \tag{4}
\]
This is an exact near-identity signed congruence. Its leading block eigenvalues have magnitude at least \(c t^2\), whereas \(S\) has norm \(O(1)\). For sufficiently large \(t\), that gap is unambiguous. There is NO expansion of \(R^{-1}\), \(K^{-1}\) or \(S\) into long rational coefficients. The direct compact products in \(T\) are integer or common dyadic grid, width \(O(b+p+\log^2 n+\log(1/g))\). Dimension is at most \(3n\).

By the real symmetric near-I congruence relative signed minmax theorem, all positive ordered eigenvalues and absolute negative ordered eigenvalues of \(T\) agree relatively with those of \(\operatorname{diag}(t^2 K,S)\) with error \(O(1/t)\), and exact inertia including zeros agrees. The low magnitude portion is exactly the ordinal collection from \(S\). The relative cross-block projector derivative along the congruence path has ratio \((|\lambda_i|+|\lambda_j|)/|\lambda_i-\lambda_j|\). For the high/low separation it is bounded, for a sign or zero cut it is one, and for resolved same-sign relative gaps it is inverse gap. Thus all low magnitude-cluster frames of the short integer \(T\), projected onto its bottom coordinates, have forward angular accuracy to the corresponding signed clusters of \(S\), with near-I angular error controlled by \(t^{-1}\) and the inherited tight working tolerance. This statement remains true for the entire positive or negative projector (even arbitrarily small nonzero eigenvalues) by combining the signed blocks and zero cut, and then the high/low separation. Applying additionally the near-I congruence of \(M_L\) transfers the same ordinal clusters and sign projectors to \(M_L^{-1/2} S M_L^{-1/2}\). All relative projector error guards are inverse-polynomial in the requested gap, not the numerical smallest eigenvalue.

For the symmetric PSD cases \(S=A_L,B_L\) we need stronger ACTUAL paired low banks, not merely angular eigenframes. Run the existing actual high-relative singular solver on \(T\); the small positive magnitude singular values correspond to positive eigenvalues by (4) and inertia. Let selected actual pre-output banks \(V_T,U_T,D_s\) satisfy \(T V_T=U_T D_s\), near isometry and matched true low-cluster positions, with both aligned to the same true positive eigenframes there. Partition top/bottom \(V_T=(V_h;V_l), U_T=(U_h;U_l)\). Eliminate the top equation of the literal matrix product:
\[
 V_h=-t^{-1} K^{-1}W V_l+t^{-2}K^{-1}U_h D_s,
 \qquad
 S V_l=\mathcal U D_s,\quad
 \mathcal U= U_l-t^{-1}W^T K^{-1} U_h .                       \tag{5}
\]
The representation of \(\mathcal U,V_l\) is exact finite; both near-isometric and aligned to the corresponding true positive low-cluster spaces of \(S\) and its normalized form, because \(t^{-1}W^T K^{-1}\) is bounded tiny and the upper parts correspond to the separated high complement. In particular \(\mathcal U\) spans exactly \(\operatorname{range} S\), since all nonzero positive low modes were extracted, their count is \(\operatorname{rank} S\), and the right identity in (5) holds literally. If \(S\) is singular replace \(V_l\) by
\[
     \mathcal V=P_S V_l,\quad P_S=\mathcal U(\mathcal U^T\mathcal U)^{-1}\mathcal U^T,
\]
keeping the exact bounded SPD Gram inverse in represented form. If \(S\) is full rank use \(V_l\) unchanged. Then \(S\mathcal V=\mathcal U D_s\) exactly, and \(\mathcal V\) near-isometric, on the exact range, with true matched angular alignments. For zero modes use \((I-P_S)N_S\) where \(N_S\) is a short approximately orthonormal kernel frame from bounded gap deflation. This is exactly in the kernel, with correct dimension. If \(S=0\), use identity zero frame. Every bounded rational matrix and inverse in these constructions is a constant-depth expression from the actual stored short inputs, actual bounded singular columns or dyadic factors, and uniformly conditioned bounded inverse operations. Their bounded normwise evaluations to any stated ordinary accuracy use short products/inverses, not exact expanded rational numerators or long mantissas; e.g. \(V_T=X_T D_T\) is bounded and approximate evaluation uses its per-column dyadic scale and actual whitening height bound.

For completeness the relative PSD form result follows from geometric mean on the exact range, not from small ordinary angles alone. Put \(X_S=\mathcal V D_s^{-1}\). Then \(S X_S=\mathcal U\), \(X_S^T S^2 X_S\approx I\) and \(X_S^T X_S\approx D_s^{-2}\). Congruence invariance and joint monotonicity of the geometric mean give
\[
    X_S^T S X_S=(X_S^T X_S)\#(X_S^T S^2 X_S)\approx D_s^{-1},
    \qquad \mathcal V^T S\mathcal V\approx D_s.                \tag{6}
\]
This proof compares positive forms on their exact range, with exact zero support. For arbitrary \(J_L\) we need only signed relative angular projectors from (4). In particular its positive and negative low sign projectors after bottom compression approximate the corresponding true \(J_*\) projectors. We never divide an ordinary inaccurate cross-form entry by a tiny \(\mu\).

## 3. One common simultaneous relative graph frame, including exact sign multiplicities

Use (4)–(6) on \(A_L,B_L\). Their near-I normalized pair is \(A_*,I-A_*\), commute, and can be compared relatively by signed/positive minmax and the same projector tracking. As in the previous PSD pair proof, find a safe cutoff \(s\) for \(\theta\) in \([1/3,2/3]\) by a largest empty gap in the reported positive \(\theta\) estimates (dimension \(n\), gap at least inverse-poly \(n\)); the complementary \(1-s\) gives the correct opposite ordinal set in the \(\phi\) estimates. Tighten all local gap/accuracy parameters. For \(\theta<s\) keep the matched actual \(\mathcal V_A\) low columns from (5), and for \(\theta>s\) keep matched actual \(\mathcal V_B\) low-\(\phi\) columns, including literal kernel columns of \(B_L\). All columns retained in a group are aligned to the same true normalized graph spectral cluster. For each group take the actual common representative of the smaller diagonal magnitude from the corresponding relative spectral cluster and its exact complement. Thus define diagonal \(\Theta,\Phi\), \(\Theta+\Phi=I\) with exact zeros in \(\Phi\); the large complement may be represented as the literal two-term dyadic difference \(1-\text{small}\), without expanding an exponent gap. Within each order group the relative diameter is chosen much smaller than \(\epsilon\), e.g. by splitting when consecutive relative estimates differ by \(\epsilon/\operatorname{poly}(n)\) or a stricter requested gap guard. The two partitions have the certified same ordinals across near-I congruences.

Denote the two actual blocks by \(L_1,L_2\) here (not the chart \(L\) in (2)), and let \(V_0=[L_1,L_2]\). As in the PSD proof, (6) provides the self-relative block for the small diagonal on each form; the other block has diagonal bounded below by \(1/4\) and hence ordinary angular and mass errors suffice. The mixed block for \(A_L\) is \(D_A \mathcal U_A^T L_2\) using the ACTUAL identity (5) on the first block; after dividing by \(\Theta_{\mathrm{lo}}^{1/2}\), the diagonal factor is at most an absolute constant (since \(D_A\) equals or is relatively close to the chosen \(\Theta_{\mathrm{lo}}\)), and \(\mathcal U_A,L_2\) are aligned near disjoint true normalized graph spectral subspaces. This yields arbitrarily small normalized cross error. For \(B_L\) use the transposed analogous identity on the small-\(\phi\) block, and exact zero columns there give literal zero cross terms. Thus
\[
       V_0^T A_L V_0\approx_\eta\Theta,\qquad
       V_0^T B_L V_0\approx_\eta\Phi.                         \tag{7}
\]
These are genuine positive relative congruences despite exact rational factors; all normalizations compare on the exact nonzero support. No independent absolute output rounding of a tiny-scale column is performed.

Next split the magnitude groups by sign. From (4) applied to \(J_L\) obtain its true positive/negative/zero low spectral subspaces, ordinary angular approximations on bottom coordinates and therefore approximations of the projectors \(P_+,P_-,P_0^{(J)}\) of \(J_*\). Since (3) commutes, each true selected \(\Theta/\Phi\) order-group projector \(P_E\) commutes with these sign projectors. For a nonzero-magnitude group the positive sign count is the integer \(\operatorname{tr}(P_E P_+)\). Compute it by one ordinary compact cross-product of all actual approximate group frames with the approximate positive sign frame, summing squared entries in each group and rounding to the nearest integer; concatenated errors can be made \(<1/4\) in every such trace at a sufficiently tight inverse-polynomial angular guard. Alternatively the same counts follow from the eigenvalue gap of the restricted projector below. Negative count is the remaining size, and \(\Phi=0\) group is exact zero, not a threshold. This also handles reciprocal magnitudes that collide in \(|\mu|\): positive versus negative is obtained by the full signed projector, NOT by matching \(\mu\) eigenvalues to individual \(\theta\) values.

For each nonzero-magnitude group, compute the compact bounded approximate restricted positive projector \(V_{0,E}^T\widehat P_+ V_{0,E}\) by the same cross-product. It is close to an exact projection in the aligned true cluster coordinates. Its near-zero and near-one eigenvalues have a constant gap; use ordinary bounded orthogonal deflation to split and rotate the actual group by its short dyadic near-orthogonal output. The result is a finite actual group frame \(V_1\) close to an aligned exact true signed graph group frame, with precisely the correct sign multiplicities. Apply this bounded rotation to the ACTUAL represented columns, not by replacing a positive low-mode bank with a separately rounded frame. Within a group both diagonal weights \(\Theta,\Phi\) are constant; small rotations with near-isometry preserve (7) relative (tighten internal tolerances), and true zero-support columns remain in the exact kernel of \(B_L\). This proves (7) for \(V_1\). Groups of width and gap chosen as above yield a common magnitude representative for each signed group, so even if opposite signs occur at slightly different true magnitudes in that narrow group, every signed output has a valid relative matching. Exact multiplicities, not a guessed sign for a near-zero value.

All restricted projector work fits the square MM rate: compute the stacked cross once, then each \(d\)-column group Gram via tall tiling \(O(n d^{a-1})\) and each gap solve \(O(d^a)\), with \(\sum d=n\); group rotations cost same. Ordinary gap normalization uses actual approximate bounded evaluations of the stored exact frames, with guard; no full rational inverse is formed numerically at high precision.

## 4. Physical G-energy normalization and literal relative signed congruences

Partition the actual exact graph frame \(X L V_1\) into \(n\)-row banks \(\mathcal X,\mathcal Y\). By construction \(H\mathcal X=G\mathcal Y\) exactly (not a residual), and (7) gives
\[
 \mathcal X^T G\mathcal X\approx\Theta,\qquad
 \mathcal Y^T G\mathcal Y\approx\Phi.
\]
Every \(\theta>0\). Choose actual compact positive dyadic \(\alpha_i,\beta_i\) relative approximations to \(\sqrt{\theta_i},\sqrt{\phi_i}\), identical within each common magnitude cluster, with \(\beta_i=0\) exactly for zero modes; the large complement permits safe short evaluation relatively, and small components are compact. Assign signed \(\lambda_i^{\rm out}=\sigma_i\beta_i/\alpha_i\) (\(\sigma_i\) is the extracted sign, zero at zeros), as a literal quotient of compact dyadics. Report ordinary compact relative approximations separately if desired. Set
\[
   Y=\mathcal X\operatorname{diag}(1/\alpha_i),\quad
   Z=\mathcal Y_+\operatorname{diag}(\sigma_i/\beta_i)_{i\in+}.
\]
The reciprocal scalars are exact represented rational values. Both physical banks are G-near-isometric from (7), rank of \(Y\) is \(n\), and
\[
 H Y_+=G Z\Lambda_+,\quad HY_0=0,\quad Y^T GY\approx I        \tag{8}
\]
holds literally. Because \(\mathcal Y_0=0\) exactly by (7), the zero equality is exact. We now show MATCHED forward G-angular alignment, including the side that was tiny in graph coordinates; dividing a tiny rounded ordinary vector is not justified alone.

In a signed cluster choose an exact orthonormal aligned true normalized graph frame. In the corresponding \(G\)-orthonormal original generalized cluster \(P\), write \(K=P^T H P\), signed symmetric with spectrum all at common sign and relative diameter as small as requested about the common output magnitude \(\lambda_c\); \(HP=G P K\). Equivalently the true graph isometry has physical blocks \(P(I+K^2)^{-1/2}\) and \(P K(I+K^2)^{-1/2}\). These coefficient matrices on a narrow cluster are relatively close to the chosen scalar roots, including their sign. In the exact graph metric \(M\), the actual group is close to this aligned frame by §3; that metric alignment follows from \(M_L\approx I\) exactly by congruence as in the previous pair proof. If \(\theta\ge1/4\), the first physical block's normalization is by a uniformly lower-bounded root, so \(Y_E\) is G-angularly close to \(P\). If \(\phi\ge1/4\), the second sign-adjusted block's normalization similarly shows \(Z_E\) is G-angularly close to \(P\). At least one of these alternatives always holds. Zero group uses only the first block and exact kernel. For the other, possibly tiny, nonzero side use the exact generalized relation (8). It implies
\[
         K\,(P^T G Y_E)=(P^T G Z_E)\,\lambda_c ,
\]
using symmetry of \(H\) and the exact eigenframe invariance. Since \(K/\lambda_c\) near \(I\) in operator norm (including negative sign), and the safely normalized bank has projected coefficient near \(I\), the other bank also has projected coefficient near \(I\). Both actual banks are G-near-isometric by (7). For a near-isometric bank \(T\) in the G metric, \(P^TGT\) close to \(I\) implies small orthogonal leakage from
\[
 (G^{1/2}T)^T (I-G^{1/2}P P^T G^{1/2}) (G^{1/2}T)
       =T^TGT-(P^TGT)^T(P^TGT).
\]
Thus both sides match the same true generalized cluster \(P\), with arbitrarily small error by polynomial tightening. There is no inverse-magnitude amplification. Concatenate all group bounds (including short rotation and scalar guards); \(\|G^{1/2}(Y_+-Z)\|\) can be made at most \(\epsilon/\operatorname{poly}(n)\).

Finally let \(D_Y=G^{1/2}Y\) and \(D_Z=G^{1/2}Z\). On nonzero modes the actual symmetric matrix \(Y_+^THY_+=D_{Y,+}^T D_Z \Lambda_+\), with \(D_{Y,+}^TD_Z\) near identity. Put \(M=D_{Y,+}^TD_Z\), write \(M_{ij}\lambda_j=M_{ji}\lambda_i\). The diagonal normalized error at \(i\) is \(O(\|M-I\|)\). For offdiagonals, if \(|\lambda_j|\le|\lambda_i|\) its normalized absolute value is \(|M_{ij}|\sqrt{|\lambda_j/\lambda_i|}\le \|M-I\|\); if reversed use the symmetric entry. Thus all entries of the relative signed error normalized on BOTH sides by \(|\Lambda_+|^{1/2}\) are at most \(\|M-I\|\). Its norm is at most \(n\|M-I\|\); select guards accordingly. Exact zero cross rows/columns follow from \(HY_0=0\). This proves (T) and (R) including extreme magnitudes and mixed signs. This proof does not infer a relative residual simply from forward angular accuracy.

For the additional exact congruence witness of normalized spectral reconstruction, let \(\mathcal H=G^{-1/2}HG^{-1/2}\). Its true orthonormal signed cluster frame is \(G^{1/2}P_E\), restricted signed matrix \(K_E\). Define an exact real map \(I+\Delta\) on a true nonzero block \(G^{1/2}P_E\) by sending it to \(G^{1/2}Y_E\,|\lambda_c|^{1/2}|K_E|^{-1/2}\); on true kernel use identity. The angular correspondence and common signed relative magnitudes make it near identity. Direct substitution yields \(D_Y\Lambda D_Y^T=(I+\Delta)\mathcal H(I+\Delta)^T\) exactly. Witness need not be numerically printed.

## 5. Actual bit work, exact representations and limits

Preprocessing uses one ordinary SPD whitening of \(M+C^TC\), the deterministic known-full-row-rank whitening of \(DD^T\), compact products (1)–(4) and a constant number of ordinary short-grid high-relative symmetric SVD/eigensystem passes of signed embeddings \(T\), all order \(O(n)\). If \(H\) nonsingular then \(A_L,B_L,J_L\) all nonsingular (see (3)), so the embedded \(T\)'s all nonsingular and deterministic. Otherwise exact ranks and inertia via the prior certified Las Vegas rank machinery. No determinant of a compact arbitrary-exponent operator is used. Known integer/fixed-grid inputs to the spectral passes have heights \(O(b+p+\log^2 n+\log(1/g))\) up to logarithmic guards. The inverse operations in represented rational matrices \(R,K,\mathcal U^T\mathcal U\) are uniformly well conditioned, so computing approximate bounded evaluations to the ordinary guard precision is near-MM and no exact rational denominator expansion is needed. The exact formulas themselves are the specified finite representation. All ordinary rotations, projector products and comparisons use short working precision, with cost as §3. Every actual integer/dyadic whitening bank has total variable-height bit bound from the public adaptive theorem. Bounded products \(U=T X_T\) are actual compact; evaluating bounded \(V_T=X_T D_T\) uses scale-adjusted per-column reading as in that proof. The physical \(X L V_1\), kernel projectors, compact scalar reciprocals and sign/rotation factors are retained as a constant-depth exact expression, not expanded into long coordinates. Their storage is soft-\(O(n^2(b+p+\log(1/g)))\) bits and all operations in this declared interface are charged. No separately rounded elementwise relative physical coordinates or general inverse-pencil output complexity asserted.

Numerical eigenvalue labels only are compact (or exact represented scalar quotients). No dependence on original numerical condition beyond ordinary input bits, and no use of huge common exponents, uniform long-word rational matrices or generalized exact determinant coefficients. Admitted published [SODA25 arithmetic exponent](https://arxiv.org/abs/2404.16349) \(2.371339\) and the named late-Nov/Dec26 [all-ring \(9/4\) upper](https://github.com/selanavot/omega_le_nine_quarters_all_rings) give their respective bit exponents with fixed slack, not a new unconditional matrix multiplication exponent.

## 6. Reproduction

The finite exact rational checker independently builds symmetric signed definite pencils with severe scales, mixed signs including reciprocal pairs, zero modes, and non-axis true generalized eigenframes. It checks the graph identity, exact rational projector construction, literal symmetric Schur embedding and its exact congruence, low-bank extraction identity, true relative pair forms, sign-projector compression counts, matched graph and G-normalized frames and literal signed relative congruence and paired residual. These finite controls do not implement or benchmark the asymptotic adaptive high-relative eigensolver. The exact finite controls and the theorem proof have received independent hostile review; see the replay.
