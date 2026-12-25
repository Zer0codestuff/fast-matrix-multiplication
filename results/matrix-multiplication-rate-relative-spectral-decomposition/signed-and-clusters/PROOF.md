# Near-matrix-multiplication high-relative signed eigensystems and matched singular clusters of integer matrices

December 25, 2026. **Theorem (using the [adaptive radix-Schur whitening theorem](../core/PROOF.md) at the same bit exponent).** Let \(A\) be a real integer matrix of order or dimensions at most \(N\), each entry of at most \(s\) bits, and \(0<\epsilon<1/10\). Write \(b=s+O(\log(N+2))\), \(p=1+\lceil\log_2(1/\epsilon)\rceil\). For any admitted fixed-slack exact bounded-integer matrix multiplication exponent \(a\), in \(\widetilde O(N^a(b+p))\) actual bit work, one obtains the following.

* Complete high-relative SVD of arbitrary rectangular \(A\), with exact rank, common-scale compact dyadic singular approximations for clusters, actual short dyadic left/right frames, and matched forward accuracy on all the returned true singular clusters. The exact dyadic reconstruction is \((I+E_L)A(I+E_R)^T\), both errors of operator norm at most \(\epsilon\). Every nonzero singular value is relatively accurate.
* If \(A=A^T\), complete signed eigenspectrum and an actual short dyadic thin eigensystem \(\widehat V,\widehat\Lambda\), with exact inertia and exact zero multiplicity, each nonzero eigenvalue relatively accurate, all returned signed magnitude-cluster frames forward accurate, and
  \[
       \widehat V\widehat\Lambda\widehat V^T=(I+E)A(I+E)^T,\qquad \|E\|_2\le\epsilon.
  \]
  The nonzero thin columns have orthogonality defect at most \(\epsilon\); a full short approximate orthogonal frame including the nullspace may also be returned at the same exponent. This is a true congruence witness, not a spectral norm residual.

Full rank is deterministic; arbitrary rank uses Las Vegas exact rank/basis acquisition. Common-grid real dyadics scale to this statement. Frame accuracy is angular/orthogonal-subspace accuracy, not componentwise accuracy of every entry. Clusters are computed from the actual approximate magnitudes, have relative diameter at most \(\epsilon\), are separated in relative magnitude by a guard, and true matched cluster subspaces are determined by the ordinal intervals certified below. One may require resolution of all supplied relative gaps at least \(g>0\) by using \(p+\log(1/g)\) in the word budget. Repeated eigenvalues do not require individual vector identification. Exact rank zeros are not determined from a numerical tolerance.

Use the [core proof](../core/PROOF.md), the real sparse DoublePlusOne all-stage inverse-action expansion and the height count. This companion does not claim a new ordinary arithmetic exponent or a measured hardware result.

## 0. Prior art and exact dependency

[Dopico, Molera, Moro, An Orthogonal High Relative Accuracy Algorithm for the Symmetric Eigenproblem, SIMAX 2003](https://doi.org/10.1137/S089547980139371X) already obtains signed symmetric eigenvalues and vectors from a high-relative SVD followed by sign recovery. That general idea is classical; it is not claimed new here. [Slapničar and Veselić, Highly accurate symmetric eigenvalue decomposition and hyperbolic SVD](https://www.sciencedirect.com/science/article/pii/S0024379502005165) and the relative perturbation literature give high-accuracy eigensolvers from well-conditioned rank-revealing decompositions. Our claim concerns the full bounded-integer input actual-bit cost with no supplied rank-revealing factorization or condition promise, and a matched-cluster guarantee from the adaptive whitening algorithm. [Sobczyk, ICALP 2025, arXiv:2410.21550v2](https://arxiv.org/abs/2410.21550) gives near-MM deterministic finite-bit eigenvalues with normwise additive error; the required precision depends on the absolute scale of tiny eigenvalues if used directly. [Demmel–Luo–Schneider–Wang, arXiv:2506.03466v2](https://arxiv.org/abs/2506.03466) addresses arithmetic and communication costs of fast Jacobi sweeps. [Zhou–Tisseur–Webb, arXiv:2606.28069](https://arxiv.org/abs/2606.28069) analyzes relative separation in mixed-precision Jacobi with scaled conditioning. Fresh 2025–26 arXiv/GitHub searches did not locate the same unconditional finite-bit near-MM complete relative signed spectrum and matched cluster frames for arbitrary bounded-integer input. The preceding published integer relative SVD bound was exponent 2.831339 using published arithmetic (conditional 2.706); the independent new adaptive sparse-radix solver is the reason the exponent drops, not classical sign recovery alone.

We use the adaptive SPD whitening theorem on a short integer SPD \(G\). Its actual rounded bank \(X\) is on a common short fractional dyadic grid, potentially with large integer parts, \(D\) is a positive compact dyadic diagonal, and
\[
  \|X^T G X-I\|,\ \|(X D)^T X D-I\|\le \zeta
\]
for a chosen internal \(\zeta\). At each doubling height level, with actual high bank \(X_H\) and short raw complement \(Z\), its exact conceptual form is
\[
 S = B_H-C_H^T A_H^{-1} C_H
   = K^T (O^T G^{-1}O)^{-1}K,\qquad
 Y=Z-X_H A_H^{-1}C_H=G^{-1}O (O^T G^{-1}O)^{-1}K.
\]
Here \(A_H=X_H^T G X_H\), \(C_H=X_H^T G Z\), \(B_H=Z^T GZ\), \(Z_\perp=OK\) is the Euclidean orthogonal projection of \(Z\) onto the actual high span complement, \(O\) an exact isometry, \(K\) near identity. The bank is extended by a high-absolute-accuracy approximation to \(Y V_L\Lambda^{-1/2}\), where \(V_L\) is the selected local approximate symmetric eigenspace and \(\Lambda\) selected estimates. Each stage's \(S\) approximation has absolute accuracy as small as an inverse-polynomial factor times its current cutoff. The guarded height count and the real sparse DoublePlusOne inverse-action theorem allow all stages at \(\widetilde O(N^a(b+p))\), not merely early moderate-precision stages. The adaptive whitening proof establishes true spectral cut tracking, \(Y-Z\) small in ordinary norm, actual near-isometry of \(X D\), and relative low spectral congruence. Section 1 below supplies the internal cluster refinement from those same exact charts. The prior [deterministic finite-bit Hermitian eigensolver](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/763fb37734261ad0e9dc17b56b9110c869ee5ed9) supplies the bounded normwise eigensolver, polar/deflation and short-grid rounding kernels. The exact rank-basis and modular/Hensel centered lift routines are included in the independent adaptive proof. No high-precision entrywise Gram of the tall bank is needed.

## 1. Internal relative clusters in the actual adaptive stages

We explain this refinement separately because approximate singular values and a multiplicative backward witness alone are not a forward vector guarantee. Set a dyadic relative gap threshold \(g_0\le \epsilon^2/(C N^4)\); if a supplied gap resolution \(g\) is requested also take \(g_0\le g/C\). It may be smaller by any fixed polynomial factor. Run the adaptive whitening with internal tolerance \(\zeta\) inverse-polynomially small in \(N,1/g_0,1/\epsilon\), and its prescribed extra logarithmic squared guard per height level. Tighten this fixed guard so all the following chart errors are at most \(\xi\), where \(0<\xi\ll g_0^2\epsilon^2/N^C\). All additional bit precisions are logarithmic in \(1/g_0,1/\xi\); the bound on total column heights is unchanged.

At a stage, \(E\) is the exact true low spectral subspace of \(G\) below the previous cutoff. The adaptive proof gives an exact isometry \(U_E\) aligned to the actual high-span complement \(O\), with \(\|U_E-O\|\le \xi\), \(K\) near identity, and
\[
       S=L^T D_E L,\quad D_E=U_E^T G U_E,\quad \|L-I\|\le C\xi,
       \qquad \|Y-Z\|\le C\xi.                         \tag{1}
\]
For the first stage the high bank is empty; for later stages these estimates are precisely the low inverse compression and relative spectral tracking proof. All \(S\) eigenvalues match those of \(D_E\) by ordinal with relative error \(O(\xi)\). Normwise error of the actual local eigensolver on the selected high group is at most \(\xi\) times the current cutoff (after making internal constants sufficiently large). Previous cut gaps are at least inverse-polynomial in \(N\); no unknown inter-eigenvalue gap is used.

Within each selected group sort the actual positive eigenvalue magnitude estimates (square roots of the selected \(\Lambda\)). Split at each consecutive ratio larger than \(1+g_0\), and treat stage boundaries as additional splits. A cluster has at most \(N\) values and thus relative diameter \(O(Ng_0)\), including the rounding and the relative \(O(\xi)\) distortion to the true eigenvalues. All true cuts exist with the same ordinal counts: for an internal split take the midpoint in the gap of the actual local eigenvalue estimates (in squared units). For adjacent squared values on opposite sides, the relative gap \((\lambda_+-\lambda_-)/(\lambda_++\lambda_-)\) is at least \(c g_0\); values farther away are at least as separated. Choosing \(\xi\ll g_0\) preserves the true relative gap under the near-identity congruence and the local absolute error. At stage boundaries the adaptive safe cutoff gives relative gap at least \(c/N\) and the same argument applies. The final stage follows the same rule with its verified height floor.

Here are explicit subspace bounds. Along \(S(t)=L(t)^T D_E L(t)\), \(L(t)=I+t(L-I)\), write
\[
  S'(t)=T(t)^T S(t)+S(t)T(t), \qquad T=L(t)^{-1}L'(t).
\]
The cross-block entries of the derivative of a separated spectral projector at an exact orthonormal eigenbasis are, up to orientation,
\[
   \frac{\lambda_i T_{ij}+\lambda_j T_{ji}}{\lambda_i-\lambda_j}.
\]
The ratio of \(|\lambda_i|+|\lambda_j|\) to their gap is \(O(1/g_0)\) throughout the path; thus the Frobenius norm (and hence operator norm) of the derivative is \(O(N\xi/g_0)\). Eigenvalue multiplicity inside either side of the cut causes no issue: the projector derivative is the Sylvester cross-block formula, not a derivative of a chosen eigenvector. Integrating bounds the exact projector distance. The actual local eigensolver's absolute error contributes at most \(O(N\xi/g_0)\) after dividing by a gap at least \(c g_0\) times the cutoff. Taking differences of the two neighboring cut projectors gives the same order of bound for a cluster, including an endpoint of a stage. Alignment by the projection polar operation therefore gives a true isometry \(Q_C\) for the corresponding \(G\) spectral cluster such that, for the actual scaled physical bank \(V=X D\) restricted to its selected columns \(C\),
\[
 \|V_C-Q_C\|\le \rho,\qquad
 \rho = O(N^C \xi/g_0), \qquad
 \operatorname{spec}\big((Q_C^T G Q_C)^{1/2}\big)
  \subset [(1-\theta)d_C,(1+\theta)d_C],               \tag{2}
\]
where \(d_C>0\) is any compact representative magnitude of the cluster, \(\theta=O(N g_0+\xi)\). The last assertion uses (1) and the common cutoff parameter. For the first assertion, the local basis is aligned to the corresponding \(U_E\) restriction via the two projector bounds; \(Z\) is near \(O\), \(Y-Z=O(\xi)\); the actual selected physical columns, after multiplication by their retained \(D_i\), differ from \(Y V_L\) by the adaptive absolute rounding guard. This proves (2) for the actual bank rather than a hypothetical eigenbasis.

For clarity, these cluster refinements do not rotate or modify the high bank during whitening, do not introduce new height levels, and do not compute any true projector numerically. They only record blocks of the actual selected eigendirections. No precision proportional to a numerical condition number or to an absolute eigenvalue gap is added beyond the adaptive heights already spent. The whole cluster diameter and subspace errors are made small enough that \(C N(\sqrt{\theta}+\sqrt{\rho})\le\epsilon/100\) by taking the displayed polynomial guards with sufficiently large fixed powers.

## 2. Matched left and right singular frames; cancellation-safe execution

First assume \(A\) has full column rank, with \(G=A^T A\), a short integer SPD (double input width plus logarithmic summation bits). Use the adaptive whitening, and let
\[
         U=A X,\quad V=X D,\quad A V=U D                 \tag{3}
\]
be the actual mathematical products. Both \(U,V\) are near isometries. Compute actual \(U\) exactly on the common short fractional grid by reducing the possibly huge integer parts of \(X\) modulo a power of two greater than twice its scaled output bound: from \(\|U^T U-I\|\le\zeta\) each entry of \(U\) is bounded by 2. The centered lift recovers the actual bounded product, not an arbitrary unchecked modular residue. The output \(V\) is rounded to a short absolute grid after literal compact column scaling by \(D\); its exact mathematical version is kept in identities (2),(3). Extra rounding error at most a polynomial times the short-grid mesh is absorbed in \(\rho\). The materialized long \(X\) bank is paid for by the adaptive variable column-height ledger, and no full long-word product \(A X\) is performed.

For each true cluster \(Q_C\) of (2) put
\[
 B_C=(Q_C^T G Q_C)^{1/2},\qquad P_C=A Q_C B_C^{-1}.
\]
Then \(P_C^T P_C=I\), and these are the matched left and right true cluster frames (same rotation of corresponding ordinary singular vectors). They are proof witnesses; no square root on a tiny cluster or true projector is computed here. Since \(U_C=A V_C D_C^{-1}\), exact projection gives
\[
 P_C^T U_C=B_C Q_C^T V_C D_C^{-1}.
\]
Both \(B_C/d_C\) and \(d_C D_C^{-1}\) are within \(O(\theta)\) of the identity, and \(Q_C^T V_C\) is within \(\rho\) of the identity. Thus \(\|P_C^T U_C-I\|\le C(\theta+\rho)\), independent of the largest eigenvalue outside this cluster. Moreover the actual \(U_C\) is already a near isometry, so
\[
 \|(I-P_C P_C^T)U_C\|^2
  =\|U_C^T U_C-(P_C^T U_C)^T(P_C^T U_C)\|
  \le \zeta+C(\theta+\rho).
\]
Consequently \(\|U_C-P_C\|\le C\sqrt{\theta+\rho+\zeta}\). This uses the isometry of both physical banks, not an unstable multiplication of a vector-angle error by \(\|A\|/d_C\). The same proof handles singleton and degenerate clusters, with a common cluster basis.

Keep the actual short rounded \(U,V\) and replace all \(D_i\) in each cluster by its common compact representative \(d_C\). True singular values have relative error \(O(\theta)\), and block closeness to matched exact frames \(P=[P_C],Q=[Q_C]\) implies orthogonality and angular errors at most \(\epsilon/10\) by concatenation and the chosen guards. The actual rounded reconstruction \(\widehat U D_{\rm cl}\widehat V^T\) has an exact multiplicative witness: on the exact matched left space let \(I+E_L\) map \(P_C\) to \(\widehat U_C d_C B_C^{-1}\), and on the true right space let \(I+E_R\) map \(Q_C\) to \(\widehat V_C\); extend by identity on their orthogonal complements. These are near identity because the map on an orthonormal rectangular bank has operator norm bounded by the concatenated block errors. Since \(A=\sum_C P_C B_C Q_C^T\), the witness equality is exact. The witness is not needed as numerical output. Full row rank follows by transpose.

## 3. Signed symmetric eigenclusters by a bounded sign recovery

For nonsingular real symmetric \(A\), use \(G=A^2\), with \(X,U,V,D\) as in §2. Every magnitude cluster \(Q_C\) is invariant under \(A\), including opposite signs of the same magnitude. Write \(A_C=Q_C^T A Q_C\), \(B_C=|A_C|=(A_C^2)^{1/2}\), and \(J_C=\operatorname{sign}(A_C)=A_C B_C^{-1}\), a symmetric involution. In §2 the true matched left frame is exactly \(P_C=Q_C J_C\) because the two cluster matrices commute. Thus the short matrix
\[
       W_C=\operatorname{sym}(V_C^T U_C)
\]
approximates \(J_C\) in operator norm by \(C\sqrt{\theta+\rho+\zeta}\), plus the ordinary grid error. Compute it from the actual short rounded banks and symmetrize. Its positive and negative eigenvalues are separated by a gap close to two, even when the true eigenvalues of \(A\) are extremely tiny. No sign decision uses a tiny original eigenvalue estimate.

Use the admitted bounded normwise Hermitian eigensolver on \(W_C\) with extra ordinary precision logarithmic in \(N/\epsilon\). Separate the returned columns by sign of their eigenvalues; these signs have the exact inertia of \(J_C\) by operator perturbation. Projection alignment of the two separated sign subspaces gives an exact orthogonal \(O_C\) with positive and negative columns spanning the respective eigenspaces of \(J_C\), within \(O(\sqrt{\theta+\rho+\zeta})\) of the actual computed short rotation. Rotate the actual \(V_C\) by that computed matrix on an ordinary short grid, obtaining \(\widehat V_C\). Assign each positive/negative output of that cluster the common value \(+d_C\)/\(-d_C\). The true sign-and-magnitude cluster frame \(Q_C O_C\) is within the claimed angular error of \(\widehat V_C\), and all true magnitudes in that cluster are within relative \(\epsilon\) of \(d_C\). This is the bounded Euclidean sign-recovery step following the high-relative SVD, consistent with the classical symmetric SVD-based eigensolver.

For the exact congruence witness, split the true orthogonal frame into these signed clusters \(Z_J\) and write
\[
 A=\sum_J Z_J \,\sigma_J H_J Z_J^T,\quad
 H_J\succ0,\quad\operatorname{spec}(H_J)\subset[(1-\theta)d_J,(1+\theta)d_J],
 \quad \sigma_J\in\{-1,+1\}.
\]
Here \(Z_J\) need not itself diagonalize \(H_J\); it is an orthonormal cluster frame. Define the real map \(I+E\) on each cluster by
\[
        (I+E)Z_J=\widehat V_J\,d_J^{1/2} H_J^{-1/2}.
\]
The coefficient matrix differs from the identity by \(O(\theta)\), and \(\widehat V_J\) angularly approximates the aligned true frame. Concatenation gives \(\|E\|\le\epsilon/10\) with the actual rounding error included. Direct substitution yields the exact congruence identity, with eigenvalue signs and multiplicities preserved. This avoids inferring a symmetric backward congruence merely from an unsymmetric two-sided witness.

Additional work: compute \(V^T U\) with a single bounded short square matrix product (or just its diagonal blocks), symmetrize, then solve sign eigenproblems of orders \(c_i\), with \(\sum_i c_i^a\le N^a\). Applying each cluster rotation to \(N\) physical rows by square tiling costs \(O(N\sum c_i^{a-1})=O(N^a)\) for \(a\ge2\). All products use short ordinary grids and exact input integer arithmetic; the only scales \(D_i,d_C\) remain compact.

## 4. Arbitrary rank, exact range compression and signed relative transfer

For rectangular \(A\) of exact rank \(r>0\), use the exact rank/basis acquisition and compact reduction of the adaptive theorem: compute a short dyadic near-isometry \(Q\) spanning its actual rowspace, using the independent real sparse-radix whitening of the selected integer row Gram and centered modular lift. Write \(Q=Q_0 R\), \(Q_0\) the exact conceptual isometry and \(R=(Q^TQ)^{1/2}\) near identity; no numerical \(Q_0\) is formed. Compute \(B=AQ=AQ_0 R\) exactly as a compact ordinary-grid matrix using the verified selected-row/column cross identity and short-prime Hensel modulus to exceed twice the bounded integral result, not a long-word primality step. It has full column rank. Solve §§1–2 on \(B\) at the tightened guards and lift its right frames by the actual \(Q\), with short rounding. To transfer matched cluster spaces to \(A\), note that \(B^T B=R^T (Q_0^T A^T A Q_0)R\), so the relative projector path of §1 matches the same ordinal magnitude clusters provided \(\|R-I\|\ll g_0\). Select the whitening precision accordingly before running \(B\). For an exact aligned target right cluster \(C\) of \(AQ_0\), write its true restricted square root \(H_C\); for the corresponding cluster \(C_B\) of \(B\) write \(H_B\). Their magnitudes are all in the same \(O(\theta+\xi)\) relative band. Their matched exact left frames, \(P_A=AQ_0 C H_C^{-1}\), \(P_B=AQ_0 R C_B H_B^{-1}\), obey
\[
 P_A^T P_B=H_C C^T R C_B H_B^{-1}=I+O(\theta+\rho+\xi).
\]
Both are exact isometries, hence the same projection identity as §2 proves closeness on the left with no multiplication of Euclidean leakage by an enormous condition number. The actual right lift \(Q C_B\) is close to \(Q_0 C\). The cluster-wise multiplicative witness of §2 then applies to the actual lifted banks relative to \(A\).

For symmetric \(A\), choose independent columns \(C=A[:,J]\) of rank \(r\); their principal \(W=A[J,J]\) is invertible: in any true orthonormal range chart \(A=Q_0 K Q_0^T\), \(K\) is nonsingular and independence means \(Q_0[J,:]\) invertible. Thus \(A=C W^{-1} C^T\) literally. Whiten \(C^T C\) to obtain the exact short dyadic near-isometry \(Q=C X_C\) spanning range \(A\); compute it by the bounded centered lift. Form the symmetric compact matrix \(B=Q^T A Q\), which is exact and nonsingular. For low rank, clearing the short common fractional grid of \(Q\) gives the integer result
\[
  2^{2q}B=(2^qQ)^T C W^{-1} C^T (2^qQ).
\]
Its ordinary bound follows from \(\|Q\|\le2\) and the raw integer \(A\). Use short-prime verified inverse and Hensel doubling modulo a power exceeding twice this signed result bound, as in the adaptive CUR lift; exact compact products \(C^T(2^q Q)\), small center lift, and symmetric storage suffice. The bit bound of the adaptive theorem therefore applies, instead of a dense high-precision \(N\times N\) multiplication. For a known rank, the dense input bound can be refined to the same rank-dimensional \(r^a(b+p)\) plus short rectangular products and rank-basis acquisition; unknown rank uses the exact rank certificate. Full rank §3 is deterministic.

In the conceptual exact range isometry \(Q_0=Q(Q^TQ)^{-1/2}\), \(B=R^T A_0 R\), \(A_0=Q_0^T A Q_0\), \(R\) near identity. For a real symmetric indefinite congruence, each positive eigenvalue and each absolute negative eigenvalue is relatively preserved by near-identity \(R\): Sylvester inertia and minmax of signed Rayleigh quotients with the positive denominator \(R^{-T}R^{-1}\) give this directly. The same projector path as §1 applies across relative signed gaps, using the coefficient bound \((|\lambda_i|+|\lambda_j|)/|\lambda_i-\lambda_j|\); for opposite signs this is exactly one, and for same-sign separated magnitudes it is \(O(1/g_0)\). Thus the signed clusters of \(B\), selected with tightened guards, transfer by ordinal to \(A_0\), with aligned true cluster frames. Lift the actual computed frames by \(Q\) and round short. They are close to the corresponding \(Q_0\)-lifted true frames of \(A\), and all assigned signed magnitudes are relatively accurate. Section 3's cluster-wise witness applies directly on range \(A\), extending its near-identity map by identity on the kernel. Alternatively if \(\widehat B=F B F^T\), \(F\) near identity, then \(Q \widehat B Q^T=Q_0(R F R^T)A_0(R F R^T)^T Q_0^T\), with \(R F R^T\) near identity. The final rounded frame is obtained by another near-identity map using the thin full-rank frame's bounded pseudoinverse. Both prove a literal exact congruence of the dyadic output.

Return exact zero eigen/singular multiplicities from the rank certificate. If full approximate nullspace frames are desired, \(I-Q Q^T\) is an ordinary short approximation to the exact orthogonal kernel projector, with spectrum separated near zero/one. The admitted bounded deterministic range-deflation yields a short nearly orthonormal frame within the requested angle of the true kernel; this costs at most one extra \(N^a\)-scale bounded computation. Zero eigenvalue columns do not change the congruence witness. For rank zero, exact scan/certificate yields the zero output. No ordinary coordinatewise relative accuracy or signature stability under unstructured normwise perturbations is asserted.

## 5. Reproduction scope

The exact checker constructs mixed-sign rational eigenspaces at very disparate scales, literal integer matrices and a common short fractional grid for \(X\), checks centered recovery of \(A X\), actual rounded paired sign recovery from the bounded \(V^T U\) blocks (including internal rotations), and exact dyadic congruence witnesses on rational spectral fixtures. Additional integer 2-by-2 SPD/negative block pairs have analytic certified tiny irrational eigenvalue intervals and deliberately mixed sign clusters. These are finite controls of the postprocessing and bit guards, not a full implementation of the asymptotic adaptive inverse/whitening or eigensolver. The core algorithm has its separate proof and exact controls. Independent internal mathematical audits and exact cold replay passed.
