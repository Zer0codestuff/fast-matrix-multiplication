# Deterministic strongly polynomial rational multiplicative eigendecomposition, logarithmic accuracy

December 27, 2026. **Both approximate eigendecomposition questions of Diakonikolas–Tzamos–Kane (STOC 2023, §8), now in their stated rational bit model.** This is a separate full-bit-model construction, not a claim that exact square-root operations preserve rational height.

Let \(A\) be any \(n\times n\) real rational symmetric or Gaussian-rational Hermitian positive semidefinite matrix, and \(0<\epsilon<1/2\) a rational accuracy. There is a deterministic algorithm returning nonzero mutually orthogonal *rational* vectors \(q_1,\ldots,q_n\) and nonnegative rational scalars \(a_1,\ldots,a_n\), such that
\[
  \widehat A=\sum_i a_i q_iq_i^*,\qquad
  a_i=\frac{q_i^* A q_i}{(q_i^*q_i)^2},\qquad
  (1-\epsilon)A\preceq\widehat A\preceq(1+\epsilon)A.       \tag{T}
\]
The exact nullspace is represented and every positive eigenvalue is approximated multiplicatively by the sorted Rayleigh quotients \(a_i q_i^*q_i\). All intermediate rational numerators and denominators have bit length \(\operatorname{poly}(n,b,\log(1/\epsilon))\), where \(b\) is the maximum input numerator/denominator bit length (including the accuracy input). The number of elementary field/integer arithmetic operations and comparisons is \(O(n^5\log^2(2n/\epsilon))\), using only classical matrix operations and the explicit common-denominator inverse construction below. A standard fraction-free cubic inverse can replace its quartic inverse routine, but the stated bound does not require that replacement. No square-root evaluation, input-exponent search, randomness, gap promise, condition number, or fixed-length floating representation is used. Even the unreduced rational representations can use polynomial bit sizes.

**Direct named prior.** Diakonikolas, Tzamos and Kane, *A Strongly Polynomial Algorithm for Approximate Forster Transforms and its Application to Halfspace Learning* ([arXiv:2212.03008v1](https://arxiv.org/abs/2212.03008), STOC 2023), pp.3,26–27 and 48: Proposition 4.1 gave randomized multiplicative PSD eigendecomposition with poly(d/epsilon) arithmetic on numbers of polynomial bit length. Their §8 explicitly asks whether this subroutine can be made deterministic, and whether its dependence on accuracy can be polylogarithmic. Their definition of strongly polynomial permits only elementary rational arithmetic and requires polynomial intermediate bit sizes. It expressly does not permit evaluating square roots to normalize vectors (p.26). Theorem (T) answers both questions in this model, and gives exact orthogonal non-unit vectors, just as their formulation permits. Their §8 footnote 2 explicitly identifies approximate eigendecomposition as the only source of randomness of their original Forster transform algorithm, so this routine is also a deterministic replacement in that framework. **The separate outer Forster/frame-scaling questions were already answered more strongly by Dadush–Ramachandran, *Strongly Polynomial Frame Scaling to High Precision* ([arXiv:2402.04799v1](https://arxiv.org/abs/2402.04799), SODA 2024), Theorem 1.3.** Their method is deterministic for general frame marginals, has logarithmic accuracy dependence, and §1.2 explicitly replaces DTK's full approximate eigendecomposition by a much coarser estimate of a sum of small eigenvalues. In particular that algorithm does not yield Theorem (T). We make NO novelty claim for deterministic or high-precision Forster transformation itself; the new result is the independent full multiplicative eigendecomposition subproblem, not frame scaling.

Direct primary 2025–26 comparison: Sobczyk, [arXiv:2410.21550](https://arxiv.org/abs/2410.21550), ICALP 2025, gives deterministic fast **additive normwise** Hermitian decomposition in the square-root Real RAM and finite-precision tridiagonal algorithms. Scaled-condition high-relative Jacobi/mixed precision [arXiv:2606.28069](https://arxiv.org/abs/2606.28069) and the classical high-relative-accuracy rank-revealing factorization literature do not provide this strongly polynomial arbitrary-rational bit guarantee. Current direct arXiv/GitHub searches for the DTK §8 questions, strongly polynomial deterministic multiplicative eigendecomposition, and logarithmic accuracy found no same-scope solution through Dec. 27, 2026. The companion [near-MM relative PSD EVD](../psd-real-ram/README.md) is a square-root Real RAM result explicitly excluding the rational-height issue. The new mechanism is simultaneous tapered spectral banks from the ORIGINAL matrix, weighted global triangular orthogonalization, and short rational metric-preserving local rotations. It is not a finite-word reimplementation of the preceding balanced recursive graph split, which alone could multiply bit heights down the recursion. No ordinary MM exponent, practical runtime, or uniform fixed machine precision claim is made.

## 1. Find every positive spectral scale without exponent searches

The zero case is trivial; the scalar case also needs no approximation. Write \(A\)'s spectrum in decreasing order, \(\lambda_1\ge\cdots\ge\lambda_r>0=\lambda_{r+1}=\cdots\), and \(e_j\) for the elementary symmetric functions (with \(e_0=1\)). Characteristic coefficients are computed by exact Newton identities from the first \(n\) matrix-power traces; all are rational and their signs detect \(r\). No eigenvalues are computed exactly.

For \(j\le r\), set \(u_j=e_j/e_{j-1}>0\). Extend each \((j-1)\)-subset by one missing top-j label, then count each resulting \(j\)-subset at most \(j\) times. Conversely delete one label from the tail \(j,\ldots,n\) of each \(j\)-subset; no \((j-1)\)-subset has more than \(n-j+1\) such extensions. Positivity (also for subsets involving zeros) gives
\[
   \lambda_j/j\le u_j\le(n-j+1)\lambda_j.                 \tag{1}
\]
Hence \(\lambda_j\in[u_j/n,n u_j]\) even if very small, repeated, or near the top value.

Put \(\theta=1/(100n)\). In each interval use ordinary arithmetic bisection with exact inertia of \(A-tI\). If at least \(j\) eigenvalues are strictly positive in this shifted form, set the lower endpoint to \(t\); otherwise set its upper endpoint to \(t\). Equality at the shift is allowed. Stop when upper/lower at most \(1+\theta\): \(O(\log n)\) tests suffice, since additive interval length initially at most \(n u_j\) and lower endpoint always at least \(u_j/n\). Thus a rational lower estimate \(x_j\le\lambda_j\le(1+\theta)x_j\) is obtained. Sort the \(r\) estimates decreasingly; the order-statistic inequalities preserve these same bounds against the sorted true spectrum.

For completeness, inertia is rational arithmetic with polynomial height and cubic operation count. Clear the shifted input denominators by a positive common scalar to get a Hermitian integer (or Gaussian integer) matrix \(M\). Eliminate consecutive invertible principal blocks of size one or two, choosing any nonzero diagonal pivot if possible. If every remaining diagonal is zero but some offdiagonal is nonzero, its 2-by-2 principal matrix has one positive and one negative eigenvalue. If all entries vanish, the remaining inertia is zero. Schur congruence proves the count. One can implement these eliminations without denominator growth: for the eliminated index set \(I\) let \(\Delta=\det M_{II}\ne0\) (initially 1), and maintain \(B=\Delta S\) with \(S\) the exact remaining Schur complement. Every \(B_{ij}\) is a bordered minor of the fixed \(M\). For a diagonal pivot \(p\),
\[
 \Delta'=B_{pp},\qquad B'_{ij}=(B_{pp} B_{ij}-B_{ip}B_{pj})/\Delta .
\]
Its sign in \(S\) is that of \(B_{pp}/\Delta\). For a 2-by-2 pivot block \(J\), \(C=B_{JJ}\), set
\[
 \Delta'=\det(C)/\Delta,\qquad
 B'=(\det(C)B_{\bar J,\bar J}-B_{\bar J,J}\operatorname{adj}(C)B_{J,\bar J})/\Delta^2 .
\]
These divisions are exact integer divisions (on each real/imaginary part); the displayed formulas follow by block determinant and Schur complement. Thus all intermediate integers have ordinary determinantal height bounds, including sign changes of \(\Delta\). This handles every repeated or exact zero label and requires no eigengap or square root.

Partition the sorted positive labels into maximal consecutive groups by cutting after \(j\) whenever \(x_j\ge (1+10\theta)x_{j+1}\). For a group \(g=[a,b]\), write \(m_g=b-a+1\), \(s_g=x_b\), and denote its exact true spectral subspace by \(E_g\). The group lies throughout \([s_g,2s_g]\), since
\((1+\theta)(1+10\theta)^{n-1}<2\). Use **two group-local cuts**, not the midpoint of a potentially enormous inter-group gap:
\[
  t_-=(1-4\theta)s_g,\qquad t_+=(1+5\theta)x_a.            \tag{2}
\]
The group itself has eigenvalues in \([s_g,(1+\theta)x_a]\). If there is a lower adjacent group, its maximum is at most \((1+\theta)x_{b+1}\le [(1+\theta)/(1+10\theta)]s_g\le(1-8\theta)s_g\). If there is none, the only smaller labels are zeros. If a higher group exists, its minimum is at least \((1+10\theta)x_a\); otherwise there is no label above the top group. Thus both cuts have a gap of at least \(4\theta s_g\) on their relevant sides; for a missing group there is no exterior positive label to test. Both cut values lie in \([s_g/2,3s_g]\). Their images under \(f_s(t)=t/(s+t)\) have distance at least \(\theta/10\) from every normalized spectral value: by monotonicity it suffices to evaluate \(f_s\) at distance \(4\theta s\) from the cuts, using
\[
 |f_s(v)-f_s(t)|=s|v-t|/[(s+v)(s+t)].
\]
Use that a nonnegative near endpoint \(v\) and either cut are at most \(4s\), or that more distant \(v\) only improves the difference. This near-endpoint choice works even for adjacent scales with unbounded ratio.

## 2. Simultaneous rational filters with relative taper at both ends

For each group work **directly with the original \(A\)**:
\(F_g=A(A+s_g I)^{-1}\), a Hermitian rational matrix with spectrum in \([0,1)\). A bounded-gap rational sign filter is enough. Given a threshold \(c\in(0,1)\), let \(Z=F_g-cI\), and for a positive power of two \(K\) set
\[
 P_c=(I+Z)^K[(I+Z)^K+(I-Z)^K]^{-1}.                     \tag{3}
\]
The denominator is positive definite, and the commuting spectral calculus gives \(0\preceq P_c\preceq I\). For any spectral scalar \(z>0\), the complement scalar of (3) is at most \(((1-z)/(1+z))^K\le e^{-2Kz}\) (and the analogous statement for \(z<0\)). Choose
\[
 t=\epsilon/(10^5 n^3),\quad u=t/(64 n^2 2^n),
\]
and the least positive integer \(L\) with \(2^{-L}\le u/2\). Use the least power of two \(K\ge 100 L/\theta\). Both integers are found by doubling/halving and comparisons in \(O(n+\log(n/\epsilon))\) operations. In particular \(K=O(n(n+\log(n/\epsilon)))\), and only \(O(\log K)\) repeated matrix squarings are necessary in (3). For every normalized true spectral value from (2), the error of \(P_c\) relative to its scalar step indicator is at most \(u\). No gap depending on epsilon was needed.

Define the ACTUAL rational matrix for group \(g\) by
\[
  M_g=F_g(I-F_g) P_{f_{s_g}(t_-)}(I-P_{f_{s_g}(t_+)}).   \tag{4}
\]
All factors commute because all are functions of the same original \(A\). On its assigned spectral group, the eigenvalues of \(M_g\) lie between \(1/8\) and \(1/4\): the taper \(F_g(I-F_g)\) lies between \(2/9\) and \(1/4\) there, and both step factors exceed \(1-u\). On another positive group \(h\), the eigenvalues have magnitude at most
\[
    2u\,r_{hg},\qquad r_{hg}=\min(s_h/s_g,s_g/s_h).
\]
Indeed at least one step factor is at most \(u\), and the taper equals \(\lambda s_g/(\lambda+s_g)^2\le\min(\lambda/s_g,s_g/\lambda)\le2r_{hg}\) for \(\lambda\in[s_h,2s_h]\). On the exact nullspace (4) vanishes *identically*. Its total operator norm is at most \(1/4\).

We require actual rational column banks, not treating (4) as the exact spectral projector. On each \(M_g\) separately perform \(m_g\) greedy column pivots by selecting a column of maximal exact Euclidean residual norm squared from the previously selected span, keeping the raw orthogonal residual vector \(v_i\) (no normalization). All projections are rational: for a full-rank previous raw bank \(C\), use \(C(C^*C)^{-1}C^*\). Every pivot norm \(p_i\) is at least \(\sigma_{m_g}(M_g)/\sqrt n\ge1/(8\sqrt n)\), by singular-value minmax on the residual after fewer than \(m_g\) columns, and at most \(1/4\). Let \(C_g\) be the actual original selected columns. Their QR in analysis has upper triangular coefficient \(\operatorname{diag}(p_i)R_g\), with unit triangular \(R_g\) and all strict upper entries at most one in modulus by the greedy residual maximum at that step. The increasing-path expansion of \(R_g^{-1}\) yields \(\|R_g^{-1}\|\le m_g2^{m_g}\); hence
\[
 \sigma_{\min}(C_g)\ge(8 n^{3/2}2^n)^{-1}.             \tag{5}
\]
Let \(V_g\) be the conceptual normalized version of its actual raw greedy residual vectors \(v_i\), an orthonormal bank spanning the original selected columns. In any other exact spectral group \(h\), (4) and (5) imply
\[
     \|E_h^* V_g\|\le 16 n^{3/2}2^n u\,r_{hg}\le t r_{hg},       \tag{6}
\]
where \(E_h\) here also denotes any orthonormal basis matrix of its true space. To justify (6), projection of the selected column matrix to \(E_h\) has norm at most \(\|E_h^*M_g\|\) because column selection is a contraction. Any orthonormal basis of its full-rank span is \(C_g\) times a right factor of norm at most \(1/\sigma_{\min}(C_g)\). The dimension of \(E_g\) equals the number of columns. All banks live in the true range of \(A\).

## 3. Weighted global triangular orthogonalization controls the *relative* error

The preceding banks are not necessarily mutually orthogonal. Simply orthogonalizing arbitrary unweighted-accurate eigenbanks would destroy relative accuracy at tiny eigenvalues. We use both ends of the taper.

Within each true group rotate an exact orthonormal basis \(U_g\) so that \(U_g^* V_g\) is positive Hermitian (polar factor), possible because
\(V_g^* P_{E_g} V_g \succeq (1-nt^2)I\) by (6). Its singular/eigenvalues are in \([\sqrt{1-nt^2},1]\), so the within-group difference from identity has norm at most \(nt^2\le t\). Concatenate the conceptual normalized banks \(V\) and these exact true bases \(U\), both with groups in descending order. Define \(D=U^* V\). On these \(r\) coordinates let \(S\) be diagonal with the group scale \(s_g\) repeated. For indices \(i,j\) define \(r_{ij}=\min(S_{ii}/S_{jj},S_{jj}/S_{ii})\). Equations (6) and the within-group bound give entrywise
\[
      |D_{ij}-\mathbf{1}_{i=j}|\le t r_{ij}.             \tag{7}
\]
The weights satisfy \(r_{ki}r_{kj}\le r_{ij}\) by the triangle inequality for absolute differences of log scales (this is only a proof identity; no logs of scales are computed). For \(G=D^*D\), every diagonal equals one because the columns of \(V\) are normalized. The entrywise product expansion yields
\[
 |G_{ij}|\le (2t+nt^2)r_{ij}\le 3t r_{ij}
 \quad(i\ne j).
\]
Also \(\|D-I\|\le nt<1\), proving linear independence.

Let \(G=R^*R\) be Cholesky in analysis, \(R\) upper triangular positive diagonal. The entrywise Cholesky equations prove inductively
\[
   |R_{ij}|\le 8t r_{ij}\ (i<j),\qquad |R_{ii}-1|\le64nt^2\le t .
\tag{8}
\]
Indeed at row \(i\) the pivot square is \(1-\sum_{k<i}|R_{ki}|^2\ge1-64nt^2\ge .99^2\); the offdiagonal numerator has bound \((3t+64nt^2)r_{ij}\) by the weight triangle above, and division by that pivot gives (8). This uses no additional spectral-ratio dependence.

Since multiplying an entry with factor \(\sqrt{S_{ii}/S_{jj}}\) can never increase its weight beyond one, the Frobenius, hence operator, bounds are
\[
 \|S^{1/2}(D-I)S^{-1/2}\|\le nt,\quad
 \|S^{1/2}(R-I)S^{-1/2}\|\le 8nt .
\]
Inverting the latter by Neumann bound (for analysis) gives
\[
 \|S^{1/2}(DR^{-1}-I)S^{-1/2}\|
       \le 9nt/(1-8nt)\le10nt.                           \tag{9}
\]
The *actual algorithm* now processes the concatenated raw vectors \(v_1,\ldots,v_r\) from §2 in that order by exact rational Gram–Schmidt. Compute each residual independently using the projection onto the **original raw prefix bank** (not successively multiplying evolving projections). Positive scalar changes of columns leave the resulting normalized Gram–Schmidt vectors exactly unchanged. Thus their conceptual normalized matrix \(Q\) equals \(V R^{-1}=U D R^{-1}\). Both span the original range exactly. Their actual unnormalized squared norms are rational. Each original raw \(v_i\) had norm in \([1/(8\sqrt n),1/4]\), and the new norm is \(\|v_i\| R_{ii}\) with \(R_{ii}\ge .99\). By repeatedly doubling each rational raw vector as necessary, in \(O(\log n)\) scalar comparisons/arithmetic, fix its squared norm \(g_i\) in \([1,4]\) (allow upper endpoint). These scalings preserve all orthogonality and the conceptual \(Q\).

Let \(A_0=U^* A U\) be the exact block diagonal true-group form on its positive range. Then \(S\preceq A_0\preceq2S\). From (9),
\[
 \|A_0^{1/2}(DR^{-1}-I)A_0^{-1/2}\|\le15nt .
\]
Therefore \(Q^*AQ=(DR^{-1})^* A_0 (DR^{-1})\) lies between \((1-15nt)^2 A_0\) and \((1+15nt)^2 A_0\) by singular-value minmax. Put \(\beta=40nt\le\epsilon/100\). Both the actual compressed full form and its actual same-label block pinching \(B_0=\operatorname{blockdiag}(Q^*AQ)\) thus lie between \((1-\beta)A_0\) and \((1+\beta)A_0\). Consequently
\[
    \frac{1-\beta}{1+\beta} B_0\preceq Q^*AQ
       \preceq \frac{1+\beta}{1-\beta}B_0.               \tag{10}
\]
In particular every literal block compression, though generally not an invariant true subspace, has its spectrum in \([s_g/2,4s_g]\). All calculations up to this point use only rational arithmetic: the conceptual normalized \(Q\), true \(U\), square roots, and Cholesky \(R\) appear only in the proof. Notice that (10) is a relative comparison of actual forms; it is not merely a bound on offdiagonal entries in an approximate eigenvector basis.

## 4. Finish bounded-spectrum groups with short rational metric rotations

Work in one actual orthogonal but unnormalized raw group bank \(W\) after §3, with fixed diagonal metric \(G_0=W^*W=\operatorname{diag}(g_i)\), \(1\le g_i\le4\), and actual compression \(H=W^*AW\). Its conceptual normalized form \(G_0^{-1/2} H G_0^{-1/2}/s_g\) has spectrum in \([1/2,4]\). We never form its square roots. The exact rational squared normalized offdiagonal Frobenius energy
\[
     J=\sum_{i\ne j}|H_{ij}|^2/(g_i g_j s_g^2)
\]
is an observable. Take \(\zeta=\epsilon/100\); if \(J\le\zeta^2\) finish. Otherwise select a maximal normalized offdiagonal squared cell. For the selected 2-by-2 block (indices \(i,j\)), write its conceptual normalized entries as \(\alpha,d\) real and \(b=H_{ji}/(s_g\sqrt{g_i g_j})\) below the diagonal. The actual scalar \(|b|^2\) is rational, and \(|b|\ge\zeta/m_g\).

There is an exact small-angle unitary rotation for this 2-by-2 block of form
\[
  \frac1{1+\rho|w|^2}
   \begin{bmatrix}1-\rho|w|^2&-2\sqrt{\rho}\,\overline w\\
                   2\sqrt{\rho}\,w&1-\rho|w|^2\end{bmatrix},
  \qquad \rho=g_j/g_i\in[1/4,4],
\]
where \(|w|\le1\). Specifically set \(m=|b|>0\), \(d_0=d-\alpha\) and
\[
 p=\frac{-\operatorname{sgn}_+(d_0)\,2m}
          {|d_0|+\sqrt{d_0^2+4m^2}},\qquad
 w_*=\frac{b}{|b|}\,\frac{p}{(1+\sqrt{1+p^2})\sqrt\rho},
 \quad \operatorname{sgn}_+(0)=1.
\tag{11}
\]
Here \(|p|\le1\), so \(|w_*|\le2/(1+\sqrt2)<1\). If \(c\) and \(s\) denote the real cosine and signed sine, and \(b/m\) the phase, the rotated lower cell is \((b/m)[m(c^2-s^2)+(d-\alpha)cs]\); its zero is exactly \(p=s/c\) in (11). This proves the claimed rotation with the stated sign convention in both real and complex cases.

The algorithm instead computes a *short dyadic* rational (Gaussian-rational if complex) \(w\) satisfying \(|w-w_*|\le\zeta/(2^{15}n)\). This can be done without square roots in \(O(\log(n/\epsilon))\) arithmetic/comparisons on rational numbers. The signs in (11) use the exact rational \(d_0\). All inputs to (11) can be written using only bounded rationals \(\alpha,d,H_{ji}/s_g,g_i,g_j,|b|^2\), with absolute values bounded by 16, and square roots thereof. For the phase use \((H_{ji}/s_g)/\sqrt{|H_{ji}/s_g|^2}\). The positive denominators in (11) are bounded below by \(c\zeta/n\) since \(m\ge\zeta/m_g\); all other denominators are bounded below by absolute constants. Approximate bounded inputs by dyadic intervals by binary comparison, and each required nonnegative square root by bisection (compare squares of dyadic endpoints with rational bounds). Outward interval evaluation of this fixed-length formula then gives an enclosure of \(w_*\) of width at most the desired error, using \(O(\log(n/\epsilon))\) bits of absolute precision. More explicitly, on the bounded inputs, rational additions and products multiply interval lengths by at most an absolute constant, inversion by at most \(C(n/\zeta)^2\), and square root maps interval width \(x\) to at most \(\sqrt{x}\); constant composition depth implies a fixed power of \(\zeta/n\) suffices for the input widths. Use a dyadic mesh of that precision for the output and outward dyadic bounds at each of these finitely many stages. This takes only \(O(\log(n/\epsilon))\) scalar midpoint tests per square root or rounding. It is important that the chosen \(w\) is on a dyadic grid of polynomial-logarithmic height, not an exact rational multiple of a previous possibly very tall matrix entry.

Apply the literal rational two-coordinate change on the raw bank
\[
       J(w)=\frac1{1+\rho |w|^2}
       \begin{bmatrix}1-\rho|w|^2&-2\rho\overline w\\
                       2w&1-\rho|w|^2\end{bmatrix}.    \tag{12}
\]
Direct multiplication gives \(J(w)^* \operatorname{diag}(g_i,g_j) J(w)=\operatorname{diag}(g_i,g_j)\) exactly. Thus right multiplication of \(W\) and congruence of \(H\) preserve the fixed metric \(G_0\), including literal orthogonality of all vectors. In conceptual normalized coordinates this is the exact unitary displayed before (11), with \(w\) in place of \(w_*\). On \(|w|\le2,\rho\in[1/4,4]\) its operator norm change is at most \(200|w-w_*|\) by the rational formula (each denominator at least one; or differentiate along the disk). The normalized compression has norm at most 4, so the resulting cell differs from the exact zero by at most \(1600|w-w_*|<\zeta/(2n)\le |b|/2\). The squared sum of all other affected offdiagonal cells to the two indices is preserved by the exact unitary two-coordinate rotation. Hence the total observable \(J\) decreases by at least \(2(|b|^2-|b'|^2)\ge(3/2)|b|^2\). For \(m_g\ge2\) this gives a factor \(1-1/[m_g(m_g-1)]\) reduction in each nonterminal step. Initially \(J\le16m_g\); after \(O(m_g^2\log(m_g/\epsilon))\) rotations it is at most \(\zeta^2\). A scalar group finishes immediately. No pivot small enough to require precision depending on the input exponent is ever used.

The final raw vectors in each group remain mutually and globally orthogonal, with the fixed \(g_i\); take their literal Rayleigh quotients \(H_{ii}/g_i\). The final normalized group's offdiagonal Frobenius norm is at most \(\zeta s_g\) and its Rayleigh diagonals at least \(s_g/2\), so its actual form lies between \(1-2\zeta\) and \(1+2\zeta\) times its literal diagonal in Loewner order. Combining with (10) under exact within-group congruences, or their conceptual orthonormal versions, proves (T) with ample margin: \((1+\beta)(1+2\zeta)/(1-\beta)<1+\epsilon/2\) and \((1-\beta)(1-2\zeta)/(1+\beta)>1-\epsilon/2\), as do the required reciprocals within \(1\pm\epsilon\). The reconstructed diagonal is literal, since no operation mixes groups after (10).

For \(r<n\) append a rational orthogonal basis of the exact kernel, with \(a_i=0\). One explicit construction avoiding numerical rank decisions: let \(p_r(z)=z^r-e_1z^{r-1}+\cdots+(-1)^r e_r\); the exact matrix \(p_r(A)/p_r(0)\) is the orthogonal kernel projector on the original coordinates. Select independent nonzero residual columns and rationally orthogonalize them (until the known dimension is reached). Every positive bank from (4) is perpendicular to these kernel vectors. The zero matrix is handled separately.

## 5. Arithmetic and intermediate-height ledger, with no numerical exponent budget

Here are details to avoid attributing a rational bit-cost claim to formal height-unbounded calculations. All rational matrices may carry a common positive integer denominator and Gaussian-integer numerator matrix; positive rational numbers and the two real components of other scalars likewise have explicit numerator/denominator representations. Clearing input denominators costs \(O(n^2)\) elementary integer multiplications and has height \(O(n^2 b)\). For an integer matrix \(M\) of entry bit height \(B\), its \(k\)-th matrix power has entry height \(O(k(B+\log n))\); determinants and bordered minors of order at most \(n\) have height \(O(n(B+\log n))\) by the permutation bound. These apply equally to Gaussian integers by a constant increase in height. Common-denominator additions/multiplications use explicit products of denominators, not pairwise additions with unnecessarily duplicated factors. No gcd oracle is necessary.

For any rational Hermitian invertible matrix \(N=M/D\), one elementary inverse routine used here computes \(e_1(M),\ldots,e_m(M)\) by the exact Newton identities
\[
   j e_j(M)=\sum_{k=1}^j(-1)^{k-1} e_{j-k}(M)\operatorname{tr}M^k.
\]
The division by \(j\) is exact in the integer ring, since the elementary coefficients are sums of principal minors. Then combine the powers in Cayley–Hamilton to get the integral adjugate divided by \(e_m(M)\) (and multiply by \(D\)). All powers have degree at most \(m\), all sums have polynomial height, and the time is at most \(O(m^4)\) operations. A real common denominator can be used since Hermitian determinants are real, and the inverse is Hermitian. This is just an elementary characteristic-polynomial/inverse identity, not a new determinant algorithm. The same Newton procedure computes initial characteristic coefficients from \(A=M/D\), with \(e_j(A)=e_j(M)/D^j\). It also gives the polynomial kernel projector in §4. Inertia uses the exact integer divisions and fixed-input bordered minors of §1. Bisection endpoints can be stored as \(u_j/n\) times a common dyadic coordinate on \([1,n^2]\); this adds only \(O(\log n)\) bits even without reductions. Independent sorted scales and cuts involve a constant number of rational additions/divisions and preserve polynomial height.

Each normalized shifted matrix \(F_g\) is formed from the original \(A\) by a constant number of common-denominator matrix operations and one inverse. The powers in (3) are computed by squaring integer numerator matrices and raising their common denominators to the same exponent, of degree \(K=O(n(n+\log(n/\epsilon)))\). Their sum and the final rational inverse have polynomial bit sizes by the preceding integer-power and inverse bounds; \(P_c\) and the original filter bank (4) require only a fixed number of further matrix operations. **Every filter uses the same original input \(A\); no previous filtered or compressed matrix becomes an input of another high-degree filter.** This is essential to the height bound.

Each greedy projection in §2 uses a prefix of one ORIGINAL bank (4), not previously generated residuals as independent columns; compute using \(C(C^*C)^{-1}C^*\) on that prefix. All possible prefixes have polynomial height independent of how many prior projection choices occurred. The raw local orthogonal residuals are a constant number of operations on that prefix. Collect them into a common denominator by a product over at most \(n^2\) entries if necessary. The global Gram–Schmidt in §3 again computes each projection from a prefix of this fixed collected bank, so it is only a second polynomial-height stage, not \(n\) successive height multiplications. Its exact resulting orthogonal bank is scaled by at most \(O(\log n)\) doublings per column. Kernel extraction is similarly one low-degree polynomial and projections onto its original selected columns.

In §4 the metric \(G_0\) and scale \(s_g\) are fixed throughout; each actual change (12) involves only their fixed rational entries and a *short dyadic* \(w\) of height \(O(\log(n/\epsilon))\). Each rotation therefore has a common denominator and integer numerator of height at most a fixed polynomial in the preceding height bound. A product of \(N_0=O(n^2\log(n/\epsilon))\) such rotations can use the product of their common denominators; its numerator height grows additively by at most the sum of those heights plus \(O(N_0\log n)\). The congruence of the compression can use the squared product, and likewise the physical basis update uses this same rotation product. Each candidate comparison or interval computation in (11) involves only this bounded-height current matrix and short scalar dyadic tests, a fixed number of products per subtest; its outputs are discarded except for the short dyadic grid values. Thus *all* integers and rationals involved, not just the end result, have polynomial height. This shows a polynomial ordinary bit-time bound in \(n,b,\log(1/\epsilon)\) using elementary integer arithmetic. It does not conflate such a bound with a near-MM bit exponent.

Operation count: initial Newton coefficients cost \(O(n^4)\); at most \(n\) sorted spectral estimates with \(O(\log n)\) cubic inertia calls cost \(O(n^4\log n)\). Each of at most \(n\) groups builds a constant number of rational inverses via the quartic routine and \(O(\log K)\) cubic squarings, for \(O(n^5+n^4\log K)\). A total of \(r\) greedy pivots, each using an inverse on an original selected Gram and ordinary projection, cost \(O(n^5)\); likewise global and kernel projections. Per local rotation, squared-cell scan costs \(O(m_g^2)\), updating the actual two rows/columns and raw vectors costs \(O(m_g+n)\), and short parameter preparation costs \(O(\log(n/\epsilon))\). Sum \(O(m_g^2\log(m_g/\epsilon))\) rotations across groups, giving no more than \(O(n^4\log^2(2n/\epsilon))\) arithmetic. The simple initial scalar searches are within the displayed global \(O(n^5\log^2(2n/\epsilon))\) bound. All these counts are independent of \(b\) and of the unknown condition or spectral spread.

**Consequence and limitations.** Proposition 4.1 of DTK is a high-probability approximate Loewner eigendecomposition with rational orthogonal *un-normalized* vectors; (T) replaces it deterministically without changing that relative interface or height hypothesis. By their explicit §8 footnote 2, no other step of their original approximate-transform algorithm is randomized. This supplies an alternative implementation of the original framework, not the first deterministic Forster transform. Dadush–Ramachandran's later deterministic high-precision frame-scaling algorithm ([2402.04799](https://arxiv.org/abs/2402.04799), §1.2 and §3) is the stronger outer-transform prior; it avoids the full EVD by using a coarse small-eigenvalue sum estimate. No new frame-scaling or learning-theory theorem is claimed. There is no claim to deterministic sample generation for the subsequent PAC learner.

The finite verifier checks actual integer Schur inertia, rational matrix sign filters and both-end taper, raw greedy and global orthogonal banks, weighted physical Loewner pinching and metric-preserving complex/real rotations with literal final reconstruction, including zero support. On full physical cases it chooses shorter filter powers only after checking directly the required actual bank spectral bounds on their known spectra, and independently tests the direct matrix sign formula at smaller degrees. Additional exact scalar sign tests check the production exponent bound, and actual metric rotations exercise nonzero complex as well as real pivots. These are exact finite algebra tests, not empirical certification of the asymptotic complexity or the external frame-scaling analysis.
