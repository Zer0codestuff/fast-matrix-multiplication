# F340 — The complete rank–conditioning frontier of every regular complex two-slice tensor

For a fixed regular pencil with complex slices, use fixed invertible transformations to write it as \((I_D,J)\), \(J\) in complex Jordan form. These transformations change the bias/amplitude constants but not exponents. The amplitude of a tape is its largest product of three Euclidean factor norms. At product cap \(R=D+s\), \(s\ge0\), define \(d_s\) to be the largest size of the \((s+1)\)-st largest Jordan block at any eigenvalue, with floor 1 (a missing block contributes nothing). **The optimum amplitude at tensor Frobenius bias \(\le\varepsilon\) is**
\[
       \Theta\big(\varepsilon^{-(d_s-1)/d_s}\big).
\]
At \(d_s=1\) there is a bounded exact tape, and below \(D\) there is a positive bias floor. In particular with native complex inputs and isolated componentwise RNE products, the exact minimax accuracy exponent is \(d_s/(2d_s-1)\) at each cap \(D+s\), by F327. This determines all intermediate product counts, not merely the border count (F325). It is not a statement for fully rounded linear stages, real input-only queries of complex tapes, or a dense-MM exponent improvement.

## 1. Uniform quantitative reduction from a tape to one diagonalizable baseline and a low-rank perturbation

This part holds over either native field. A taped approximant of \((I,J)\) has normalized nonzero output columns \(u_i\), input covectors \(v_i\), left-variable coefficients \((a_i,b_i)\), and amplitude \(\Gamma=\max_i (|a_i|^2+|b_i|^2)^{1/2}\|v_i\|\). Use at most \(R\) pairs. Fix once and for all \(R+1\) distinct real angles in a small bounded interval \([0,\theta_0]\) so \(I+\theta J\) is invertible there. If \(c>0\) is sufficiently small depending only on the finite set, a given normalized pair \((a,b)\) can have \(|a+\theta b|<c\|(a,b)\|\) at at most one candidate: two values bound \(|b|\) by \(2c\|(a,b)\|/|\Delta\theta|\), then bound \(|a|\) by the triangle inequality, a contradiction. This works even for complex pairs. Discard zero terms. Thus some candidate works for all terms simultaneously; products \(a_i+\theta b_i\) are nonzero and the values \(\mu_i=b_i/(a_i+\theta b_i)\) are uniformly bounded. The selected \(\theta\) may vary with the tape, but takes finitely many values.

For approximant slices \(M'_0,M'_1\), normalize on the right by \((M'_0+\theta M'_1)^{-1}\), uniformly bounded at small bias. We get \(UV=I\) and \(K=U\operatorname{diag}(\mu_i)V\), with unit columns of U, row norms of \(V\) at most \(C\Gamma\), and \(K=J(I+\theta J)^{-1}+O(\varepsilon)\). There are at least \(D\) remaining products due to the invertible first slice. Choose \(D\) columns \(U_0\) of U of maximum absolute volume. By Cramer each entry of \(U_0^{-1}U_1\) is bounded by 1 for the other columns. From
\[
 V_0+U_0^{-1}U_1V_1=U_0^{-1}
\]
every row of \(U_0^{-1}\) is \(O(\Gamma)\). Set
\[
 C=U_0\operatorname{diag}(\mu_0)U_0^{-1}.
\]
It is native-field diagonalizable; each of its \(D\) **individual** diagonal eigenline projectors has norm \(O(\Gamma)\), even with repeated eigenvalues. The actual \(K-C=(U_1\operatorname{diag}(\mu_1)-CU_1)V_1\) has rank at most \(s\). We do not assume that K itself has real spectrum when the ambient tape is real, or require \(K-C\) to be small. For the lower here, its bounded rank is enough. By the same estimate, its norm is \(O(\Gamma)\) for small bias to the fixed target. This is a quantitative refinement of the classical diagonalizability/low-rank correction formulation of the exact two-slice rank problem; [JáJá](https://epubs.siam.org/doi/10.1137/0208037), [Sumi–Miyazaki–Sakata](https://arxiv.org/abs/0808.1167) already solve the appropriate exact ranks.

## 2. Lower by a moving resolvent and s+1 independent approximate kernels

Suppose \(d=d_s>1\), witnessed by at least \(s+1\) Jordan blocks of size \(\ge d\) at \(\lambda\). The selected normalization sends \(\lambda\) to \(\zeta=\lambda/(1+\theta\lambda)\) and preserves its Jordan block sizes: the Möbius function has nonzero derivative there, or use its explicit inverse. Finite choices allow constants uniform in \(\theta\).

On any circle \(|z-\zeta|=t\le1\), the \((s+1)\)-st **smallest** singular value of \(zI-J(I+\theta J)^{-1}\) is \(O(t^d)\). In standard Jordan coordinates each of those disjoint blocks of size \(j\ge d\) has a vector \((1,w,\ldots,w^{j-1})\), \(w=z-\zeta\), of norm at least 1 and residual only \(w^j\) in its last coordinate. Their span satisfies the whole bound by disjointness. The fixed similarity to the Möbius normal form costs fixed factors. The target perturbation gives the analogous upper \(O(t^d+\varepsilon)\) for \(zI-K\). Its small-residual subspace of dimension \(s+1\) meets the kernel of \(K-C\) nontrivially; hence \(\sigma_{\min}(zI-C)\le O(t^d+\varepsilon)\).

Choose \(D+1\) equally spaced points on that circle; the mutual distance is \(\Omega_D(t)\). Each of the at most D native eigenline values of C can exclude at most one point from distance \(c_Dt\), and at a remaining point C has invertible resolvent with
\[
 \|(zI-C)^{-1}\|
 \le \frac{O_D(\Gamma)}{t}.
\]
(The competing spectra need not occupy the same scale.) Combining with the lower \(1/O(t^d+\varepsilon)\) and taking \(t=\varepsilon^{1/d}\) yields \(\Gamma=\Omega(\varepsilon^{-(d-1)/d})\). This part in fact gives the same lower for real tapes whose real target is complexified: the resolvent and singular values can be tested on a complex extension, without changing the rank/norm bounds already proved on the real tape.

## 3. Sharp complex upper, sharing each repair across distinct eigenvalues

At each eigenvalue choose the first s largest nontrivial blocks. Group them by their order position j; a repair group then contains at most one Jordan block for any eigenvalue. The restriction of J to each group is cyclic (coprime primary factors; the sum of last-coordinate cyclic vectors is cyclic). A cyclic matrix becomes diagonalizable with arbitrarily chosen distinct eigenvalues after adding one rank-one matrix: in a cyclic basis its shift columns are fixed and the last column parametrizes the coefficients of the characteristic polynomial, so replace that column by the desired one. Over the base field this is elementary companion interpolation, not a simultaneous rank-one change in each physical block separately. That produces a fixed baseline on each group with full diagonal tape plus one correction product on the y slice, and leaves all target coefficients of the group exact after subtracting the correction. There are at most s such products total, not s per eigenvalue.

Every unselected nontrivial block has size \(k\le d_s\). In its own coordinates replace it by \(J_k(\lambda)+\eta E_{k,1}\) with \(\eta=O(\varepsilon)>0\) small enough across all blocks. Its distinct eigenvalues are \(\lambda+\eta^{1/k}\xi_j\) with \(\xi_j\) roots of unity. The elementary Fourier/diagonal similarity expression (or F325) gives rank-one projector norms \(O(\eta^{-(k-1)/k})\). Size-one blocks stay exact. Combining groups and remaining blocks attains \(\Theta(\varepsilon^{-(d_s-1)/d_s})\) at \(D+s\) and \(O(1)\) when \(d_s=1\). This simultaneously recovers the classical complex exact-rank threshold, which is not the novelty. Fixed three-leg changes preserve the asymptotic conclusion, including norm equivalence in the F327 bridge.

## 4. Falsification and prior-art limits

The lower must choose an x-direction **before** normalizing the product eigenvalues; taking \(b_i/a_i\) unconditionally can be undefined or unbounded. It must take the \(s+1\)-th smallest singular value and intersect the rank-s correction kernel, not infer spectral closeness from a low-rank perturbation. The choice of \(t\) need not be small compared with the largest original block when the relevant survivor d is smaller. On the upper, repairing s independent copies **at each** eigenvalue with s products in total only works by grouping coprime blocks as above. Replay checks these algebraic points on materially different eigenvalues and includes the arbitrary real/complex angle lemma. [Low rank perturbation of Weierstrass structure](https://epubs.siam.org/doi/10.1137/050633020) concerns sizes after exact structured perturbations; this quantitative \(\varepsilon\)-versus-amplitude frontier and its actual-RNE consequence are distinct. [Vannieuwenhoven](https://www.sciencedirect.com/science/article/pii/S0024379517304901) studies sensitivity of individual decompositions via Terracini, not this minimax blowup. F325/F335 already cover the minimum-count exponent/special leading constants. No absolute novelty claim beyond the cited comparison, and no publication.

Reproduce via `python3 f340-replay/verify_general_complex_pencil_frontier.py`.
