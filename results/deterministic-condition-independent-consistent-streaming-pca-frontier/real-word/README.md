# Near-linear-rank, inverse-accuracy consistent streaming PCA via monotone Frequent Directions

December 27, 2026.

**Theorem.** For any fixed one-pass row-arrival stream of an integer (or Gaussian-integer) \(n\)-by-\(d\) matrix with entries bounded by \(M\), \(1\le k<d\), \(0<\epsilon<1/2\), there is an online algorithm returning physical rank-\(k\) orthogonal projectors \(P_t\) such that at **every** prefix, for all choices of its random band offsets,
\[
\|A_{:t}(I-P_t)\|_F^2\le(1+\epsilon)\sum_{j>k}\sigma_j(A_{:t})^2.
\]
It uses \(O(d\min(d,k/\epsilon))\) real words, one pass, no row sampling, no matrix perturbation, and no spectral-gap or online-condition-number premise. Its expected total squared projector recourse is
\[
E\sum_{t=2}^n\|P_t-P_{t-1}\|_F^2
=O\left(\frac{k}{\epsilon}\log(2k)\log(2d)\log(2ndM)\right).
\tag{0}
\]
Hence with probability .99 the same order holds with an absolute constant factor. The bound also trivially caps at \(2k(n-1)\). The model is real-word storage with ordinary exact spectral/orthogonalization primitives, as in theoretical Frequent Directions. No finite-bit storage, native speed, deterministic worst-case recourse, arbitrary adaptive adversary, or new ordinary matrix multiplication exponent is asserted.

## 0. Direct comparison and novelty

Woodruff–Zhou, *Consistent Low-Rank Approximation*, [published ICLR 2026](https://openreview.net/pdf/ddac2d3a5b9e7ab20f16ec1cdc1d07ff25d87aec.pdf), [arXiv 2603.02148v1](https://arxiv.org/html/2603.02148v1), Theorem 1.3: their reported general integer-stream recourse is \(\widetilde O(k^{3/2}/\epsilon^2)\); even with polynomial online condition, Theorem 1.2 reports \(\widetilde O(k/\epsilon^2)\). Appendix B pp. 16–17 explicitly discusses the square-root-rank bottleneck of their method, and already uses the dyadic rank-deficit reset-cost partition, which we credit. Theorem 1.4 reports a lower \(\Omega((k/\epsilon)\log(n/k))\). Our upper attains that reported target up to logarithms, improving BOTH polynomial dependencies without requiring online condition. We do not rely on their claimed exact rank-one eigenspace intersection or on the validity of the reported lower (a phase-end squared-distance argument by itself does not establish a sum of squared per-row distances). A matching lower in the precise model is not proved in this packet.

An earlier preliminary analysis established \(\widetilde O(k/\epsilon^2)\) using an exterior-power potential, actual ridge samples and Gaussian-smoothed cutoff. This theorem **replaces the entire sampling and smoothing mechanism**, not just its proof, with one FD bank and one random geometric grid per epoch. Memory improves from the preceding real-word \(\widetilde O(dk/\epsilon^2)\) to \(O(dk/\epsilon)\). We credit the classical [Frequent Directions algorithm, 1501.01711](https://arxiv.org/abs/1501.01711), the earlier low-rank reset partition, ordinary operator monotonicity of log, and triangular truncation's elementary logarithmic Schur-multiplier estimate (proved in full below). Fresh 2025–26 arXiv/GitHub searches for consistent PCA, spectral threshold bands, online low recourse, and integrated spectral projectors found no equal-scope bound. No claim made for logarithmic optimality, finite-bit words, or native per-update measured performance.

## 1. Actual FD bank and condition-independent stage potential

Use notation \(C_t=A_{:t}^*A_{:t}\), \(T_t=\operatorname{OPT}_t=\sum_{j>k}\lambda_j(C_t)\), \(L_C(P)=\operatorname{tr} C(I-P)\) for orthogonal rank-\(k\) P. Put \(H=\max(2,2nd M^2)\). For \(r_t=\operatorname{rank}C_t\le k\), keep any rank-k space containing the exact row span. It can be updated retaining at least k-1 previous dimensions on each new independent row, costing at most \(2k\) overall and zero loss. Ranks increase at most one per row.

Maintain the deterministic FD PSD Gram \(F_t\) in thin factor form with capacity \(b=\min(d,\lceil 100k/\epsilon\rceil)\). If \(b=d\), keeping the exact covariance in factors is allowed, and all shrinks below are zero. Otherwise the bank has at most \(b-1\) nonzero rows before each update. Include the incoming physical row \(a_t^*\), and when bank has \(b\) active singular directions, subtract the smallest squared singular value \(\delta_t\ge0\) from all b squared singular values. Thus, for the actual pre-shrink range projector \(D_t\) of rank b when \(\delta_t>0\),
\[
F_t=F_{t-1}+a_ta_t^*-\delta_t D_t,\qquad
\Delta_t=\sum_{j\le t}\delta_j.
\]
When no shrink occurs set \(\delta_t=0\). Since each \(0\preceq\delta_t D_t\preceq\delta_t I\) and its trace is \(b\delta_t\),
\[
0\preceq C_t-F_t\preceq\Delta_t I,\quad
\operatorname{tr}(C_t-F_t)=b\Delta_t,\quad
(b-k)\Delta_t\le T_t.
\tag{1}
\]
For the last inequality, test \(I-Q_t\) with true optimal rank-k \(Q_t\), then subtract its at-most-\(k\Delta_t\) debit from the full trace; \(F_t\succeq0\). In the no-shrink exact case the desired bound \(\Delta_t\le \epsilon T_t/(90k)\) also holds. Below rank \(2k\) the bank is exact and gives true range and rank, since capacity exceeds \(2k\) or all of d. At the first rank \(2k\) mark entry to the last stage permanently; nothing needs identifying later exact rank.

Set \(V_t=\operatorname{OPT}(F_t)+\operatorname{tr}(C_t-F_t)\), using actual tail eigenvalues of \(F_t\) and the accumulated squared row norms. Since \(\sum_{j\le k}\lambda_j(C_t)\) exceeds \(\sum_{j\le k}\lambda_j(F_t)\) by between 0 and \(k\Delta_t\),
\[
T_t\le V_t\le T_t+k\Delta_t\le2T_t.
\]
Use its monotone envelope \(U_t=\max_{j\le t}V_j\), also between \(T_t\) and \(2T_t\). All this is deterministic from the input.

After the zero-tail phase split ranks as in the published reset-order argument: low stages \(\ell=2^j\) for which \(\ell\le r_t-k<2\ell\) and \(r_t<2k\), and a last high stage \(\ell=k\) if rank reaches \(2k\). Empty stages absent. In each stage choose cost epochs, first time s of a stage starts its first epoch; subsequently reset whenever \(U_t>2U_s\) or stage changes. At each epoch fix \(\rho=U_s/\ell>0\). At every time of that epoch,
\[
T_s\le U_s\le2T_t,\quad U_t\le2U_s,\quad
\rho\ge T_t/(2\ell),\quad \rho\le2T_t/\ell.
\tag{2}
\]
There are \(O(\log(2k))\) stages. The standard positive integer characteristic-coefficient bound gives \(T_t\ge H^{-k/(r_t-k)}\) when rank exceeds k: product of all positive eigenvalues is an integer at least 1, each of first k at most H, and remaining each at most \(T_t\). Thus in any stage \(H^{-k/\ell}\le T_t\le H\). Number of cost epochs in a stage is \(O((1+k/\ell)\log H)\).

Here is the stronger exterior potential from the preceding proof, stated completely. For \(q=k+\ell\le r\), \(\lambda_i\) the (sorted) spectrum of C, write \(e_q\) for elementary symmetric coefficient. Its derivative in eigenvalue i is \(e_{q-1}(\lambda_{-i})\). Every size-q subset excluding i still has at least \(\ell\) tail labels, so
\(\ell e_q(\lambda_{-i})\le T e_{q-1}(\lambda_{-i})\), where \(T=\sum_{j>k}\lambda_j\). Hence
\[
\nabla_{\lambda_i}\log e_q\ge (\lambda_i+T/\ell)^{-1}.
\]
The polynomial differential in a physical eigenbasis has these diagonal weights, even at repeated labels. Each principal minor under an actual rank-one update \(aa^*\) is affine in the update by multilinearity. Thus
\[
e_q(C+aa^*)/e_q(C)
=1+a^*(\nabla\log e_q(C))a
\ge1+a^*(C+(T/\ell)I)^{-1}a.
\tag{3}
\]
Because \(C\) is integer Hermitian, \(1\le e_q(C)\le H^q\) in its stage. On a nonreset step t in an epoch, (2) at the old time gives
\[
\begin{split}
\log\det(C_t+\rho I)-\log\det(C_{t-1}+\rho I)
&=\log(1+a_t^*(C_{t-1}+\rho I)^{-1}a_t)\\
&\le2\log[e_q(C_t)/e_q(C_{t-1})]
\end{split}
\tag{4}
\]
by order and \(1+2x\le(1+x)^2\). Sum only the nonreset steps, all increments nonnegative; over ALL cost epochs of one stage the true logdet charges total at most \(2q\log H\), even though temporary \(\rho\)'s differ. No online condition parameter.

## 2. Spectral projector recourse integrated over all thresholds

This is a noncommuting matrix bound, not an eigenvalue-only estimate. For positive definite \(A\preceq B\) of order m, set \(Q_A(u)=1_{[u,\infty)}(A)\), similarly \(Q_B\). We prove
\[
\int_0^\infty \|Q_B(u)-Q_A(u)\|_F^2\,du/u
\le 2\lceil\log_2(2m)\rceil[\log\det B-\log\det A].
\tag{5}
\]
Let \(U,V\) be actual unitary eigenbases, spectra \(\alpha_i,\beta_j>0\), \(Z=U^*V\). For any threshold u the squared projector distance equals
\(\sum_{ij}|Z_{ij}|^2|\mathbf1_{\alpha_i\ge u}-\mathbf1_{\beta_j\ge u}|^2\); expand traces and use both rows and columns of Z of norm one. Integrating gives \(\sum_{ij}|\log\beta_j-\log\alpha_i||Z_{ij}|^2\). Define \(W=U^*(\log B-\log A)V\): its entry is \((\log\beta_j-\log\alpha_i)Z_{ij}\). Define the sign mask \(S_{ij}\) by this real difference's sign, choosing either + or - at equality (that entry of W is zero). The integral equals \(\operatorname{Re}\langle W,S\odot Z\rangle_F\le\|W\|_*\|S\odot Z\|_2\). Log is operator monotone, e.g. by integrating the inverse-order resolvent differences over positive shifts. Therefore \(\|W\|_*=\operatorname{tr}(\log B-\log A)\).

To bound \(\|S\odot Z\|\), interleave sorted lists of old and new log labels in a single list of size \(2m\), old labels before new at ties, and embed Z as the matrix from new-list column positions to old-list row positions, zero otherwise. Its operator norm unchanged. Each positive-sign entry is in its strict upper triangle and each negative entry in its strict lower. Pad to power of two. Decompose the strict upper triangle into dyadic off-diagonal left-row/right-column rectangles: at each of at most \(\lceil\log_2(2m)\rceil\) levels these rectangles have disjoint row and column banks; their joint operator norm is the largest block norm, at most \(\|Z\|=1\). Sum the levels, and similarly lower. This gives (5) with no spacing or rank assumption. Ties cause no issue because W has zero entries there. All logs and this integral are analysis objects; the algorithm never computes matrix logarithms.

## 3. Actual band-constrained projectors and stable rounding

Fix \(\gamma=\epsilon/100\), \(R=1+\gamma\). In each epoch choose a single independent scalar \(v\) uniform on \([1,R]\); it is fixed for the epoch, not resampled every row. The infinite grid thresholds are \(b_j=\rho v R^j\) for all integers j. They split the positive line into half-open bands \([b_j,b_{j+1})\). Only the band containing a k-th eigenvalue and its two boundaries will ever be needed. The shift \(\rho>0\) is deterministic from the FD bank. The actual matrix with monotone spectrum within an epoch is
\[
B_t=F_t+\beta_t I,\qquad \beta_t=\rho+\Delta_t-\Delta_s.
\tag{6}
\]
In fact \(B_t-B_{t-1}=a_ta_t^*+\delta_t(I-D_t)\succeq0\). No virtual infinite-dimensional data or perturbation of input rows. The shifted eigenvectors are those of \(F_t\), and all inactive directions have common positive baseline \(\beta_t\). Let \(j_t\) be the band containing \(\lambda_k(B_t)\). Define nested projectors \(H_t=Q_{B_t}(b_{j_t+1})\), \(J_t=Q_{B_t}(b_{j_t})\). Then \(\operatorname{rank}H_t<k\le\operatorname{rank}J_t\); at a grid endpoint use the half-open convention (a true k-th label equal to a lower endpoint is in that band). Within any epoch \(j_t\) is nondecreasing by (6).

In low stages require additionally that output lies within the actual row span \(S_t^0=\operatorname{ran}C_t\), which is exact and nested, and replace \(J_t\) in the feasible constraint by \(J'_t=J_t P_{S_t^0}\). They commute since F is supported there; \(H_t\) is already in \(S_t^0\) (its boundary is strictly above the k-th eigenvalue, hence above scalar baseline); \(\operatorname{rank}J'_t\ge k\). In high stage simply \(J'_t=J_t\).

At epoch starts take a literal rank-k top projector of F on the feasible support; regardless of grid it lies between \(H_t\) and \(J'_t\). At other times round the prior output \(P\) to \(P'\) satisfying \(H_t\preceq P'\preceq J'_t\). Here is a constructive projector lemma. For any orthogonal \(H_0\preceq J_0\) with h=\(\operatorname{rank}H_0\le k\le\operatorname{rank}J_0\), and any rank-k P, take a \((k-h)\)-dimensional \(U_0\subseteq\operatorname{ran}P\cap\ker H_0\) (dimension lower from min-max of a linear restriction). Let \(P_1=P_{\,\operatorname{ran}H_0\oplus U_0}\). Then
\[
\|P-P_1\|_F^2=2(h-\operatorname{tr}PH_0)=2\operatorname{tr}H_0(I-P).
\]
Project U_0 into \(\operatorname{ran}J_0\cap\ker H_0\), and extend its image to dimension \(k-h\) in that space, obtaining \(V_0\). Set \(P'=P_{\,\operatorname{ran}H_0\oplus V_0}\). Since \(V_0\) contains the actual J_0 projection of U_0, the squared loss for this move is \(2\operatorname{tr}P_{U_0}(I-J_0)\le2\operatorname{tr}P(I-J_0)\). Hence by ordinary Frobenius triangle inequality followed by squaring,
\[
\|P-P'\|_F^2\le4\{\operatorname{tr}H_0(I-P)+\operatorname{tr}P(I-J_0)\}.
\tag{7}
\]
This construction uses exact intersection/orthogonalization and rank extension, not rounding a fractional matrix in expectation. When P already feasible the right side is zero, so it leaves it unchanged.

For actual old P satisfying old bands, in a low stage it lies in growing \(S_t^0\); thus \(\operatorname{tr}P(I-J'_t)=\operatorname{tr}P(I-J_t)\). Let new j be j_t. For high-boundary comparison \(Q_{B_{t-1}}(b_{j+1})\preceq H_{t-1}\preceq P\) since band index is nondecreasing. Thus \(\operatorname{tr}H_t(I-P)\le\operatorname{tr}H_t(I-Q_{B_{t-1}}(b_{j+1}))\), bounded by the squared distance at that same threshold. If j unchanged, lower-boundary term \(\operatorname{tr}P(I-J_t)\le\operatorname{tr}J_{t-1}(I-J_t)\). If j increased, let \(Q=Q_{B_{t-1}}(b_j)\preceq H_{t-1}\preceq P\) and \(\operatorname{rank}J_t\ge k\); then
\[
\operatorname{tr}P(I-J_t)\le \operatorname{tr}Q(I-J_t)+k-\operatorname{rank}Q
\le\operatorname{tr}J_t(I-Q),
\]
the latter identity after adding the rank difference. In particular both terms are bounded by the nonnegative contributions of two DISTINCT grid thresholds to spectral projector distance. This proves at every nonreset step
\[
\|P_t-P_{t-1}\|_F^2\le4\sum_{j\in\mathbb Z}\|Q_{B_t}(b_j)-Q_{B_{t-1}}(b_j)\|_F^2.
\tag{8}
\]
The sum is finite between extreme labels, and is analysis only.

## 4. Accuracy for EVERY grid (no probabilistic quality loss)

Top-k P_t contains the high bank and is contained in the high+current band; it is an actual k-space in those banks. Only mass within the one cutoff band can differ from an exact spectral optimum of F_t. In an eigenbasis of F, outside-band high and low coordinates are identical to the true optimum. Within the band let p be its number of top-k labels, q' its number of remaining labels, restricting to \(S_t^0\) in low stages. For any rank-p projector in the band the displaced mass
\(m'=\operatorname{tr}Q_{\rm top}(I-P_t)=\operatorname{tr}P_t Q_{\rm tail}\)
is at most \(\min(p,q')\). The spectral difference between any two band values of F is at most \(\gamma b_j\). Therefore the excess FD loss is \(\le\gamma b_j m'\). If q'=0 this is zero. Otherwise each nonselected exact band label has F eigenvalue \(f_i\ge0\) with \(f_i+\beta_t\ge b_j\); hence
\[
L_{F_t}(P_t)-\operatorname{OPT}(F_t)
\le \gamma[\operatorname{OPT}(F_t)+\beta_t\min(k,q')].
\tag{9}
\]
This is the crucial multiplicative-band relative accuracy; it charges the EXCLUDED tail labels, not k times the k-th eigenvalue. In low stages \(q'\le r_t-k<2\ell\), \(\Delta_t=0\), \(\beta_t=\rho\le2T_t/\ell\); so the bracket ≤5T_t. In high stage \(\ell=k\), \(\beta_t\le2T_t/k+\Delta_t\), \(k\Delta_t\le\epsilon T_t/90\), so bracket ≤4T_t. Finally \(L_{C_t}(P_t)-T_t\le L_{F_t}(P_t)-\operatorname{OPT}(F_t)+k\Delta_t\) since \(\operatorname{tr}(Q_t-P_t)(C_t-F_t)\le k\Delta_t\), using actual true optimal Q_t and (1). Thus total excess ≤\(5\gamma T_t+\epsilon T_t/90<\epsilon T_t\) at every time. The zero-tail phase is exact. This proof includes bands containing a huge multiplicity of zero FD eigenvalues and does not need unbiased sampling.

## 5. Integrating the moving FD bank without a dimension-d shift charge

The scalar baseline in (6) grows. If one used (5) naively on the full ambient space, the uniform shift of the nullspace could cause a d times baseline-ratio term. Avoid it as follows.

At one nonreset step, let \(S\) be the span of the old FD range and incoming row; both FD Grams supported there, by the literal FD shrink. Dimension \(m\le b\) (and ≤d in exact bank case). Orthogonal complement has only the old/new scalar baselines \(\beta_0,\beta_1\), nondecreasing. If NO grid threshold lies in \((\beta_0,\beta_1]\), every full-space distance in (8) equals its compression to S: below \(\beta_0\) both projectors are identity; above \(\beta_1\) both are supported in S. On the exceptional grid event simply charge the trivial physical recourse \(2k\), not d. Endpoints of the interval follow the inclusion convention and are measure-zero for a continuous offset.

For a nonnegative integrable function f on thresholds,
\[
E_v\sum_j f(\rho v R^j)
=\frac1{R-1}\sum_j\int_1^R f(\rho v R^j)\,dv
\le\frac{R}{R-1}\int_0^\infty f(u)\,du/u.
\]
In particular the probability of at least one threshold in the baseline interval is at most \(R/(R-1)\log(\beta_1/\beta_0)\) by expectation of the counting function. The grid and all FD matrices/epoch boundaries are independent: all those matrices are deterministic functions of the input, even though choices of P_t depend on the grid and history. No need for independence between adjacent P_t. Applying (5) to compressed \(B\)'s ordered by (6), and (8) on the good grid event, yields unconditional per-step bound
\[
E\|P_t-P_{t-1}\|_F^2
\le\frac{4R}{R-1}\,2\lceil\log_2(2d)\rceil
       \operatorname{tr}_{S}(\log B_t-\log B_{t-1})
+\frac{2kR}{R-1}\log(\beta_t/\beta_{t-1}).
\tag{10}
\]
For S dimension zero the compressed term zero. The right side bounds the entire event without conditioning any matrix law; even if band index leaps many levels the rounding lemma covers it. The compressed gap term exactly equals
\[
\Phi_t-\Phi_{t-1}+m\log(\beta_t/\beta_{t-1}),\qquad
\Phi_t=\log\det(I+F_t/\beta_t).
\tag{11}
\]
Indeed outside S the normalized F factors in the determinant are identity; the true compressed matrices have the same scalar baseline on the missing directions INSIDE S. m may vary every step, but \(m\le b\). Each compressed log difference nonnegative; \(\Phi\) alone need not increase. Summing (11) in one epoch s through e gives
\[
\sum_{t>s}\operatorname{tr}_{S(t)}(\log B_t-\log B_{t-1})
\le \Phi_e-\Phi_s+b\log(\beta_e/\rho).
\tag{12}
\]
In low stages the bank exact, no baseline increase, and \(\Phi_e-\Phi_s\) is exactly the true logdet increment from (4). In high stage, by PSD order \(F_e\preceq C_e,\beta_e\ge\rho\), \(\Phi_e\le\log\det(I+C_e/\rho)\); at s,
\[
\log\det(I+C_s/\rho)-\Phi_s
\le \operatorname{tr}(C_s-F_s)/\rho
=b\Delta_s/\rho\le2k
\]
using integration of the log derivative or \(\log(1+x)\le x\), (1), \(b\ge 100k/\epsilon\) when not exact, and \(\rho=U_s/k\ge T_s/k\). Exact bank case bias zero. Also
\[
b\log(\beta_e/\rho)\le b\,(\Delta_e-\Delta_s)/\rho\le 4k
\]
by \(T_e\le U_e\le2U_s\), (1), \(b/(b-k)\le2\) unless exact (then term zero). The second, exceptional-grid term of (10) telescopes with \(k\log(\beta_e/\rho)\le4k\). Thus HIGH stage adds only \(O(k)\) per epoch to the total true logdet charge. There are \(O(\log H)\) high-stage cost epochs from §1; in low stages these additions are exactly zero. Combine (4), (10)–(12), and \(R/(R-1)=O(1/\epsilon)\). Expected total nonreset recourse \(O((k/\epsilon)\log(2d)\log(2k)\log H)\). This holds for the actual rank-k updates, not a random fractional covariance.

## 6. Resets, physical implementation, scope

At rank-stage transitions and first positive-tail entry charge \(2k\), \(O(k\log(2k))\) total. Low cost-epoch resets have both projectors inside the CURRENT true row span of dimension \(k+s'\) with \(s'<2\ell\); two k-spaces in that actual support have intersection dimension at least \(k-s'\), so recourse ≤\(2s'<4\ell\). Each high reset costs ≤2k. Using §1 count of epochs, their sum \(O(k\log(2k)\log H)\); initial phase cost ≤2k. This is precisely where prior rank-deficit reset counting enters, not a false common exact eigenspace assertion after a rank-one update. Add (10) bound and use Markov on nonnegative total recourse for the .99 statement.

The algorithm stores the FD thin bank, its actual eigenbasis (within its support), previous physical k-frame, scalar mass/shrink/epoch data, and an extension basis as needed. Its top-cut high and low constraints require only the active bank eigenvectors. If the band lower boundary lies at or below baseline, lower projector is the full allowable domain; no explicit ambient nullspace matrix required. To form \(U_0\), compute the kernel of \(H_0^*P_{\rm frame}\) in k coordinates; to project/extend into \(J'_t\), use active-bank coordinates, or physical coordinate pivoting if full ambient allowable, or the exact row bank in a low stage. These are literal orthogonal bases using at most \(O(d \min(d,k/\epsilon))\) real words. Standard orthogonalization may be done by thin QR/SVD, and actual output basis per prefix need not be stored in full history. No \(\Theta(d^2)\) storage if \(k/\epsilon\ll d\).

The grid does not need to be materialized: every shifted eigenvalue ≥\(\rho\), maximal ≤\(H+\rho+\Delta_t\). Positive epoch-start \(\rho\ge H^{-k/\ell}/\ell\), so a finite band index range \(O((k/\epsilon)\log(2kH))\) suffices using ordinary geometric comparisons, or binary search with powers. We sample one scalar uniform in \([1,R]\) per epoch. No logarithm or cut-index oracle needed. No claimed numerical bit bound for exact eigenspaces, exact rank decisions or Gaussian-integer cases beyond their mathematical model. There is no sampling-failure event; accuracy holds for all band choices and recourse expectation is the only randomness. Both true input and FD spectral-gap zero allowed. The result is a foundational change to streaming consistency, not a new unqualified arithmetic or hardware speed claim.

Exact algebraic fixture verifies the finite proof ingredients (symmetric minors, actual noncommuting spectral threshold identities, rank-projector rounding, FD shrink, baseline correction, normalized determinant telescope and geometric bands); integral/log estimates and the expectation are analytic proof steps.
