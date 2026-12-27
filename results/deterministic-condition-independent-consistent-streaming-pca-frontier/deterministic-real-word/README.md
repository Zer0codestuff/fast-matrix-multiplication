# Deterministic near-linear-rank, inverse-accuracy consistent streaming PCA by proximal FD

December 27, 2026.

**Theorem.** For any row-arrival stream of a real integer or Gaussian-integer \(n\times d\) matrix with entries bounded by M, \(1\le k<d\), \(0<\epsilon<1/2\), there is a **deterministic** algorithm maintaining actual rank-k orthogonal projectors \(P_t\) with
\[
L_t(P_t)=\|A_{:t}(I-P_t)\|_F^2\le(1+\epsilon)\operatorname{OPT}_t
\quad\text{for all }t,\qquad
\sum_{t=2}^n\|P_t-P_{t-1}\|_F^2
=O\left(\frac{k}{\epsilon}\log(2k)\log(2ndM)\right).
\]
It uses **one pass, \(O(d\min(d,k/\epsilon))\) real words**, standard exact spectral/orthogonalization primitives on small banks, no online-condition-number premise, random row sampling, random grid, or Gaussian shattering. The recourse guarantee is worst case (also for adaptive rows obeying the bound), not expected/high probability. All states are physical rank-k subspaces. No native hardware speed, finite-bit complexity, ordinary-MM exponent or independently matching lower asserted in this primary proof. Its underlying small-bank proximal update is a simple actual eigenspace operation, not a spectral projector perturbation theorem with a gap.

Direct comparator: Woodruff–Zhou, *Consistent Low-Rank Approximation*, [published ICLR2026](https://openreview.net/pdf/ddac2d3a5b9e7ab20f16ec1cdc1d07ff25d87aec.pdf), [2603.02148v1](https://arxiv.org/html/2603.02148v1), Thms1.2–1.4 reports \(\widetilde O(k^{3/2}/\epsilon^2)\) general integer-stream recourse, \(\widetilde O(k/\epsilon^2)\) with polynomial online condition, and a lower of \(\Omega((k/\epsilon)\log(n/k))\). We credit Appendix B/Lemma F.3 rank-deficit reset partition, ordinary [Frequent Directions, 1501.01711](https://arxiv.org/abs/1501.01711), and the [exterior potential](../real-word/README.md). No reliance on the earlier paper's exact common eigenspace assertion or on validity of phase-end lower for squared per-row recourse. The [random-band theorem](../real-word/README.md) used random bands and a noncommuting integrated log threshold bound to reach the reported target; this **strictly stronger deterministic algorithm replaces that entire mechanism** and removes its log d factor. Fresh current arXiv/GitHub/2025–26 searches on consistent PCA, proximal subspace tracking, deterministic recourse and FD do not reveal an equal-scope bound. We do not claim first use of proximal PCA (spectral maximization with linear overlap penalty is elementary); the new proof is tail-adaptive penalty, inherited relative overlap, and unified small/large leverage debit telescoping through literal FD shrink. The resulting bound is genuinely complexity-level and independent of spectral gaps.

## 1. Physical algorithm and adaptive penalty

Let \(C_t=A_{:t}^*A_{:t}\), \(T_t=\operatorname{OPT}_t=\sum_{i>k}\lambda_i(C_t)\), \(c_t=\lambda_k(C_t)\), with descending nonnegative eigenvalues. Set \(H=\max(2,2nd M^2)\). If \(T_t=0\) (rank at most k), maintain the exact true span plus padding dimensions to rank k, retaining at least k-1 old dimensions on new independent rows, total recourse ≤2k. Below rank 2k true covariance is available exactly as FD has no shrink; at rank 2k enter high phase permanently. In positive-tail phase use low rank-deficit stages \(\ell=2^j\) such that \(\ell\le\operatorname{rank}C_t-k<2\ell\) and \(\operatorname{rank}C_t<2k\), and a last high stage \(\ell=k\) thereafter. Empty stages ignored. At stage changes reset P to exact top-k of the current FD Gram F specified below, choosing inside true span if low stage. At most \(O(\log(2k))\) resets, each costs ≤2k. No cost-scale epoch resets needed.

Use actual deterministic FD with capacity \(b=\min(d,\lceil1000k/\epsilon\rceil)\). If b=d store exact covariance, no shrink. Otherwise maintain ≤b-1 nonzero rows before each incoming row, form literal pre-shrink Gram \(B_t=F_{t-1}+a_ta_t^*\), and when rank b subtract smallest eigenvalue \(\delta_t\) on all b nonzero eigen-directions. If rank smaller than b, no positive shrink is needed. Thus
\[
F_t=B_t-\delta_t D_t,\quad
\Delta_t=\sum_{i\le t}\delta_i,\quad
0\preceq C_t-F_t\preceq\Delta_t I,\quad
\operatorname{tr}(C_t-F_t)=b\Delta_t,\quad
(b-k)\Delta_t\le T_t.
\tag{1}
\]
Here D_t literal pre-shrink active-space orthoprojector, rank b whenever δ>0. Last inequality tests true optimal complement, whose trace debit from total trace is at most kΔ. So \(k\Delta_t\le\epsilon T_t/900\); exact covariance case Δ=0. Neither form B nor F needs a d-square dense matrix. \(F_t\preceq B_t\preceq C_t\), and \(C_t-B_t=C_{t-1}-F_{t-1}\).

For positive-tail times define true monotone scale
\[
m_t=\max\{T_t/k,\ \min(c_t,T_t)\}.
\]
It is nondecreasing by PSD monotonicity of sorted eigenvalues and tail sums. Actual computable estimates from FD:
\[
V_t=\operatorname{OPT}(F_t)+\operatorname{tr}(C_t-F_t),\quad
\widehat c_t=\lambda_k(B_t),\quad
\widehat m_t=\max\{V_t/k,\ \min(\widehat c_t,V_t)\}.
\]
Use accumulated exact squared input row norm to compute trace debit. Weyl and (1) imply \(T_t\le V_t\le T_t+k\Delta_t\le2T_t\), \(c_t-\Delta_t\le\widehat c_t\le c_t\). Consequently \(.99m_t\le\widehat m_t\le2m_t\): if max is T/k immediate; otherwise c≥T/k and delta is ≤.01 c, or min(c,T) ≤c and bound follows. Define
\[
\alpha_t=(\epsilon/1000)\max_{j\le t:T_j>0}\widehat m_j,
\quad
\epsilon m_t/1100\le\alpha_t\le\epsilon m_t/500 .
\tag{2}
\]
All penalty values positive and nondecreasing. Compute F_t,B_t,V_t before output; the required pre-shrink bank may be retained temporarily.

At a nonreset step choose **actual** P_t top-k eigenspace of the Hermitian PSD
\[
M_t=B_t+\alpha_t P_{t-1}.
\tag{3}
\]
In low phase restrict to true current span, exact and nested, so new P remains within it; M supported there and rank≥k. In high phase ordinary full ambient top space (if kernel padding required choose any deterministic basis extension). Always maximize the literal linear objective \(\tr M_t P\) over allowed rank-k orthoprojectors. Since \(P_{t-1}\) and all actual competitors belong to allowed domain, optimality compares proximal covariance exactly; the penalty biases overlap with old P, not a fictitious optimizer. Update stored FD to F_t and store new thin P frame. This algorithm has no oracle pretending to know true m_t or T_t: only \(\widehat m_t\) from small-bank spectra and true row-mass scalar. The stage test exact below rank2k; after high entry no rank detection of true C needed.

## 2. Inherited overlap: penalty of order min(c,T), not only T/k

Here is the central accuracy lemma. Suppose P=P_{t-1} is any actual rank-k \((1+\epsilon)\) approximate projector for true C_{t-1}. Let Q denote a true top-k projector of C_t, c=c_t>0, T=T_t>0. Then
\[
\operatorname{tr}P(I-Q)\le\min\{k,\ 2+7T/c\}.
\tag{4}
\]
Rank-one interlacing implies that old C_{t-1} has at least k-1 eigenvalues ≥c (for k=1 this is vacuous but sufficient). Let U be its entire old spectral projector ≥c, dimension h≥k-1. From \(C_{t-1}\succeq cU\) and old accuracy,
\(\operatorname{tr}U(I-P)\le(1+\epsilon)T_{t-1}/c\le(1+\epsilon)T/c\).
So \(\operatorname{tr}P(I-U)=k-h+\operatorname{tr}U(I-P)\le1+(1+\epsilon)T/c\).
Split current tail \(I-Q\) into orthogonal R_far and R_near in its true eigenbasis, with far eigenvalues <c/2 and near ≥c/2. Every eigenvalue below c/2 is automatically a tail label; near tail rank ≤2T/c. Since \(C_t\succeq C_{t-1}\succeq cU\), \(\operatorname{tr}R_{\rm far}U\le T/c\). Therefore
\[
\|R_{\rm far}P\|_F^2
\le2\|R_{\rm far}UP\|_F^2+2\|R_{\rm far}(I-U)P\|_F^2
\le2T/c+2[1+(1+\epsilon)T/c].
\]
Add near tail rank ≤2T/c and use ε<1/2, gives (4), including repeated eigenvalues and near-zero tails. Crucial that old covariance differs by **one actual PSD rank-one row**, not arbitrary time-varying input; the count k−1 is scalar interlacing, not a false common exact eigenspace statement.

Let \(a^*=\max(T/k,\min(c,T))=m_t\). Directly
\[
a^*\min(k,2+7T/c)\le9T :
\]
if max T/k, use k; otherwise multiply min(c,T) by second term. Since Q allowed in low (inside true row span) and high domains, (3) optimality gives
\[
\operatorname{tr} B_t(Q-P_t)
\le \alpha_t[\operatorname{tr}P_tP-\operatorname{tr}QP]
\le\alpha_t \operatorname{tr}P(I-Q).
\]
The bias \(0\preceq C_t-B_t\preceq\Delta_t I\) contributes at most kΔ_t to L_t(P_t)-T_t. Using (2),(4), total excess ≤\(9\epsilon T/500+\epsilon T/900<\epsilon T\). At resets exact FD optimum has error ≤kΔ_t; zero-tail phase exact. Thus accuracy holds by induction for **every** fixed or adaptive row sequence, deterministic.

The same proximal output has a stronger operator residual guard needed below. Since P_t top of B_t+αP and \(C_t\preceq B_t+\Delta_t I\),
\[
\|(I-P_t)C_t(I-P_t)\|
\le\lambda_{k+1}(B_t)+\alpha_t+\Delta_t
\le\min(c_t,T_t)+\alpha_t+\Delta_t\le2m_t .
\tag{5}
\]
Low restriction causes no issue outside true span (both input and M there zero). Reset top FD gives analogous with α=0. No claim accuracy for individual eigenvectors.

## 3. Physical FD defect and two leverage regimes

Let \(D_{t-1}^{err}=L_{F_{t-1}}(P_{t-1})-\operatorname{OPT}(F_{t-1})\ge0\), \(D^{pre}_t=L_{B_t}(P_t)-\operatorname{OPT}(B_t)\ge0\), and \(D_t^{err}=L_{F_t}(P_t)-\operatorname{OPT}(F_t)\). Use D_t only as analysis (avoid confusion with bank projector D_t in (1), which is denoted D_t^{bank} here). Uniform shrink never INCREASES this defect for ANY actual rank-k projector:
when positive δ and pre-bank rank b>k, \(\operatorname{OPT}(F_t)=\operatorname{OPT}(B_t)-(b-k)\delta_t\) by shifted ordered active eigenvalues (including new zeros). Also \(L_{F_t}(P)=L_{B_t}(P)-\delta_t(b-\operatorname{tr}P D_t^{bank})\). Hence
\[
D_t^{err}=D_t^{pre}-\delta_t\operatorname{tr}P_t(I-D_t^{bank})\le D_t^{pre}.
\tag{6}
\]
This handles old or new projector directions outside the shrinking row bank, including rank loss below k. No need force output to be supported inside FD rank after shrink.

At nonreset step let
\[
h_t=a_t^*(C_{t-1}+(T_{t-1}/\ell)I)^{-1}a_t\ge0
\]
be analysis-only true ridge leverage. Its regularizer ρ=T_old/ell ≤2m_old: in high stage ell=k; in low stage \(T\le(r-k)c<2\ell c\) and ρ≤T, so ρ≤2min(c,T). By (5) and rank-one matrix Cauchy, for old P,
\[
\|(I-P)a_t\|^2
\le h_t\,\|(I-P)(C_{t-1}+\rho I)(I-P)\|
\le 4m_{t-1}h_t .
\tag{7}
\]
Proof: aa* ≤ h_t(C_old+ρI), congruence by I-P and use rank-one norm; equality allowed. m_t true monotone.

Prox optimality (3) with ANY allowed rank-k competitor W says
\[
\frac{\alpha_t}{2}\|P_t-P\|_F^2
\le L_{B_t}(W)-L_{B_t}(P_t)+\frac{\alpha_t}{2}\|W-P\|_F^2.
\tag{8}
\]
This is just rank k trace identity \(k-\tr PP_t=\|P_t-P\|_F^2/2\).

Small leverage \(h_t\le1\): choose W=P. Since \(B_t=F_{t-1}+aa^*\), \(\operatorname{OPT}(B_t)\ge\operatorname{OPT}(F_{t-1})\) and by (7),
\[
L_{B_t}(P)-L_{B_t}(P_t)\le D_{t-1}^{err}-D_t^{pre}+4m_t h_t .
\]

Large leverage \(h_t>1\): a different **actual rank-k comparator** rather than treating huge row amplitude as a cost. Set \(S=\operatorname{span}(\operatorname{ran}P,a_t)\) of dimension ≤k+1 and let W be the top k of the compression of B_t on S. If S dim k, simply W=P. It retains k-1 dimensions of P in intersection hence \(\|W-P\|_F^2\le2\), and S contains full new row. The outside-S loss of B_t equals outside-S loss of old F, ≤L_{F_{t-1}}(P). Inside S the loss of top-k W is either zero or the smallest eigenvalue of k+1 compression, bounded by \(\lambda_{k+1}(B_t)\) by minmax. Thus
\[
 L_{B_t}(W)\le L_{F_{t-1}}(P)+\lambda_{k+1}(B_t)
 \le \operatorname{OPT}(B_t)+D_{t-1}^{err}+\min(c_t,T_t).
\tag{9}
\]
Both W and S are inside true current span in low stage, permitted. This works even if a huge row arrives in an entirely new direction or nearly inside old P, and does not require the solver to compute W; it is an existence competitor for the actual proximal update. Combining (8),(9),
\(\alpha_t\|P_t-P\|_F^2/2\le D_{t-1}^{err}-D_t^{pre}+m_t+\alpha_t.\)
Use (6) in both cases and (2) to conclude
\[
\|P_t-P\|_F^2
\le \frac{2(D_{t-1}^{err}-D_t^{err})}{\alpha_t}
     + \frac{C}{\epsilon}\min(1,h_t).
\tag{10}
\]
The potentially signed defect difference is ESSENTIAL: treating the prior relative defect as a fresh additive cost in every row would lose a factor k. The competitor (9) is what avoids any need to split a huge row into virtual substeps, or charge k per high leverage.

## 4. Telescoping and condition-free exterior ridge budget

Within each rank stage, first state s reset top F, hence \(D_s^{err}=0\). Since α_t nondecreasing, summation by parts gives
\[
\sum_{s<t\le e}\frac{D_{t-1}^{err}-D_t^{err}}{\alpha_t}
=\frac{D_s^{err}}{\alpha_{s+1}}-\frac{D_e^{err}}{\alpha_e}
+\sum_{s<j<e}D_j^{err}(1/\alpha_{j+1}-1/\alpha_j)\le0 .
\tag{11}
\]
No condition, gap or potential spread, and no reset when T grows. If no updates in stage ignore empty sum. All actual recourse nonnegative; negative terms can safely telescope.

For q=k+ell ≤old true rank in stage, \(e_q(C)\) positive elementary characteristic coefficient, derivative spectral weight
\[
\nabla_{\lambda_i}\log e_q(C)
=\frac{e_{q-1}(\lambda_{-i})}{\lambda_i e_{q-1}(\lambda_{-i})+e_q(\lambda_{-i})}
\ge \frac1{\lambda_i+T/\ell}.
\]
Because every q-subset of labels excluding i contains at least ell true-tail labels, \(\ell e_q(\lambda_{-i})\le T e_{q-1}(\lambda_{-i})\). This polynomial derivative valid at repeats by diagonalizing the matrix differential. Each principal minor under actual rank-one \(aa^*\) is affine by determinant multilinearity, so
\(e_q(C+aa^*)/e_q(C)\ge1+h_t\).
For integer Hermitian covariance this coefficient is positive integer (real Gaussian integer also integer), hence ≥1 and ≤H^q by trace. Using \(\min(1,h)\le2\log(1+h)\),
\[
\sum_{\text{nonreset in one stage}}\min(1,h_t)\le2q\log H .
\]
This explicitly proves the exterior budget, not a leverage-score result assuming moderate condition. Sum (10),(11) over stages and add zero-tail and stage transitions \(O(k\log(2k))\); claimed \(O((k/\epsilon)\log(2k)\log H)\). Every comparison is deterministic on the actual prefix, so no independence or probabilistic stream restriction. No random rounding or integrated log spectral perturbation needed.

## 5. Physical storage and scope

Store a thin pre/post FD bank, accumulated total mass and previous orthonormal k-frame. Compute (3) as Gram of stacked actual pre-bank with \(\sqrt{\alpha_t}\) times previous frame (sqrt in real-word exact spectral model). Its active dimension ≤b+k, or d if saturated. Form row Gram, diagonalize, recover actual top eigenspace and extend within allowed domain only if deficient. All matrices/frames O(d min(d,k/epsilon)) entries; low true span available because no FD shrink until rank≥2k or exact bank d. Maintain old/new states transient constant many such banks and no history. Actual output can be implicit physical projector in rank frame. We assert no particular exact-real spectral primitive complexity, native runtime, finite-bit storage (a separate compiler is needed because exponentially tiny low tails cannot store k high-precision columns), or lower. The deterministic one-pass recourse proof is independent of those issues and applies in the same theoretical FD spectral model as the [preceding random theorem](../real-word/README.md). This is a new elementary and implementable proximal covariance mechanism in place of randomized grid estimates.

Exact finite controls reproduce actual proximal-selected diagonal and rationally rotated two-dimensional spectra, arbitrary comparator bank/row leverage and missed-mass inequalities, FD defect under shrink including outside-active directions, and exact telescoping of a nondecreasing rational penalty. They verify the finite ingredients, not asymptotic claims in lieu of proof.
