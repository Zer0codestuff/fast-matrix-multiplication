# D823 — Certified RMS forward error in a conditionally unbiased rounding model

Run the same **published** dyadic DPS48 matrix multiplication program as D818–D820, with its 284 local add/subtract/scale operations, at matrix size \(N=4^k\). Input matrices A,B can be arbitrary deterministic matrices. Assume normal-range binary arithmetic; signs and powers-of-two scaling are exact; and at each primitive rounded operation the relative perturbation has magnitude ≤u and conditional mean zero given the entire preceding computation. Use sequential ordering of the left maps, then right maps, then the recursive children in any fixed order, then output maps. Fresh stochastic rounding is sufficient but independent relative errors are **not** needed. This is not a deterministic round-to-nearest or a random-input hypothesis.

The following inequalities bound RMS forward error, times \(u\|A\|_F\|B\|_F\). The right column is a uniform bound on the RMS **of any one chosen entry**, not the RMS of the maximum entry.

| bound on conditional relative rounding u | \((\mathbb E\|\widehat C-AB\|_F^2)^{1/2}\) | \((\mathbb E|\widehat C_{ij}-(AB)_{ij}|^2)^{1/2}\) for each i,j |
| --- | ---: | ---: |
| 2^−10 | \(42(2.326)^{2k}\) | \(53(1.887)^{2k}\) |
| 2^−8 | \(42(2.328)^{2k}\) | \(53(1.887)^{2k}\) |
| 1/16 | \(33(2.633)^{2k}\) | \(51(1.941)^{2k}\) |

Small-u limiting level bases have exact certified upper bounds 2.326 and 1.887 in the stated norms. These are bounds, not measurements, no claim of matching lower bounds. The stated relative error parameter u is the supremum for the **chosen stochastic rule**, not necessarily the round-to-nearest unit roundoff of the same format (do not identify the last row with FP8 without checking the hardware rule). Normal-range assumptions are essential. Arithmetic/formula counts are unchanged, but random bit costs are not measured here.

## 1. Exact martingale envelopes for a linear SLP

Fix deterministic initial vector x, or condition on it. Replace each rounded addition by its exact addition followed by an additive innovation e_s. Exact scaling/signs produce no innovations. If the exact pre-round value at the s-th gate is \(\ell_s^T x+\sum_{j<s} b_{sj} e_j\), then by conditional centering the innovation sequence is orthogonal in L² and every e_s has mean zero. In particular
\[
 \mathbb{E} e_s^2\le u^2[(\ell_s^T x)^2+\sum_{j<s}b_{sj}^2\mathbb{E}e_j^2].
\]
The replay propagates the positive semidefinite quadratic-form envelopes \(M_s=u^2(\ell_s\ell_s^T+\sum_{j<s}b_{sj}^2M_j)\). An output linear form \(a_t^Tx+\sum_s d_{ts}e_s\) has centered error variance bounded by \(x^T(\sum_s d_{ts}^2 M_s)x\); its second moment includes the signed deterministic contribution \(a_t a_t^T\). The same statement applies entrywise to matrices of blocks. Exact variables are evaluated with the ordinary scalar execution order of the pinned SLP. Every PSD coefficient in these envelopes is multiplied by a nonnegative power of u², and every variance envelope vanishes at u=0. Thus its value divided by u² is Loewner-monotone, needed for uniform prefactors.

## 2. Condition at the three stages of one recursive macro

Condition on left input transform history before running the right transforms. Their exact outputs are A_t and B_t, and their computed outputs have respective centered perturbations ΔA_t, ΔB_t. All the right-side conditional first moment and second-moment envelope statements hold uniformly given the left history, since the right input is a fixed B in that conditioning. In particular the conditional expected product yields \(\mathbb E[\hat A_t\hat B_t]=A_tB_t\). For the second moment of the local input perturbation, use
\[
 \hat A_t\hat B_t - A_tB_t=\Delta A_t B_t+\hat A_t\Delta B_t.
\]
The cross expectation is zero, by conditioning on the left input history. The resulting squared term bound uses the variance of the left and exact squared norm of the right, plus the second moment of the left and variance of the right. Reconstruct these errors using the exact output operator; its squared norm is bounded by an exact eigenvalue cap or the exact squared norm of a single output row. That gives the additive parent input term.

Once all parent transforms are done, the child errors relative to products of their actual perturbed inputs are centered conditionally on the history immediately before their executions, by induction. They are martingale differences in the order of the child executions, even if the RNG is not independent in law. Conditional on the parent transforms, cross terms for **exact signed reconstruction of child errors** vanish, giving \(\sum_t \|W_t\|^2\,\mathbb E\|e_t\|^2\) for Frobenius output, or \(\sum_t W_t[x]^2\,\mathbb E|(e_t)_{ij}|^2\) for a fixed entry. This conditional sum is also orthogonal to the input-transform error computed before running the children.

Condition again on the computed child outputs. The output SLP is a linear map with centered rounding innovations by §1. Its summed (or single-coordinate) variance has PSD scalar envelope L(u) on the vector of child scalar entries at each position. This variance adds to the prior groups, by conditioning on the child histories. Write each computed child output as its exact product at the perturbed inputs plus its child error vector. Conditional centering and inter-child orthogonality eliminate cross terms; the exact products contribute an additive term bounded with \(\lambda_{\max}(L)\), and child errors put **only the diagonal entries \(L_{tt}\)** into their variance weights. Therefore the variance propagation weights are \(\|W_t\|^2+L_{tt}\) (or \(W_t[x]^2+L_{tt}\)), not the absolute dense W kernel.

## 3. Spectral certificates and recurrence

Let U_t,V_t be the signed input rows. The leading variance propagation uses the spectral norm of
\[
 \sum_t w_t (U_t\otimes V_t)(U_t\otimes V_t)^T ,
\]
where the weights w_t are those just stated. For nonzero u, exact expected squared input norm forms are \(U_tU_t^T + R_t(u)\) and \(V_tV_t^T+S_t(u)\). Bounding their contracted sum against the two PSD block Grams gives the same signed rank-one pair operator plus three PSD perturbation operators, each bounded by its trace. The signed pair spectral bound uses the small weighted term Gram, with exact positive rational pivots; no nonzero-u optimization enters the proof. At u=0 those eigenvalue bounds are 29.2067 for Frobenius output and 12.6298 for a fixed-entry maximum among the 16 top-level coordinates; take fourth roots for per-binary-level RMS. Exact rational positivity also bounds the output forcing spectral caps, after factoring u² out of its variance envelopes.

Take \(F(u)\) to bound macro variance propagation and \(H(u)\) the additive parent contributions. In the fixed-entry case maximize each bound uniformly over the 16 top-level output blocks (the lower-level chosen scalar position is arbitrary). If \(V_k\) is the corresponding normalized squared RMS error,
\[
 V_k\le F(u)V_{k-1}+H(u),\qquad V_0\le u^2.
\]
For \(u\le u_0\), use \(F(u)\le F(u_0)\) from Loewner monotonicity of the underlying polynomial matrices, with the exact certificate only evaluated at u_0; also \(H(u)/u^2\le H(u_0)/u_0^2\). The proof of the latter uses that every additive term contains at least one covariance envelope divisible by u² with PSD coefficients, and components are bounded by traces or spectral norms of PSD sums. One need not assume any monotonicity of rounding-up choices made by the eigenvalue scout. Solving this scalar recurrence gives normalized RMS at most
\[
 u\, F(u_0)^{k/2}\sqrt{1+\frac{H(u_0)}{u_0^2(F(u_0)-1)}} .
\]
Each displayed finite bound is from that formula, with a larger rational RMS prefactor and binary base.

## Matched model and replay

General martingale/variance analysis for stochastic rounding is prior: [Higham–Mary](https://epubs.siam.org/doi/10.1137/20M1334796), [Stochastic Rounding Variance and Probabilistic Bounds](https://epubs.siam.org/doi/full/10.1137/22M1510819), and [Error Analysis of Sum-Product Algorithms under Stochastic Rounding](https://epubs.siam.org/doi/full/10.1137/24M1710966) (including reused intermediates). The new comparison here is the signed block-Gram/martingale composition and exact RMS bounds for the pinned rank48 **matrix multiplication** DAG. [Xie et al.](https://arxiv.org/abs/2609.26077) use a different FP8 block model and coefficient proxy; the numbers are not a same-model comparison to their experiments or objective. The D820 deterministic bound itself requires no centering and remains useful separately.

Replay: verify_D823_DPS48_stochastic_rounding_variance.py and verify-D823-DPS48-stochastic-rounding-variance.json, using the same inert public SLP and exact mm identity as D819. Numerical eigensolvers select rational caps only; all PSD tests and rate constants are verified over the rationals. No stochastic sampling is used for any certificate.
