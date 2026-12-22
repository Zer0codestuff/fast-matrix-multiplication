# D817 — Frobenius inputs, max-entry output: signed Strassen forward-error base 2.944 + O(u)

For the same classical two-level exact Strassen macro of F303 and D815, with N=2^L and the usual relative-rounding model (exact signs, no overflow/underflow), the **actual forward error** satisfies
\[
 \|\widehat C-AB\|_{\max}
 <17u(2.963)^L\|A\|_F\|B\|_F\quad (0<u\le2^{-10}),
 \qquad
 \|\widehat C-AB\|_{\max}
 <17u(3.020)^L\|A\|_F\|B\|_F\quad (0<u\le2^{-8}).
\]
The bound's certified base as u→0 is 2.944+O(u). It is about max-entry **output**, not max-entry input or the Frobenius output of D815. It preserves 7^L products and the standard nested primitive addition program. It is not a measured error, FP8 guarantee, optimality result, or pointwise comparison at every depth to every earlier polynomial prefactor. F303's 3.338301 base bounds a different intermediate, the absolute expanded slice operator; its exact absolute kernel is unchanged.

## Signed propagation per output coordinate

Fix one scalar entry in one output block x. The output coefficient of child t in that entry has magnitude w_t=|W_t[x]|. The linear forms defining A_t and B_t remain **signed**. Let P,Q be the Frobenius block Gram matrices of the two parent inputs, with traces ||A||²_F, ||B||²_F. Then \(\|A_t\|_F^2=U_t^T P U_t\) and similarly \(\|B_t\|_F^2=V_t^T Q V_t\). For any positive weights \(d_t\), normalize P,Q to unit trace and apply \(2\sqrt{ab}\le d_t a+d_t^{-1}b\). Thus
\[
 \sum_t w_t\|A_t\|_F\|B_t\|_F
 \le \frac12\left(\lambda_{\max}\sum_t w_td_t U_tU_t^T+
 \lambda_{\max}\sum_t w_t d_t^{-1} V_tV_t^T\right)\|A\|_F\|B\|_F .
\]
This bound applies to any block size, including correlated block vectors. No rank-one condition is imposed on the input Gram matrices. It is a convex positive-weight search after taking logs, but only fixed rational weights enter the proof. Separate weights are used for each of the 16 output blocks; zero w_t are omitted. The nonzero spectrum of each weighted signed frame is the Gram on its active rows after diagonal similarity; rational LDL of e.g. \(s\,\operatorname{diag}(1/(w_td_t))-U U^T\) proves the corresponding top eigenvalue <s. The resulting maximum of the bound is <2.944² for the two-level macro and <3.564 for the one-level tail.

## Lift to a full floating-point execution

Use the exact three groups of errors in D815 §2, now measured in absolute value at the fixed output entry. A child max-entry error is multiplied by |W_t[x]|. The two exact **signed** input block norms are bounded above by the preceding inequality. Bounds on terms with input transform perturbations or on local output recombination perturbation use the absolute slice operator instead: if \(A_t^+=\sum_i |U_{ti}|\,|A_i|\), then \( \|A_t^+\|_F\le\sum_i |U_{ti}|\|A_i\|_F\), and similarly for B. Hence \(\sum_t |W_t[x]|\|A_t^+\|_F\|B_t^+\|_F\) is at most \(\|E_x\|_{2\to2}\|A\|_F\|B\|_F\), with E_x the usual positive absolute coefficient slice. Exact LDL gives the uniform bound \(G=11.15\) for the macro and \(G_1=4.374\) for the single level. Also \(\|AB\|_{\max}\le\|A\|_F\|B\|_F\).

With g=2.944², \(\eta=(1+u)^{10}-1\), and E_0=u the same recursion is \(E_\ell\le(g+\eta G)E_{\ell-1}+\eta G\). This is an upper bound uniform over each individual scalar output entry, hence describes the maximum. The odd tail uses g_1=3.564 and \(\eta_1=(1+u)^5-1\). The roughly 3.02 finite-u base follows from \(g+\eta G<(3.020)^2\) at u=2^−8; monotonicity and the geometric-series formula give the two displayed rates and uniform prefactor. No cumulative relative error bound for the completed input linear form is assumed, and no independence of addition errors is needed.

## Comparison

The common algorithm and physical permutations are those of F303 and D815; the weighted signed certificates are only mathematical bounds, not extra operations. Earlier recursive error analyses include [Brent](https://maths-people.anu.edu.au/~brent/pub/pub002.html), [Demmel et al.](https://arxiv.org/abs/math/0603207), and [Ballard et al.](https://epubs.siam.org/doi/abs/10.1137/15M1032168); nonuniform Strassen schedules are prior (e.g. [D'Alberto](https://doi.org/10.4236/alamt.2014.41002)). [Dumas–Pernet–Sedoglavic](https://arxiv.org/html/2506.19405v1#S4) use termwise coefficient norms for their different comparison. We claim the stated signed bound on the named program, not the invention of Schur/Cauchy weighting or global priority on all normalizations.

Exact replay verify_D817_signed_max_entry_forward_error.py, weights D817-signed-max-entry-rational-weights.json, and output verify-D817-signed-max-entry-forward-error.json. They certify every active per-slice pair of signed spectra, all absolute-slice bounds, 64+4096 Brent coefficients, and both finite-u estimates with rational arithmetic.
