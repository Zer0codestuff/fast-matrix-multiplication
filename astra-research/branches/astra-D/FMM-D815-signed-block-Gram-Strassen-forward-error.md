# D815 — Certified signed-block forward-error base 4.551 + O(u) for ordinary Strassen

In the standard relative-rounding model with exact sign changes, no overflow/underflow and 7^L scalar products at size N=2^L, the same classical two-level macro as F303 (child orientations 0,3,2,3,2,1,1) obeys the actual **Frobenius-to-Frobenius forward-error** estimates
\[
 \|\widehat C-AB\|_F
 <17 u(4.585)^L\|A\|_F\|B\|_F\quad (0<u\le2^{-10}),
 \qquad
 \|\widehat C-AB\|_F
 <18 u(4.686)^L\|A\|_F\|B\|_F\quad (0<u\le2^{-8}).
\]
The independently certified asymptotic coefficient base in this error bound, as u→0, is ≤4.551+O(u). The guarantee does not require L u≪1. It is not a bound for max-entry-input normalization, a claim of achievable worst error, measured accuracy, or a specific FP8 model. The macro preserves the ordinary hierarchy and O(7^L) additions; no expanded arithmetic tape need be executed. The difference from the F303/F305 **absolutely expanded coefficient** method is to propagate already existing child forward errors through an exact signed block recombination, using a Hilbert-space Gram bound. It does not lower the exact injective norm of the positive F305 kernel.

## 1. Signed propagation via a factored Gram majorant

At one macro split A,B and the Frobenius dual output Z into arrays of 16 equal-sized blocks. Denote the signed left/right/output coefficient rows of product t by U_t,V_t,W_t and by A_t,B_t,Z_t the resulting exact linear combinations of blocks (including transposes if trace output order is used). The quantity controlling the propagation of independent **norm-bounded child matrix errors** is
\[
 \sum_t\|A_t\|_F\|B_t\|_F\|Z_t\|_F.
\]
Let P_A,P_B,P_Z be the Gram matrices of the block arrays in the Frobenius inner product. They are PSD with traces \(\|A\|_F^2,\|B\|_F^2,\|Z\|_F^2\); there is no assumption of independence or rank one. Write D=diag(a_t) with all a_t>0. Applying weighted Cauchy to separate the A term from the B,Z pair and bounding PSD traces by operator norms proves
\[
 \sum_t\|A_t\|_F\|B_t\|_F\|Z_t\|_F\le g \|A\|_F\|B\|_F\|Z\|_F,\qquad
 g^2=\lambda_{\max}\!\sum_t a_t^{-1}U_tU_t^T\;\cdot\;
 \lambda_{\max}\!\sum_t a_t(V_t\otimes W_t)(V_t\otimes W_t)^T.
\]
The pair trace is against \(P_B\otimes P_Z\), so bounding by the operator norm is valid for all block dimensions. Signs are retained in each coefficient outer product. For the pair operator the nonzero spectrum equals that of \(D^{1/2}[(VV^T)\circ(WW^T)]D^{1/2}\), where V and W are row coefficient tables and ◦ is entrywise multiplication. To prove its maximum eigenvalue <s check the rational congruence \(sD^{-1}-(VV^T)\circ(WW^T)\succ0\), avoiding square-root arithmetic. The exact macro rational weights in the replay give upper bounds 11.687 and 36.685 for the pair and singleton top eigenvalues, respectively, and their product is \(<4.551^4\). Thus the signed macro factor g is bounded by \(4.551^2\). The one-level tail similarly gives \(g_1<5.197\). These are upper bounds for the signed Gram propagation, not exact maxima.

## 2. Account for all primitive rounding, including input and output transforms

Apply the actual two-level classical signed program as a macro around 49 recursive children. All local primitive additions are two-input; each input coordinate path through a macro has at most two rounded additions and each output path from one child at most six. For each fixed macro term and original input/output coordinate the nonzero coefficient follows a unique hierarchy path: the two digit coefficients specify the two nested block indices, and each signed local sum uses each of its contributions once. Thus standard product rounding yields entrywise bounds for the perturbed transforms, not relative-error bounds on the exact completed linear form. For any path of length d put \(\epsilon_d=(1+u)^d-1\); a product of d factors in [1−u,1+u] differs from 1 by at most \(\epsilon_d\).

Write \(\hat A_t=A_t+\Delta A_t,\ \hat B_t=B_t+\Delta B_t\) for the actual rounded inputs of child t. With \(A_t^+=\sum_i |U_{ti}|\,|A_i|\), and analogous B_t^+, Z_t^+, their Frobenius norm errors are bounded by \(\epsilon_2\|A_t^+\|_F,\epsilon_2\|B_t^+\|_F\). Let \(G=31\), a certified upper bound for the positive absolute coefficient kernel (its flattening is already <31). By applying the triangle inequality to each positive block combination first, \(\sum_t\|A_t^+\|\|B_t^+\|\|Z_t^+\|\le G\|A\|\|B\|\|Z\|\). Here and below all matrix norms without subscript are Frobenius. The same proof gives \(G_1=25/4\) for one level.

Let E_\ell bound the forward error of the depth-\ell macro recursion per \(\|A\|\|B\|\), with E_0=u for scalar multiplication. Fix any dual Z. There are exactly three groups of errors:

1. Exact signed reconstruction from the exact products \(\hat A_t\hat B_t\) instead of \(A_tB_t\). The terms \(\Delta A_t B_t+A_t\Delta B_t+\Delta A_t\Delta B_t\) give coefficient \((2\epsilon_2+\epsilon_2^2)G\).
2. Exact signed reconstruction of the recursive child errors at the actual inputs \(\hat A_t,\hat B_t\). The leading part uses the signed g bound on the unperturbed block norms and one uses G only for the terms containing an input perturbation. Its coefficient is \(E_{\ell-1}[g+(2\epsilon_2+\epsilon_2^2)G]\).
3. Actual rounded reconstruction rather than the exact reconstruction of the computed child outputs. Unrolling only its local signed addition paths gives an entrywise difference bound \(\epsilon_6\sum_t|W_{ti}|\,|\widehat C_t|\) in output block i. Since \(\|\widehat C_t\|\le (1+E_{\ell-1})\|\hat A_t\|\|\hat B_t\|\), the coefficient is \(\epsilon_6(1+\epsilon_2)^2G(1+E_{\ell-1})\). No independence or cancellation of the rounding factors is assumed.

Adding and taking the supremum over unit Z gives
\[
 E_\ell\le f E_{\ell-1}+\eta G,\qquad
 f=g+\eta G,\qquad
 \eta=(1+u)^{10}-1 .
\]
Thus \(E_\ell\le f^\ell [u+\eta G/(f-1)]\). For odd L use a single original Strassen level as the deepest tail, replacing E_0 by \(u[g_1+\eta_1G_1]+\eta_1G_1\) with \(\eta_1=(1+u)^5-1\), and repeat the same macro at \((L-1)/2\) depths. For uniform constants use \(g=4.551^2\) explicitly as an upper bound and \(\eta/u\) monotone on positive u. At u≤2^−10, f<4.585², the even prefactor is <17u and the odd initial scaled coefficient ≤(37+16)u, divided by 4.585 when expressing the statement as a power L. At u≤2^−8 the same rational test gives f<4.686² and prefactor 18u. The replay verifies both cases exactly.

## 3. Comparators and reproducibility

Foundations and prior recursive forward-error propagation: [Brent](https://maths-people.anu.edu.au/~brent/pub/pub002.html), [Demmel–Dumitriu–Holtz–Kleinberg](https://arxiv.org/abs/math/0603207), and [Ballard et al.](https://epubs.siam.org/doi/abs/10.1137/15M1032168). Nonuniform scheduling is prior, including [D'Alberto](https://doi.org/10.4236/alamt.2014.41002). [Dumas–Pernet–Sedoglavic](https://arxiv.org/html/2506.19405v1#S4) Eq. 91–92 optimize separate termwise-norm relaxations; the theorem here retains signed block forms in error propagation and treats perturbations separately. F305's absolute-kernel injective coefficient base approximately 4.894320749 for the very same macro is not contradicted; it is a different, more conservative error certificate. The finite-u constants above are improved bases, not pointwise domination for every tiny depth or a claim of the best possible error among all schedules. Initial primary literature search did not identify this particular signed Gram bound for this macro. No arithmetic exponent claim.

Replay verify_D815_signed_block_gram_forward_error.py, rational weights D815-signed-block-gram-rational-weights.json, certificate verify-D815-signed-block-gram-forward-error.json. Exact checks: 64+4096 Brent, 7+4 and 49+16 signed positive pivots, 4 and 16 positive absolute-flattening pivots, and both finite-u constants.
