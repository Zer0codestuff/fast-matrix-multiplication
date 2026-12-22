# F316 — Exact signed max-entry propagation rate for the public 48-product DPS formula

Use the real dyadic 4×4 48-product formula of [Dumas–Pernet–Sedoglavic, arXiv:2603.18699v3](https://arxiv.org/pdf/2603.18699v3), with its [pinned straight-line programs](https://github.com/jgdumas/Fast-Matrix-Multiplication/tree/8d3f4339cd01c78fb1e939777453395b7c935281/FMM-plinopt-codegen/data). At each recursion node permit a physical signed permutation independently on each of the row, inner and column index spaces, with the matched inverse changes on incident coefficient legs. The inputs always use Frobenius norms.

**Result.** In the signed child-defect propagation model (see below), the optimal exponential base per binary size level for **max-entry output is exactly \(8^{1/4}=1.6817928305\ldots\)**. In the same model for **Frobenius output** there is a simultaneous upper of \(32^{1/4}=2.3784142300\ldots\), with a lower of 2; no matching Frobenius lower is claimed. There is one deterministic orientation tree with the max-entry factor at 4-ary depth \(L\) at most \(D(L+1)(\sqrt8)^L\) and Frobenius factor at most \(D\sqrt{L+1}(\sqrt{32})^L\), for absolute \(D\). The max-entry lower is \((\sqrt8)^L\) for any such tree. The retained signs concern the exact block forms, not how the roundoff defects happen to be signed.

For either rate, choosing any slightly larger base yields a fixed exact macro with an actual deterministic forward-error upper \(C u b^{\log_2N}\) for all sizes and all sufficiently small \(u\). The same macro works for both prescribed larger bases. It uses exactly \(48^L\) products at \(N=4^L\) and \(O(48^L)\) linear operations. No error lower for actual floating point, no promised practical unit roundoff or feasible setup for an arbitrarily close base, and no new rank. This is stronger asymptotically than the fixed one-macro signed certificate D818 on this tape; it does not displace D820's explicit moderate-\(u\) guarantees.

## 1. Physical action and exact local frame table

Let \(u_t,v_t,w_t\) be the three DPS forms with trace convention \(x=(j,i)\) for \(w\). Write \(e_t=\|u_t\|^2\), \(f_t=\|v_t\|^2\), \(g_t=\|w_t\|^2\), with Euclidean vector norms. Pull back each form under the indicated permutations; its coefficients gain the product of the incident physical signs. Thus \(u_{ik}\) gains \(s_i a_k\), \(v_{lj}\) gains \(a_l b_j\), \(w_{ji}\) gains \(b_j s_i\). Exact component coefficients are unchanged after the matched transforms: each physical sign appears twice and the physical permutation bijections preserve every Brent closure condition. No separate sign per \(u\otimes v\) coordinate is used. The output SLP is physically ordered \(C_{ij}\), so transpose its coefficient indexing before the following trace tests.

**Entry singleton frames.** For each nonzero \(w_t[x]\) define \(\rho=e_tf_tw_t[x]^2/8\) and \(z=(2\rho+1)/3\). The two normalized rank-one atoms are
\[
 P_{x,t}=\frac z{e_t}u_tu_t^\top,\qquad
 Q_{x,t}=\frac{\rho}{z f_t}v_tv_t^\top .
\]
They are zero for an inactive product. We verify exactly \(\max e_t f_t w_t[x]^2=8\); thus \(0<\rho\le z\le1\) and both atom norms are ≤1. For a fixed output coordinate, the mean of their sums over the uniform orientation is diagonal: an unmatched row or column sign, or an unmatched inner sign, kills off-diagonals on either input. For \(P\) the diagonal is \(3/4\) if the first input row matches the output row, \(1/2\) otherwise. For \(Q\) it is \(31/48\) if the second input column matches the output column, \(19/48\) otherwise. The replay verifies both formulas by contracting row/column norms and independently by averaging matched physical permutations. Entry propagation carries factor \(\sqrt8\) per depth from the geometric mean of the two weights.

**Frobenius singleton and paired frames.** Let \(\theta_t=e_tf_tg_t/16\). We verify exactly 32 cases \(\theta=1/2\), 16 cases \(\theta=1\). Take
\[
 P_t=\frac{\theta_t}{g_t}w_tw_t^\top,\qquad
 Q_t=\frac{(u_t\otimes v_t)(u_t\otimes v_t)^\top}{e_t f_t}.
\]
Both atom norms are ≤1. The product of the weight factors is \(1/16\), so the output Frobenius propagation carries factor 4 per depth from their geometric mean. The average singleton sum is \(2I\), by sign diagonalization and transitive permutations, since \(\sum_t\theta_t=32\) and the form dimension is 16.

In the paired mean first group coordinates \(i,k,l,j\) of \(u_{ik}v_{lj}\) by fixed \(i,j\), which are forced by signs. Two surviving inner indices are either both \(k=l\), any common index, or the same unordered distinct pair \(\{k,l\}\). In the first group the diagonal and off-diagonal constants are \(\alpha,\beta\), the same for all \(i,j\); its eigenvalues are \(\alpha+3\beta,\alpha-\beta\). The second type gives two eigenvalues \(\gamma\pm\delta\). Exact values for the four eigenvalues are \(5/16,11/48,3/16,7/48\), respectively. The replay checks sign characters and directly averages inner permutations of every surviving paired entry, separately from the four contraction sums. In particular this paired mean is below \(I\) although the singleton mean is above \(I\).

## 2. Simultaneous all-depth orientation

Condition on a fixed depth \(L\) tree. A normalized frame for a prefix output word (for the first two families) or the full output (for the latter two) is \(\Gamma=\sum_p A_p\) with \(A_p\) the depth-\(L\) tensor product of its path's rank-one PSD atoms. Thus \(0\preceq A_p\preceq I\) and \(A_p^2\preceq A_p\). Assign independent uniform orientations to new child nodes. The next frame is \(\sum_p A_p\otimes X_p\), where \(X_p\) is the corresponding local atom sum for the requested suffix if any. If \(\bar X\) is its mean (common across nodes), the conditional mean satisfies \(\|\Gamma\otimes\bar X\|\le a\|\Gamma\|\), with \(a\le3/4\) for the three smaller means and \(a=2\) for the W singleton. All \(X_p,\bar X\) lie between 0 and \(48I\), so the centered summands have norm ≤48, and their variance has norm ≤\(48^2\|\Gamma\|\).

Use [Tropp matrix Bernstein](https://arxiv.org/abs/1004.4389) with logarithmic tail parameter \(20(L+1)\). Each dimension is ≤\(256^{L+1}\) and there are two tests per one of \(16^{L+1}\) output words, plus two full tests. The union bound is strictly below 1. At every such test one can simultaneously ensure
\[
 \|\Gamma_{\rm next}\|
 \le a\|\Gamma\|+400\sqrt{\|\Gamma\|(L+1)}+700(L+1).
\]
For \(D=2^{26}\), \(400\sqrt D+700<D/4\), so the strict frames maintain \(\|\Gamma\|\le D(L+1)\) with initial \([1]\). For the larger mean set \(d_L=2^{-L}\|\Gamma_L\|\). The recursion gives
\[
 \sqrt{d_{L+1}}\le\sqrt{d_L}+200\sqrt{(L+1)/2^L}
\]
by squaring the right side (cross coefficient 400≥200, square coefficient 40000≥350). The sum of the increments without 200 is <12: bound \(\sqrt{L+1}\le L+1\), and \(1/\sqrt2<17/24\). Hence \(\|\Gamma_L\|\le D\,2^L\). Choose the first feasible orientation assignment with exact rational PSD comparisons at each level, to obtain a deterministic consistent tree. This establishes existence; no efficient-search claim. The normalized PSD inequalities tensor in the indicated digit order, up to fixed reshuffles of A and B paired coordinates.

Cauchy–Schwarz on the Max pair of frame traces yields \(D(L+1)(\sqrt8)^L\) for each output word. For Frobenius the singleton W and paired UV frames give \(D\sqrt{L+1}\cdot 4^L2^{L/2}\). These scalar-operator PSD bounds apply to arbitrarily sized real child blocks: the stacked block Grams have trace the corresponding squared input/dual norms, and the paired input Gram is their Kronecker product. The controlled propagation quantity allows independently norm-bounded child multiplication defects on exact signed transformed blocks.

The max-entry lower follows one maximal \((t,x)\) slot at each level (e.g. zero-based term 4 and its transported output coordinate). The resulting word selects one full output, and align each unit-norm scalar input array with its expanded signed factor along that leaf. Its absolute contribution from one allowed child defect is \((\sqrt8)^L\), regardless of the accompanying orientations. For Frobenius similarly choose a maximal \(e_tf_tg_t=16\) term at each node, aligning the output dual as well, to get \(4^L\). Other defects may be independently zero; these do not assert either alignment of all products or an attainable roundoff-error trajectory.

## 3. Finite-u consequence with the same exact tape

Fix larger bases \(b_\infty>8^{1/4}, b_F>32^{1/4}\). Select one finite prefix at depth \(s\) with both signed factors \(g<b^{2s}\), and repeat this signed macro. Compose the published exact maps at its internal nodes (or their signed coordinate reindexings). Each local DPS SLP has rounded path depths \(6,7,8\) on the two inputs and output, so \(\eta=(1+u)^{21s}-1\) safely bounds multiplicative path perturbations; permutations, signs and dyadic shifts are exact in the normal-range binary model. There is a finite common \(G\) from the sum of products of Euclidean norms of the positive path maps, using the literal path envelopes of D819 (not absolute values after cancellations in L/R). With macro constants these perturbative groups give the D815/D817 recurrence
\[
 E_{k+1}\le(g+\eta G)E_k+\eta G .
\]
To see the separation, fix the realized primitive rounding factors. Each linear map is now its exact signed map plus a bounded perturbation. Inserting the three maps into the reconstruction produces the exact-signed propagation of child errors plus seven terms carrying at least one perturbation. Those terms bound the additive source and the increment in the propagation factor by \(\eta G\) via product expansion and absolute path envelopes. No independence or adversarial reproducibility of the perturbed factors is assumed. The finite prefix used for a leftover number of levels changes only the constant. Take \(u_0>0\) so \(g+\eta G<b^{2s}\) for \(u\le u_0\); summing the geometric recurrence proves \(C u b^{\log_2N}\). Setup and \(u_0\) may be impractical. Signed permutations and reassembly preserve the number of multiplication children; no claim that they improve the published operation constant or hardware timing is made.

## Reproduction and prior-art scope

Run `python3 f316-replay/check_signed_DPS_atom_and_twirl.py` from the branch. It checks the exact source pin and SLP coefficients, 4096 source Brent equations plus three independent physical orientations (12288 equations), the local atom values, independent paired-block and entry-diagonal averages. This is a deterministic worst-case signed-block certificate, unlike [Malik–Becker RandABC](https://doi.org/10.1080/23799927.2020.1861104) style unbiased randomization and D825's stochastic RMS model. The same kind of physical permutation and scaling has prior art; see [Ballard et al.](https://epubs.siam.org/doi/abs/10.1137/15M1032168), the matched [DPS stability methodology](https://arxiv.org/abs/2506.19405), and the [DPS formula](https://arxiv.org/pdf/2603.18699v3). No assertion of global priority or optimality across other formulas, gauge groups, or evaluation schedules. No publication.
