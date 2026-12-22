# F311 — Optimal absolute forward-error kernel rates for physical orientations of classical Strassen: 2.1180339 and 4

**Theorem.** Take the ordinary real \(\pm1\), seven-product Strassen seed, under arbitrary nodewise **physical** flips of the two left rows, the shared inner coordinate, and the two right columns. Let \(E_w\) be the absolute coefficient kernel for an output word \(w\) at depth \(L\) (as in F303), and \(T_L\) the full nonnegative three-way kernel. Put \(\mu=1+\sqrt5/2\approx2.11803398875\).
    
- Every such orientation tree has \(\max_w\|E_w\|_{2\to2}\ge\mu^L\) and \(\|T_L\|_\sigma\ge4^L\).
- A **single deterministic infinite** physical orientation schedule attains both bounds up to fixed constants:
  \[
     \max_w\|E_w\|_{2\to2}\le C\mu^L,\qquad
     \|T_L\|_\sigma\le C\,4^L
  \]
  at every depth. Its state width is polynomial in \(L\); one exact algorithm generates a prefix description in polynomial bit work in \(L\). This polynomial has deliberately large fixed degree; no practical schedule size or time is claimed.

Consequently, in the actual F303 relative-rounding model with exact signs, normal-range arithmetic and \((5L+1)u<1\), there is a standard hierarchical Strassen implementation with \(7^L\) scalar products, \(O(7^L)\) additions, and worst forward bounds \(C\gamma_{5L+1}\mu^L\|A\|_F\|B\|_F\) (max-entry output) and \(C\gamma_{5L+1}4^L\|A\|_F\|B\|_F\) (Frobenius output). For any fixed \(\beta_1>\mu,\beta_2>4\), one finite macro repeated forever gives both bases \(\beta_1,\beta_2\), with a size-independent prefactor and only a fixed-state schedule, from the prefix theorem and multiplicativity. That macro's setup may be very large. The matching lower bounds are on the **absolute kernels**, not realizable worst rounding errors, signed-cancellation bounds, arbitrary Strassen gauges, or other fast algorithms. In particular there is no max-entry-input, measured-accuracy, FP8, or global performance claim.

## 1. One-level averages and variance data

Use trace order on the output, so its label is \(x=(j,i)\), and let \(g=(p,h,q)\in G=(\mathbb Z_2)^3\) denote physical flips of row, shared inner coordinate, and column. It permutes each factor array and keeps \(AB\) exactly the target (in the actual evaluation \(A\)'s shared-column swap and \(B\)'s matching row swap cancel). For a term \(t\), let
\[
 K_{x,t}^g=|W_t^g[x]|\, |U_t^g|\,|V_t^g|^T,\qquad
 S_t^g=|W_t^g|\,(|U_t^g|\otimes|V_t^g|)^T .
\]
The latter is the output-versus-paired-input flattening of the three-way absolute term. In either family all atoms are entrywise nonnegative. Let \(M_x=\mathbb E_g\sum_tK_{x,t}^g\), and \(M\) the full three-way tensor whose slices are \(M_x\). Exact one-level calculations (replayed below) give:

| family | max atom operator norm | both mean Gram operator bounds | mean coefficient norm |
|---|---:|---:|---:|
| per-output \(K_{x,t}^g\) | \(2\) | \(\le4\) | \(\|M_x\|_{2\to2}=\mu\) for all \(x\) |
| full tensor, flattened \(S_t^g\) | \(\sqrt8\) | \(\le14\) | \(\|M\|_\sigma=4\), **not** its flattening norm |

“Both mean Grams” are \(\mathbb E_g\sum_t Z_t^g(Z_t^g)^T\) and \(\mathbb E_g\sum_t (Z_t^g)^TZ_t^g\), where \(Z\) denotes the respective atom. For the per-output family the matrices are simultaneous coordinate permutations of the symmetric pair-block matrix with pair-average matrix \(\begin{psmallmatrix}7/2&1\\1&3/2\end{psmallmatrix}\) and other eigenvalues \(3/2,3/2\), so largest \(5/2+\sqrt2<4\). For the full family the two entrywise nonnegative mean Grams have max row sums \(14\) and \(8\), giving the safe \(14\) cap. In particular the full variance bound is **not** the square of a Frobenius relaxation of the mean kernel.

For \(x=0\) permute the paired-input matrix's B-side coordinates by \((0,2,1,3)\); the resulting \(M_0\) is symmetric with pair-average top block \(\begin{psmallmatrix}3/2&1\\1&1/2\end{psmallmatrix}\) and other eigenvalues \(1/2,1/2\), so its top singular value is \(\mu\). All others are physical permutations. To check \(\|M\|_\sigma=4\), flatten it to \(F\) with output rows. The Gram \(F^TF\) rearranged by the input-group partial transpose, i.e. \((G^\Gamma)_{ij,i'j'}=G_{ij',i'j}\), is nonnegative with every row sum 16. It has the same quadratic form on \(a\otimes b\) as \(F^TF\), so the optimal separable squared norm is at most 16. Uniform unit vectors in all three modes attain 4 (sum of entries 32 and normalization \(4^{3/2}=8\)). We do not confuse \(\|M\|_\sigma=4\) with the full flattening's larger norm \(\sqrt{17}\).

## 2. Exact lower bounds for every orientation tree

In the per-output case choose positive top singular vectors \(l_x,r_x\) of each \(M_x\) with unit Euclidean norm. Explicitly put \(r=(\sqrt5-1)/2\); on A coordinates \((i',k)\) take \(l_x\) proportional to 1 if \(i'=i\), \(r\) otherwise. On B coordinates \((k',j')\) take \(r_x\) proportional to 1 if \(j'=j\), \(r\) otherwise. Normalize by \(\sqrt{2+2r^2}\). These vectors transform covariantly under every physical flip, including the shared coordinate which leaves them invariant. Hence for any fixed physical \(g\),
\[
 d^{-1}\sum_x\sum_t l_x^T K_{x,t}^g r_x = \mu,\qquad d=4 .
\]
Indeed the sum over x is unchanged by g by covariance, and averaging over g gives \(d^{-1}\sum_x l_x^T M_x r_x=\mu\).

Given **any** orientation tree, contract the word kernel against \(l_{x_1}\otimes\cdots\otimes l_{x_L}\) and \(r_{x_1}\otimes\cdots\otimes r_{x_L}\). This is a lower test on its spectral norm. The contracted path weight factors across its levels. Averaging over all output words and inducting on the subtree shows even a nonstationary tree gives the exact mean \(\mu^L\): each child has the same conditional suffix mean \(\mu^{L-1}\), independently of its orientation labels, and the root's average summed factor is \(\mu\). So some word has at least that contraction. The full-tensor lower uses uniform unit vectors: the sum of all absolute-kernel entries is \(32^L\) for every tree (the one-level total is 32 and every path coefficient 1-norm multiplies). Thus its normalized triply uniform contraction is \(32^L/4^{3L/2}=4^L\).

## 3. Matrix-balanced macro banks

Use the F298 bank \(G^k\) of all length-\(k\) sequences of global per-level flips. Denote its size by \(S=8^k\), next bank size by \(S'=8^{k'}\), and \(\nu=S/S'\). For any fixed length-\(k\) output word, **all starts and all leaves** of the bank have average kernel exactly \(M_{x_1}\otimes\cdots\otimes M_{x_k}\); for the full tensor their average is \(M^{\otimes k}\) up to the canonical grouping of coordinates. The same holds for any partial macro depth. This follows by independence of the *positions* of the full bank and distributivity of the sums over product indices. Moreover the corresponding Gram sums over all starts and full leaves are exactly \(S\) times the grouped Kronecker products of the one-level mean Grams of §1. Each individual macro atom obeys the atom-norm bound raised to \(k\). No independence of words in a single tree is used.

Independently assign each current bank leaf to a uniform next-bank state. Fix a destination and either a full output word or the full flattened tensor. Its incoming mean is \(\nu\) times the indicated bank mean. For its deviation let \(Y=\sum_l Z_l(I_l-1/S')\) in the appropriate matrix flattening, where \(Z_l\) is the leaf matrix and \(I_l\) its destination indicator. These terms are independent **over leaves** for the fixed tested destination. In the rectangular matrix Bernstein inequality of [Tropp, Theorem 1.6](https://arxiv.org/abs/1004.4389), each norm is at most \(b^k\) and both variance sums have norm at most \(\nu a^k\), with \((b,a)=(2,4)\) or \((\sqrt8,14)\) as appropriate. The latter is exactly the Gram bank bound times \((1/S')(1-1/S')\le1/S'\), not a classical scalar independence argument about coordinates.

Let the end goal \(\gamma\) for the corresponding family be \(\mu\) or \(4\). For fixed \(k'\in[k,k+D_0]\) with \(D_0\) constant, \(\nu\) is bounded away from zero. On normalizing \(Y\) by \(\nu\gamma^k\), the two Bernstein scales \(b^k\) and \(\sqrt{\nu a^k}\) therefore decay as \(O(\theta_0^k)\), where
\[
 \theta_0=\max(2/\mu,\sqrt{14}/4,\sqrt8/4)=2/\mu<.9445 .
\]
For the full tensor the deviation is bounded via its operator **flattening** (always bounds its injective norm); the conditional mean is bounded in the stronger injective norm, equal to \(4^k\) by the nonnegative tensor multiplicativity proved in F304. This separation is crucial to the exact Frobenius rate.

To choose one routing deterministically, sum over all tests the fixed even moment \(\operatorname{tr}(\mathcal D(Y/(\nu\gamma^k))^p)\), using rectangular self-adjoint dilation \(\mathcal D\) and an even integer \(p\). The trace upper is dimension times the operator \(p\)-th moment, and lower bounds the operator norm to the \(p\)-th power. Integrating Bernstein's norm tail gives this expectation at most \(C_p n^2\theta_0^{kp}\) per test, where \(n\) is the dilation size; the first \(n\) factor is from the tail and the second from trace. For example the tail is \(n e^{-t}\) at \(\sqrt{2\sigma^2t}+2Rt/3\), converting to moments by a change of variables, so \(C_p\) is fixed. Here \(n\le2\cdot16^k\) and there are at most \(C_{D_0}(32)^k\) tests (one per destination per output word plus one full test). With \(p=512\), the \(p\)-th root of the total expected potential is \(\le C_1\theta^k\) for
\[
 \theta=8192^{1/512}\theta_0<.962,\qquad \theta^{20}<1/2.
\]
Choose each destination successively to minimize the conditional expectation; the unchosen value is the average, so the final routing has all deviations bounded by \(\nu\gamma^k C_1\theta^k\). Adding the corresponding exact mean shows that for every destination the sum of all incoming macro kernels has norm \(\le\nu\gamma^k(1+C_1\theta^k)\), in the respective norm. This is a simultaneous condition on the **matrices/tensors of summed incoming weights**, not a sum of the source-state operator norms.

## 4. Propagate state caps, then choose growing blocks

The needed elementary norm inequality is valid for nonnegative matrices or order-three tensors:
\[
 \left\|\sum_s A_s\otimes B_s\right\|
     \le \max_s\|A_s\|\cdot\left\|\sum_s B_s\right\|,
\]
using the Euclidean bilinear operator norm or the trilinear injective norm, respectively, and corresponding grouped tensor legs. To see it, take the optimizing input test vectors nonnegative, split each into fibres indexed by the \(B_s\) coordinates, bound every contraction with \(A_s\) by the common maximum times the product of those fibre norms, and then sum \(B_s\) with its nonnegative entries. The auxiliary fibre-norm vectors have the original Euclidean norms. This is why a noncommuting matrix average can propagate without replacing an incoming column by a sum of its statewise norms.

Take \(k_j=k_0+\lceil20\log_2(j+1)\rceil\) for a fixed \(k_0\ge1\). Successive increments are bounded, and \(\sum_j\theta^{k_j}<\infty\). Start in a fixed state of the first bank. At the \(j\)-th block boundary, for each existing output prefix the state-indexed prefix kernel matrices have operator norms \(\le C_j\mu^{L}/S_j\). The analogous full state-indexed kernel tensors have injective norms \(\le C_j4^L/S_j\). This is true at \(L=0\) with \(C_1=S_1\). The norm inequality above with each incoming bank bound yields the same invariant at the next boundary with \(C_{j+1}=C_j(1+C_2\theta^{k_j})\). For a prefix ending inside a macro, every bank state contributes, and the summed partial kernels have exactly the bank mean \(S_j M_{\rm partial}\). The same inequality gives the desired cap with \(C_j\), without making any approximate balance assumption on intermediate destinations. The \(C_j\) converge to a finite constant usable simultaneously for the two norms and all depths.

The current state description may retain its bank start and the current product-path prefix, giving \(O((1+L)^{20\log_2(56)})\) states at level \(L\). No efficient practical exponent is claimed. Each block has \(S7^k\) routing variables, \(S'\) candidate destinations, and polynomially many tests/matrix coordinates in \(j\) since \(k_j=O(\log(j+1))\). Each conditional trace moment of fixed degree \(p\) can be computed exactly, even by brute expansion over at most \(p\) leaf indices and matrix multiplication: repeated indices use the joint moment of that one still-random destination, distinct indices factor. This is polynomial in those counts because \(p\) is fixed. All normalized coefficients are rational or in \(\mathbb Q(\sqrt5)\); bit lengths are \(O(k)\) up to seed-dependent constants, by fixed degree and finite path length. Exact comparisons in the positive real embedding have polynomial cost by the fixed-field norm argument in F295. Thus lexicographic minimizing choices generate a consistent prefix controller in polynomial bit work in depth. Its construction need not occur while evaluating inputs and never inspects them.

Finally the actual floating error bound is inherited from F303's local addition graph, unchanged by flips even of the shared inner index. The all-depth tree can be used as described. Alternatively choose a finite block whose norm roots are below any requested \(\beta_1>\mu,\beta_2>4\), repeating that same exact macro and using a bounded-depth tail. The max-entry slice operator and nonnegative trilinear norm multiply across grouped Kronecker products. A fixed macro has constant descriptor and makes the arithmetic rate and size-independent-prefactor claim independent of the cost of discovering that macro.

## Replay and scope

The replay constructs the eight exact one-level physically oriented programs, checks their signed Brent coefficients, the mean matrices and Gram bounds, the mean full tensor's partial-transpose row certificate, and selected two-level exact matrix/tensor bank averages. Matrix Bernstein is a standard input, not a result of replay; the deterministic potential and covariance contractions are derived above. D791/F293 and F298 address the larger scalar sum-of-term-norm proxy, with its own negative bounded-width results; this theorem does not equate that proxy to the operator/injective kernel. [D'Alberto](https://doi.org/10.4236/alamt.2014.41002) and the F303 prior discuss nonuniform scheduling; no priority is asserted for all models, and no global lower is claimed against non-Strassen rank-seven gauges. No publication.
