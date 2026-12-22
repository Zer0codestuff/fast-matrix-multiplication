# F309 — Signed three-level Strassen forward-error bases 4.2375 and 2.778 as u tends to zero

**Result.** Keep exactly F307's classical \(\pm1\), 343-product macro for three levels and the usual hierarchy, repeated at each three-level boundary. Fix \(n=2^L\), real relative rounding with exact signs, no overflow/underflow and parameter \(u\). For the actual computed result from Frobenius-normalized inputs,
\[
\begin{array}{ll}
 \|\widehat C-AB\|_F<21 u(4.264)^L\|A\|_F\|B\|_F,&0<u\le2^{-10},\\
 \|\widehat C-AB\|_F<21 u(4.343)^L\|A\|_F\|B\|_F,&0<u\le2^{-8},\\
 \|\widehat C-AB\|_{\max}<23 u(2.797)^L\|A\|_F\|B\|_F,&0<u\le2^{-10},\\
 \|\widehat C-AB\|_{\max}<24 u(2.853)^L\|A\|_F\|B\|_F,&0<u\le2^{-8}.
\end{array}
\]
The corresponding asymptotic bases as \(u\downarrow0\) are at most \(4.2375+O(u)\) and \(2.778+O(u)\). These improve the **classical rank-seven** two-level signed bounds D815/D817 in exponential rate, not necessarily every concrete small-\(L\) constant. They are separate from D818's other rank-48 formula and F307's exact absolute kernel. No estimate requires \(Lu\ll1\), and no FP8, observed-error or hardware-performance claim is made. The scheme still uses \(7^L\) products, \(O(7^L)\) additions, and constant orientation state. All new Gram witnesses are analysis only, not additional arithmetic operations in the algorithm.

## 1. Signed operators on the exact F307 343-product macro

Reconstruct the physical macro with seven inner two-level translations encoded \((0,7,11,11,7,12,12)\), all signs exact; see F307 for its 262144 signed Brent equations. Its coefficient tables \(U,V,W\) are \(343\times64\); the blocks and the Frobenius dual are precisely those in the D815/D817 derivations (independently audited at F308).

**Maximum-entry output.** In each of the 64 output slices, take the active signed rows with \(w_t=|W_{tx}|=1\) and choose positive rational weights \(d_t\). The signed Cauchy/AM–GM bound holds for arbitrary PSD input block-Grams:
\[
 \sum_t w_t \|A_t\|_F\|B_t\|_F
 \le \frac{\lambda_{\max}(U^\top \operatorname{diag}(w_t d_t)U)+
            \lambda_{\max}(V^\top \operatorname{diag}(w_t/d_t)V)}{2}
           \|A\|_F\|B\|_F .
\]
This follows after normalizing the two block-Grams to trace one. From fixed rational weights for every slice, congruence and exact integer Bareiss positivity prove the largest certified half-sum \(\le21.433 <2.778^3\). The largest active set has 36 products. The macro-wide absolute perturbation constant may be \(G=29.341\) by the exact F307 slice Collatz comparison.

**Frobenius output.** The signed D815 split of the dual recombination uses weighted Cauchy between the U coefficient frame and the paired \(V_t\otimes W_t\) frame. For rational \(a_t>0\), its upper factor \(g\) has square at most the product
\[
  \lambda_{\max}(U^\top\operatorname{diag}(a_t^{-1})U)\
  \lambda_{\max}\big(D^{1/2}[(VV^\top)\circ(WW^\top)]D^{1/2}\big),
 \qquad D=\operatorname{diag}(a_t).
\]
The pair bound uses the PSD tensor product of the B and dual-output block Gram matrices, not rank-one assumptions on these matrices. With the new fixed weights the certified product is \(723653469/125000<(4.2375)^6\). The perturbation constant can be \(G=(4.588)^3\), because the exact F307 absolute trilinear kernel bound applies after separate triangle estimates on the three positive block norms (A, B and dual output).

No floating eigensolve is trusted by the verifier. For the larger pair spectrum, let \(B=(VV^\top)\circ(WW^\top)\) and choose the claimed rational top eigenvalue \(p\). Congruence transforms \(pD^{-1}-B\succ0\) to \(pD-DBD\succ0\); common denominators give an integer 343-by-343 matrix \(C\). The stored integer lower-triangular matrix \(P\) has nonzero diagonal and verifies **strict positive diagonal dominance of \(PCP^\top\)** by exact integer multiplication; thus \(C\succ0\). Approximate Cholesky was used only to discover the witness \(P\), not to verify it. For the singleton, round each \(a_t^{-1}\) *up* to a \(10^{-9}\) grid; the resulting signed rank-one Gram is PSD above the true one and its 64 positive integer Bareiss pivots certify the same rational upper.

## 2. Exact finite-u recurrence and tails

For a path of \(j\) primitive additions let \(\epsilon_j=(1+u)^j-1\). Each classical \(\pm1\) input form uses at most one addition per level, each output path at most three. In the three-level macro this is \(3,3,9\). The same three disjoint differences as D815 occur: input-transform perturbation of exact child products, child errors under the exact signed reconstruction, and local reconstruction roundoff on computed child outputs. In \(E_\ell\) normalized by the two Frobenius norms, their coefficients are
\[
 (2\epsilon_3+\epsilon_3^2)G,\quad
 E_{\ell-1}[g+(2\epsilon_3+\epsilon_3^2)G],\quad
 \epsilon_9(1+\epsilon_3)^2G(1+E_{\ell-1}).
\]
The leading recursive term uses the signed \(g\) bound in the relevant output norm. Input differences and output perturbations use \(G\); the true product's Frobenius and maximum-entry norms are each at most the product of the input Frobenius norms. The absolute perturbation terms do not assume relative accuracy of a completed cancelling linear form. The sum is
\[
 E_\ell\le f E_{\ell-1}+\eta G,\qquad
 f=g+\eta G,\qquad\eta=(1+u)^{15}-1 .
\]
At remainder \(t=L\bmod3=0\) set the innermost error to \(u\); for \(t=1,2\) take the unchanged D815/D817 one-level or two-level tails, with their \(g_t,G_t\), and innermost normalized error \(\le u g_t+\eta_t G_t(1+u)\), \(\eta_t=(1+u)^{5t}-1\). Those tail results use the same coefficient and input norm definitions; the two-level tail is the F303 macro, not a prefix of F307 reinterpreted without proof.

For each of \(u_0=2^{-10},2^{-8}\), certified base \(b\) has \(f(u_0)<b^3\). Use \(f(u)-1\ge g-1\) and monotone \(\eta/u\) on \(0<u\le u_0\) to bound the prefactor in \(f^\ell(E_0+\eta G/(f-1))\) uniformly. If \(t>0\), divide by \(b^t\) to express the prefactor relative to \(b^L\). The replay checks every residue class exactly; largest prefactors in the four cases are \(<20.425,20.829,22.682,23.133\) respectively in the order of the four displayed bounds. All arithmetic in these comparisons is rational, including the integer input denominator of the weights. This is equivalent to an ordinary \(O(7^L)\)-addition recursion with the same macro on every complete block of levels.

## Replay and scope

`f309-replay/check_three_level_signed.py` consumes the exact F307 coefficients, fixed rational weights and the stored integer congruence witness; its default mode does not use a floating eigensolver or regenerate the witness. It checks 3456 active signed pivots, 64 singleton pivots, the 343-by-343 signed pair certificate, and all finite-\(u\) and remainder constants. Optional numerical scouting and witness generation are expressly not part of the proof. Attribution: D815/D817 give the signed-forward analysis and F307 gives the 3-level exact macro and absolute perturbation constants; the new signed frame certificates and their 3-level lift are here. No claim concerns optimality over possible macros, globally fastest stable multiplication, max-entry input normalization, or actual roundoff attainment. No publication.
