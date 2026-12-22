# F345 — Complete product–conditioning frontier of every two-slice tensor over C

Take a nonzero complex two-slice tensor, delete unneeded zero-only rows/columns, and fix its Kronecker form: right \(L_k\)'s, left \(L_\ell^\top\)'s of positive lengths, and regular \((I_{D_0},J)\). Let \(M,N\) be active dimensions, \(q_R,q_L\) the numbers of right/left blocks, \(\rho=M-q_L=N-q_R\) its normal matrix rank, and
\[
       B=\max(M,N),\qquad A=M+q_R=N+q_L=\rho+q_L+q_R .
\]
Thus A is the standalone singular-block count plus the dimension of the regular part. At cap r the minimum max-atom amplitude for bias \(\le\varepsilon\) is as follows:
\[
\begin{array}{c|l}
r<B &\text{positive bias floor}\\
B\le r<A & \Theta(\varepsilon^{-1})\\
r=A+s,\ s\ge0 &
  \Theta(\varepsilon^{-(d_s-1)/d_s}),\quad
  d_s=\max\{1,\text{largest $(s+1)$-st Jordan block size at any regular eigenvalue}\}.
\end{array}
\]
In the last line a missing block is ignored and \(d_s=1\) if the regular part is absent. Thus the exact count is the classical A plus the max number of nontrivial Jordan blocks at one regular eigenvalue. The native complex RNE-oracle accuracy exponents follow from F327: below border there is a positive floor; the singular band gives \(1/2\); the last band gives \(d_s/(2d_s-1)\) with bounded exact rank phase \(1\). These are all count caps for every fixed two-slice complex target. Not a fully rounded linear-stage guarantee or unrestricted MM-rank claim. Rank/border thresholds and canonical representations are not the novelty.

## 1. Quantitative rectangular singular-value sandwich for any tape

Use Frobenius bias \(\varepsilon\). Decompose the approximate pencil into at most r products, drop zero terms and normalize both its left linear coefficient \(\ell_i=(a_i,b_i)\) and its input \(v_i\) to Euclidean norm one. The amplitude \(\Gamma\) bounds all output vectors. Use U for the matrix of output columns, V the matrix of input rows, and \(D(z)=\operatorname{diag}(a_i+z b_i)\). The approximate pencil evaluated at x=1,y=z is \(U D(z) V\). (If the standard regular eigenvalue convention uses \(zI-J\), apply the same proof at the projective coordinate \(x=z,y=-1\); see below.) Let r′ be the number of remaining terms.

Conciseness and fixed small bias give lower bounds independent of the tape for the *last nonzero* singular values of the input and output flattenings of the target and approximant. The approximant's horizontal slice flattening is U times the stack of unit \(\ell_i\otimes v_i\), of norm at most \(\sqrt{r}\); so the last singular value of the full-row-rank U is \(\gtrsim1\). Its vertical output stack factors as a matrix with columns \(\ell_i\otimes u_i\), of norm at most \(\sqrt{r}\Gamma\), times V. Hence the last singular value of the full-column-rank V is \(\gtrsim1/\Gamma\). This only uses full *flattening* rank, not a regular slice or any independent subset of the tape terms. It works for real tapes tested in their complexification too.

Suppose all diagonal \(|a_i+z b_i|\ge\delta>0\). Then \(UD(z)\) is full row rank with last singular value \(\gtrsim\delta\). Intersect \({\rm im}\,V\) with \((\ker(UD(z)))^\perp\); the resulting dimension is at least \(M+N-r'\ge M+N-r\). Pulling back this subspace under V gives vectors expanding by \(\gtrsim\delta/\Gamma\) under \(UD(z)V\). In **descending** singular-value order this yields, for \(M+N-r>0\),
\[
 \sigma_{M+N-r}^{\downarrow}\!\big(M'(1,z)\big)\ \gtrsim\ \delta/\Gamma.
\]
The same result applies at any bounded affine projective chart of evaluations. This replaces the maximum-volume/low-rank-correction argument of F340 when only its complex lower is needed, and works even with no invertible slice.

## 2. At \(r=A+s\), singular blocks subtract from the dimension without costing bias powers

For \(d_s=d>1\), choose the actual regular eigenvalue \(\lambda\) witnessing it and evaluate in the chart \(x=z,y=-1\), i.e. regular part \(zI-J\). Take a small circle \(|z-\lambda|=t\), and \(r+1\) equally spaced candidates on it. If two candidates make a normalized \((a_i,b_i)\) satisfy \(|za_i-b_i|<ct\) with a small enough fixed c, their separation \(\gtrsim_r t\) implies \(|a_i|\le O_r(c)\), then bounded z implies \(|b_i|\le O_{\lambda,r}(c)\), contradiction. Thus some candidate has \(\delta\gtrsim t\) for all products, even if \(\ell_i\) is chosen separately at each \(\varepsilon\).

For every candidate, the canonical target has \(q_R\) orthogonal-origin **actual** right null directions from its disjoint right singular blocks, and at least \(s+1\) separate regular blocks have chain vectors with residual \(O(t^d)\): use \( (1,w,\ldots,w^{k-1})\) when the selected block length \(k\ge d\), \(w=z-\lambda\). These occupy mutually disjoint supports. Their \(q_R+s+1\)-dimensional span gives \(\sigma^\downarrow_{N-q_R-s}\le O(t^d)\) on the exact target. The bias adds \(O(\varepsilon)\) by the singular-value perturbation bound and bounded coordinate z. Now
\[
   N-q_R-s=\rho-s=M+N-(A+s)>0
\]
in this nontrivial case. Combine with §1 to get \( \Gamma\gtrsim t/(t^d+\varepsilon)\), then choose \(t=\varepsilon^{1/d}\). At \(d_s=1\) the needed amplitude lower is just a nonzero target norm and fixed product cap. The exact same method gives the complex lower bound on γ for real tapes, although matching real uppers can be different.

At a **nonreal** \(\lambda\) and with native real left factors, all \(|\lambda a_i-b_i|\) are bounded below (the real linear map \((a,b)\mapsto \lambda a-b\) has real rank two). If the regular eigenvalue has more than s blocks, the target pencil evaluated exactly at \(\lambda\) loses at least \(s+1\) regular rank, so here §1 yields \(\Gamma=\Omega(\varepsilon^{-1})\) on any native real mixed pencil at \(A+s\). This is only an additional native-real lower, not a general real upper.

## 3. Count matching

* For \(B\le r<A\), F344 proves the lower at arbitrary count, even with a regular summand. Pair all possible singular blocks using its one-bridge approximation, giving min singular count \(\max(M,N)-D_0\) plus the regular piece at count \(D_0\). The latter always has complex exponent \(<1\) from F340, so the aggregate achieves \(\gamma=1\).
* At \(A+s\), use all singular blocks exact (cost \(A-D_0\)), then F340 for the regular portion at \(D_0+s\) and the desired exponent. No extra product is charged for adding direct-sum outputs.
* Below B the concise input/output flattening rank gives the fixed positive floor. Zero target/deleted coordinates can be treated separately. The normalization is equivariant for exponents under fixed basis changes, and F327 transfers with the usual native balls/exact linear map limitations.

## Replay and provenance

Run `python3 f345-replay/verify_general_kronecker_index_sandwich.py`. It checks full rectangular factor/target ranks, the exact Kronecker dimension/index arithmetic, symbolic small-residual vectors at chosen rational evaluation points, and the sandwich subspace dimensions for independent rational rectangular triple products at varied slack. [JáJá](https://epubs.siam.org/doi/10.1137/0208037), [Sumi–Miyazaki–Sakata](https://arxiv.org/abs/0808.1167) are primary prior on exact ranks, not on this quantitative full bias-versus-amplitude diagram. The new lower uses a single evaluation and both flattenings, not perturbation of a pre-existing optimal algorithm. No publication.
