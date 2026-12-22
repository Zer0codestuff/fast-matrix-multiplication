# D851 — Trace-lifted DPS48: limiting Frobenius variance factor two at the same arithmetic exponent

Fix the public exact real-coefficient 48-product DPS tape (pinned in D819). Let \(N=4^k\), \(k\ge1\), and \(S_0=\|A\|_F\|B\|_F\) for the real inputs. Suppose all linear operations are exact, and each real scalar multiplication has a centered rounding innovation of conditional variance at most \(u^2z^2\) for its exact product \(z\). Orientation choices are independent of past arithmetic, and the algorithm below uses exact inputs to every multiplication. Let \(s\) be a power of four; define \(D=4s\), \(J=(D-1)(D+2)/2\), and \(f_+=2+1/(2s+1)\).

An explicit algorithm using exactly \(s^2 48^k\) nominal real scalar leaf products and \(O(s^2\log(2s)\,48^k)\) exact linear operations computes AB at zero rounding. It has

\[
 \bigl(\mathbb E\|\widehat C-AB\|_F^2\bigr)^{1/2}
 \ \le\ \sqrt{\frac{3}{s^2+2}}\ uS_0 f_+^{k/2}.
\]

For \(s\) the least power of four at least \(k\) this is at most \(e^{1/8}\sqrt{3/(s^2+2)}\,uS_0(\sqrt2)^k\); the number of real leaf products is then less than \(16k^2 48^k\). Hence the arithmetic exponent of the original DPS recursion is unchanged, with increased polylogarithmic cost and improved exact-linear variance growth. Do not equate this with running the ordinary DPS tape for the same cost: its unlifted oblivious stochastic benchmark D844 was \(7/3\), attained at \(s=1\) here. If the optional final inner-product twirl (§3) is omitted, the displayed RMS upper remains valid with the prefactor \(\sqrt{3/(s^2+2)}\) replaced by \(1\), with the same leaf count. Under true independent adjacent-neighbor binary SR, the \((\sqrt2)^k/s\) upper with the final twirl has matching worst-input order for this fixed algorithm (§4); there is no claim of global optimality over other tapes or algorithms.

## 1. Why the trace can be taken at leaves

Work mathematically in the real associative ring \(\mathcal R=M_s(\mathbb R)\), embedding \(x\) as \(xI_s\). Write \(\operatorname{tr}_s=\operatorname{Tr}/s\) and \(\|a\|_{\mathcal R}^2=\operatorname{tr}_s(a^\top a)\), using the sum of these squares on larger arrays of ring entries; the norm on embedded inputs is exactly the original Frobenius norm. Every DPS coefficient is real and central, and every ordered product at the formula leaves has an A-operand then a B-operand. The coefficient identities therefore apply to arbitrary \(\mathcal R\) inputs without using commutativity.

At a macro, choose independent signed scalar block-permutation matrices \(R,T\) on the external size-four axes (all nonzero ring entries are \(\pm I_s\)). Choose an orthogonal real \(D\times D\) matrix \(H\) on the central expanded physical axis; it acts as a \(4\times4\) block matrix over \(\mathcal R\), with the corresponding transpose/involution. Use
\[
  (A,B)\longmapsto(RAH^\top, HBT^\top),\qquad C'\longmapsto R^\top C'T.
\]
At deeper macros, these operators are on the top radix-four indices and the underlying ring coordinates, with identities on the remaining intra-block indices. Associativity and \(H^\top H=I\) imply the exact formula. All output maps, including \(R^\top(\cdot)T\), use only real coefficients, so normalized trace commutes with them. Thus reconstruct **scalar** outputs throughout the tree. At leaf \(a,b\), calculate only
\[
   \operatorname{tr}_s(ab)=s^{-1}\sum_{p,q}a_{pq}b_{qp}.
\]
It needs \(s^2\), not \(s^3\), real products. It is not a trace-product shortcut using scalar traces of the two operands. The internal inputs generally do not commute. With independent/orthogonal primitive innovations, the trace leaf variance without further randomization is at most
\[
  u^2 s^{-2}\sum_{p,q}a_{pq}^2 b_{qp}^2
  \ \le\ u^2\|a\|_{\mathcal R}^2\|b\|_{\mathcal R}^2.
\]
No submultiplicativity of the normalized ring Frobenius norm is assumed.

## 2. Macro variance mass: exact twirl in the expanded dimension

For a fixed physical radix-four macro, view each fixed pair of intra-block indices of A as a \(D\times D\) real matrix \(\widetilde A_{\alpha\beta}\) by expanding its ring factor; similarly for B. On nonzero inputs put
\[
 P={\sum_{\alpha,\beta}\widetilde A_{\alpha\beta}^{\top}\widetilde A_{\alpha\beta}\over\|A\|_{\mathcal R}^{2}},\quad
 Q={\sum_{\alpha,\beta}\widetilde B_{\alpha\beta}\widetilde B_{\alpha\beta}^{\top}\over\|B\|_{\mathcal R}^{2}}.
\]
Both are \(D\times D\) real PSD and \(\operatorname{tr}_sP=\operatorname{tr}_sQ=1\). Their overlap \(\tau=\operatorname{tr}_s(PQ)\) is between 0 and \(s\), because \(Q\preceq sI\). A zero input is handled separately by using exact zeros.

Set \(X_i=U_i^\top U_i,\ Y_i=V_i V_i^\top\) in physical input order; W's Frobenius norm is unchanged whether stored as cyclic trace or output order. Conditional on \(H\), average over the two independent external signed block permutations. Independence of signs eliminates different physical row/column pairs, and the uniform permutations average each surviving physical row/column to \(1/4\) of the physical sum. Thus the product of squared child-input norms, divided by the product of squared parent-input norms, averages to
\[
  \frac1{16}\,
  \operatorname{tr}_s(HPH^\top(X_i\otimes I_s))\,
  \operatorname{tr}_s(HQH^\top(Y_i\otimes I_s)).
\]
For example, after squaring an entry of \(\sum_{ij}(U_i)_{ij}(RAH^\top)_{ij}\), the external signs force equal \(i\) on its two occurrences. Averaging the permutation runs through the four physical values of that index while keeping each ring-coordinate pair and each intra-block index. This gives exactly the partial Gram above and leaves an analogous independent expression on B. In particular no random independence of intra-block entries is used.

Generate the central \(H=LU\), with L a uniform independent scalar signed permutation in dimension \(D\). Independently \(U=I\) with probability \(2/(D+2)\), and otherwise \(U\) is the normalized real Walsh matrix with **independent column signs**. Since \(D\) is a power of four, all matrix entries are dyadic. A uniformly chosen row u of U has
\[
 \mathbb E u_i^4=\frac3{D(D+2)},\qquad
 \mathbb E u_i^2u_j^2=\frac1{D(D+2)}\quad (i\ne j),
\]
with odd parity quartics zero. Hence the expected diagonal overlap of \(UPU^\top,UQU^\top\) is
\((\operatorname{Tr}P\operatorname{Tr}Q+2\operatorname{Tr}(PQ))/(D+2)\).

For explicit verification that randomizing the basis rows suffices here, consider unnormalized trace. In averaging the product of two matrix trace tests under L, the two distinct-component cross-terms between trace, traceless diagonal, and symmetric off-diagonal parts vanish. Permutation averaging on diagonal vectors of sum zero gives the usual dot product divided by \(D-1\); independent signs make symmetric off-diagonal pairs orthogonal, and permutations equalize their \(\binom D2\) coefficients. If \(e\) is the diagonal overlap of the two rotated matrices, the numerators for their contractions with traceless diagonal and off-diagonal tests are \(e-\operatorname{Tr}P\operatorname{Tr}Q/D\) and \(\operatorname{Tr}(PQ)-e\). After averaging U, division of these two numbers by the two sector dimensions gives in both cases \(\operatorname{Tr}(P_0Q_0)/J\), the common scalar, with the subscript 0 denoting removal of the scalar part. This gives the full second moments of the two quadratic tests, not just single-vector moments.

For \(X=X_i\otimes I_s,\ Y=Y_i\otimes I_s\), use
\[
 \operatorname{Tr}(P_0Q_0)=s(\tau-1/4),\quad
 \operatorname{Tr}(X_0Y_0)=s(\operatorname{Tr}(X_iY_i)-\operatorname{Tr}(X_i)\operatorname{Tr}(Y_i)/4).
\]
The two factors of \(s\) cancel normalization of the two trace tests; their scalar parts contribute \(\operatorname{Tr}(X_i)\operatorname{Tr}(Y_i)/16\). Sum with \(\|W_i\|_F^2\) and the outside prefactor \(1/16\). With the tape invariants \(\Phi=512\), \(\Psi=192\) as in D846, the result is
\[
 f_s(\tau)=\frac{\Phi}{4^4}+\frac{\Psi-\Phi/4}{16J}(\tau-1/4)
 =2+\frac{4(\tau-1/4)}J\in [f_-,f_+],\qquad f_-=2-\frac1J.
\]
The upper endpoint simplifies at \(\tau=s\) to \(2+1/(2s+1)\).

To propagate either bound, condition on orientations. The exact-linear reconstruction weight of a scalar leaf has Frobenius norm equal to the product of the Frobenius norms of its output tensors along the path, since the injection of a fixed child entry supplies one copy of its scalar in each output block, with the corresponding coefficient from the macro output matrix, and the external actions are orthogonal. Cross terms between centered independent leaf innovations vanish, even though various leaves may use the same output positions. Use the tower property for the weighted sum of leaf-input norm products, with the independent local orientations and the macro formula above; it is bounded between \(S_0^2 f_-^k\) and \(S_0^2 f_+^k\). This argument applies to actual pulled-back ring matrices at every node, not just purely tensored layouts.

## 3. Optional and sharp final leaf twirl

Flatten the s-by-s A operand and the transpose of the B operand at a trace leaf as vectors \(x,y\) of length \(m=s^2\). Before component products apply a common independent exact orthogonal basis to both vectors. Use the same axis/Walsh mixture at dimension \(m\), no signed output undo; \(m=1\) is the identity case. Exactness follows from invariance of \(x^\top y/s\). The quartic row formula proved above implies
\[
 \mathbb E\sum_{j=1}^m(x'_j y'_j)^2
   = \frac{\|x\|^2\|y\|^2+2(x^\top y)^2}{m+2}.
\]
After dividing by \(s^2\), this lies between \(1/(s^2+2)\) and \(3/(s^2+2)\) times \(\|a\|_{\mathcal R}^2\|b\|_{\mathcal R}^2\). Together with §2 and the leaf variance bound, this proves the displayed upper. If \(s\ge k\), \(f_+^k/2^k\le(1+1/(4s))^k\le e^{1/4}\).

Fast Walsh transforms at the central and final gauges need \(O(s^2\log(2s))\) linear work per scalar block of the unexpanded DPS algorithm (apply a length-\(4s\) transform to each external ring-coordinate row/column, not dense \(D^2\)-by-\(D^2\) arithmetic). A node with \(h\) remaining levels has \(O(16^h)\) such locations; \(16<48\), so summing over the tree gives the claimed cost. The rounded products themselves are exactly the stated count. This is an arithmetic-model count, not bit complexity; no unrounded dot-product, Walsh, or original DPS map is charged as a rounded primitive. Under ordinary finite linear stages, there are additional innovations not covered by this argument.

## 4. Lower on this algorithm's worst-input RMS, not on all algorithms

Use true independent adjacent binary SR, normal range with no overflow/underflow; an unrestricted exponent range is appropriate for asymptotics. Scale B by a single scalar \(\zeta\) uniform on \([1,2]\) for the proof, with its fixed value part of the adversarial input and not drawn by the algorithm. Condition on all wrapper orientations. Each scalar product before rounding is \(\zeta z\), with unchanged output weight, where \(z\) came from the unscaled B. For \(z\ne0\) at most two partial rounding cells intersect the ends of \([|z|,2|z|]\); their total covered length is at most \(8u|z|\). If \(u\le1/16\), the middle halves of the complete cells cover at least a quarter of the interval. Within these middle halves, adjacent stochastic choice has variance at least \(3\delta^2/16\); binary cell width \(\delta\) is at least \(u|\zeta z|\). Consequently the variance divided by \(\zeta^2\), averaged over \(\zeta\), is at least \((3/64)u^2z^2\). Exact zero contributes zero independently of scale.

Sum this lower bound with nonnegative squared scalar reconstruction weights. Average the independent final orientation and use the lower endpoint in its quartic formula; then apply the lower \(f_-^k\) path estimate. Therefore some scale of any fixed nonzero input pair, in this model, gives relative variance at least \((3/64) f_-^k/(s^2+2)\). For \(s\ge k\), \(J\ge8s^2\) and \((f_-/2)^k\ge1-k/(16s^2)\ge15/16\). The normalized RMS is thus bounded below in worst case by
\[
  \frac{\sqrt{45}}{32\sqrt{s^2+2}}(\sqrt2)^k.
\]
This formal sharpness is for the fixed trace-lift algorithm with the stated independent designs and optional leaf twirl; not for arbitrary s-dependent algorithms. It does not exclude other error suppression schemes, including more exact work/redundancy, nor is it a numerical timing claim.

## Reproduction and attribution

The random isotropy wrapper is prior: Malik and Becker, [Randomization of approximate bilinear computation for matrix multiplication](https://arxiv.org/abs/1905.07439). The elementary sphere-moment identities are proved explicitly above rather than claimed as new design theory. Reusing an exact real bilinear identity over an associative ring also is not new; the specific technical combination here is expanded-axis twirling and pushing normalized trace through the entire recursive scalar-coefficient reconstruction to logarithmic-size trace leaves, with the explicit sharp exact-linear rate/cost. D849/D850 already gave the finite complex and quaternion lifts; D851 does not claim their underlying rank formulas as original. The public tape is from the DPS factor repository pinned in D819: [Dumas–Pernet–Sedoglavic, arXiv:2603.18699v3](https://arxiv.org/abs/2603.18699v3), with the [pinned coefficient data](https://github.com/jgdumas/Fast-Matrix-Multiplication/tree/8d3f4339cd01c78fb1e939777453395b7c935281/FMM-plinopt-codegen/data).

Exact replay: verify_D851_embedded_trace_variance.py and verify-D851-embedded-trace-variance.json. The script rechecks 4,096 Brent coefficients and the two DPS invariants, literal enumeration of 6,528 O(4) orientations for a dense indefinite bilinear contraction, all quartic parity patterns for five dimensions, exact Walsh orthogonality through dimension 256, and 256 outputs of a nested trace computation with 2,304 genuinely noncommuting leaf pairs. The finite replay does not substitute for the dimension-uniform proof.

