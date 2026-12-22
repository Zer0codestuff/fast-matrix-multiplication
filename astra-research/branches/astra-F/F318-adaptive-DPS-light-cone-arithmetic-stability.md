# F318 — Adaptive exact DPS/schoolbook recursion: greater signed stability at the DPS arithmetic exponent

Let \(D\) denote the published real dyadic exact 48-product formula on 4×4 inputs [Dumas–Pernet–Sedoglavic](https://arxiv.org/pdf/2603.18699v3) with the signed physical orientation group of F316, and \(S\) the ordinary 64-product 4×4 schoolbook formula. There is one deterministic nonstationary recursion using \(D,S\) with all three properties at \(N=4^L\):

* It multiplies exactly in exact arithmetic and uses between \(48^L\) and \((3/2)48^L\) scalar products, and \(O(48^L)\) linear operations.
* Its adversarial signed child-defect propagation factor, with Frobenius inputs and max-entry output, is at most \(D_0(L+1)^3 B^L\), \(B=(251/192)\sqrt2=1.8487896\ldots\), for absolute \(D_0\). Thus its base per binary size level is at most \(\sqrt B=1.3597020\ldots\), below the **exact** \(8^{1/4}=1.6817928\ldots\) restricted-orientation propagation rate of using DPS at every node. The extra schoolbook nodes are essential to the comparison. No matching lower is asserted overall or for actual floating point.
* For the unreset tree at its exact \(O(48^L)\) work, the first-order **actual** roundoff coefficient is also \(O((L+1)^3 B^L)\) uniformly over inputs and admissible primitive relative perturbations when depth is held fixed and \(u\downarrow0\). This need not hold with a uniform finite \(u_0\) over all depths.
* For every \(\varepsilon>0\) and any \(b>\sqrt B\), a fixed finite prefix macro from this tree gives a bona fide forward error bound \(C u b^{\log_2N}\) for all sizes and sufficiently small \(u\), with arithmetic work \(O(N^{\log_4 48+\varepsilon})\). The setup size, prefactor and allowed \(u\) depend on the requested tradeoff. This finite-\(u\) statement is not the identical \(O(48^L)\) stationary tape, and does not promise a practical \(u\).

The underlying idea is to spend supplementary products only on branches with an accumulated high amplification score. A positive martingale bound measures these rare branches in the **arithmetic** path measure, while a different matrix concentration bound gives simultaneous control over **all** outputs. No observed speed/accuracy, product-count record, or claim external to this model.

## 1. Exact local weighted frames and the debt test

Use trace convention \(x=(j,i)\), and let \(u_t,v_t,w_t\) be the DPS factors at term \(t\), with squared input form norms \(e_t=\|u_t\|^2,f_t=\|v_t\|^2\). For each active output incidence define \(\lambda_{t,x}=|w_t[x]|\sqrt{e_t f_t}\). Define the row and column masses
\[
 a_{t,x}=e_t^{-1}\sum_k u_t[i,k]^2,\qquad
 b_{t,x}=f_t^{-1}\sum_k v_t[k,j]^2.
\]
Let \(r_{t,x}=6/5\) if \(a_{t,x}<b_{t,x}\), \(5/6\) if \(a_{t,x}>b_{t,x}\) and 1 if equal. These flags use the transported physical row and column, so their law transforms covariantly. The raw rank-one PSD atoms are
\[
 P_{x,t}=\frac{\lambda_{t,x}r_{t,x}}{e_t}u_tu_t^\top,\qquad
 Q_{x,t}=\frac{\lambda_{t,x}}{r_{t,x} f_t}v_tv_t^\top.
\]
Weights for inactive incidences are zero. Their geometric mean of scalar factors is exactly \(|w_t[x]|\), as required by the signed Cauchy bound. The two norms are \(\lambda r,\lambda/r\). Define the term score \(\Lambda_t\) by maximizing both norms over its output incidences. The exact score distribution is \(\sqrt2\) times \((3/5,6/5,2)\) with multiplicities \((8,28,12)\). Under full physical signed permutations the mean atom sum is diagonal on each input leg (same sign-character argument as F316). Its values are \((251/192)\sqrt2\) on the matching row or column of \(x\), \((175/192)\sqrt2\) off that row or column. Indeed contraction over the old output \(i,j\) and uniform old inner coordinate averages the matching masses \(\lambda r a\) and \(\lambda b/r\) with denominator \(4^3\), and the complementary masses with an extra divisor 3. The included replay computes all of these numbers on the exact pinned coefficient triplet; the trace output indexing is transposed, not silently confused with physical \(C\). In the schoolbook step every atom norm is ≤1, every term score is 1, and both sums at any fixed output are orthogonal coordinate projections of rank 4.

Each arithmetic node carries \(h>0\) and a one-bit cooldown state. Initialize \(h=1/8\) with no cooldown. When \(h<1\) and not in cooldown use DPS and assign each child \(h\leftarrow h\Lambda_t/B\). At the first node with \(h\ge1\) use a two-level burst of schoolbook: retain exactly two consecutively forced levels along all descendant paths of the burst (or truncate at a horizon), dividing \(h\) by \(B\) at each schoolbook step. Resume DPS until the next threshold hit. The state rules ignore orientations, input values, errors, and the query output coordinate. In particular no terminal chosen for the norm analysis changes the algorithm. The invariant \(h\le H=2\sqrt2/B<2\) follows since each crossing from below threshold overshoots by at most \(H\), and schoolbook decreases \(h\). For any depth-\(L\) path (even a truncated burst), \(\prod \Lambda_t=B^L h_L/h_0\le16B^L\), so every PSD path atom has cap \(16B^L\).

## 2. Uniform arithmetic cost, with no average-case assumption on inputs

Pick one child uniformly among the 48 or 64 labeled children at each node, solely as an auxiliary arithmetic path probability. On DPS-only portions \(h\) is a positive supermartingale because the score's expectation is \((13/10)\sqrt2<B\). Starting at \(h=s<1\), the probability to ever hit 1 before an intervening schoolbook burst is at most \(s\) by optional stopping at the first hit or finite horizon, then monotone convergence. This is a probability over term labels, not a random input model. Its transition laws are independent of orientations because the term scores are invariant.

After a complete two-level burst the starting value is at most \(2\sqrt2/B^3=q=(192/251)^3\). Thus the number \(J_L\) of bursts begun before depth \(L\) satisfies \(\Pr(J_L\ge j)\le(1/8)q^{j-1}\), by the conditional hitting bound at each regeneration. Let \(S_L\) count schoolbook levels actually encountered; \(S_L\le2J_L\). If \(T_L\) is the leaf count, exact path-probability cancellation gives \(T_L/48^L=\mathbb E[(4/3)^{S_L}]\); every leaf's weighted probability is \(48^{-L}\). Hence, with \(c=(4/3)^2=16/9\),
\[
 \frac{T_L}{48^L}\le
  1+(c-1)\sum_{j\ge1}c^{j-1}\Pr(J_L\ge j)
 \le 1+\frac{c-1}{8(1-cq)}
 =\frac{49039595}{33226344}<\frac32 .
\]
Here \(cq<1\) exactly. No assumption of identical independent increments across bursts is necessary. A depth-\(j\) node handles subblocks of squared dimension proportional to \(16^{L-j}\). The number of such nodes has the same uniform count bound, so \(\sum_{j=0}^{L-1}O(48^j16^{L-j})=O(48^L)\) linear work; exact signs and reindexing at any fixed node fit this bound. This proves the claimed arithmetic exponent on the nonstationary exact algorithm.

## 3. Signed propagation simultaneously at every depth

Condition on an oriented prefix. For each of the two input frames and each prefix output word, write \(\Gamma=\sum_p A_p\) with rank-one PSD tensor atoms along arithmetic paths. A next-level local sum on each DPS path uses independent uniform physical orientation; on a schoolbook path it is the deterministic coordinate projection. Thus the conditional mean of \(\Gamma'=\sum_p A_p\otimes X_p\) is \(\preceq B\Gamma\otimes I\), even though the law is not common across paths. This PSD inequality uses \(A_p\succeq0\) and the separate mean cap at each path. The orientation choices are used only for existence and will be fixed.

One has \(\|X_p-\bar X_p\|\le144\) by the local PSD atom cap <3 and ≤48 terms in DPS (schoolbook cap still ≤1). Also \(A_p^2\preceq16B^L A_p\). Thus the range bound is \(2304 B^L\) and the variance cap is \(144^2\cdot16 B^L\|\Gamma\|\). Use [Tropp matrix Bernstein](https://arxiv.org/abs/1004.4389) with log tail \(20(L+1)\), matrices of dimension at most \(16^{L+1}\) and two tests per each of \(16^{L+1}\) words. The union failure probability is below one and the simultaneous chosen bounds are
\[
 \|\Gamma'\|\le B\|\Gamma\|+
 3700\sqrt{B^L\|\Gamma\|(L+1)}+31000 B^L(L+1).
\]
Since \(B>1\), \(D_0=2^{34}\) suffices to induct \(\|\Gamma_L\|\le D_0(L+1)^3 B^L\): the added terms divided by \(B^L\) are no larger than \((3700\sqrt{D_0}+31000)(L+1)^2 < D_0(L+1)^2\), far below the change of the cubic polynomial multiplied by \(B\). The initial frame is [1]. At every layer choose the first feasible orientation assignment using exact comparisons in \(\mathbb Q(\sqrt2)\); no efficient-search claim. The guarded scores and counts do not depend on these choices.

Cauchy–Schwarz on the two signed frames bounds the error-amplification kernel for arbitrarily norm-bounded signed child defects by the geometric mean of their top eigenvalue bounds. This remains valid for arbitrary Frobenius block arrays, since their PSD Grams have trace the corresponding squared input norms. At no point do we claim arbitrary child norms or signs are attainable by actual rounding.

### First-order actual rounding at the same exact arithmetic bound

Fix a depth \(L\) and freeze all primitive relative perturbation parameters in \([-u,u]\). The entrywise error is a finite polynomial in those parameters, bilinear in the inputs. The homogeneous linear part is the sum of the contributions where exactly one primitive operation is perturbed. Group these by arithmetic node depth \(j\). Within any given node, all descendants and every other node are exact for such a linear contribution. Local perturbations of either input map may therefore be applied to **exact** subproducts, and the node's combined linear error is bounded entrywise by \(C_0 u\) times the product of its exact transformed input-block Frobenius norms. The constant \(C_0\) is uniform because only the two fixed local SLPs and their signed physical orientations occur; it also covers scalar leaf products at depth \(L\).

The rest of the contribution travels through exact upper-level maps. At fixed depth \(j\) the actual transmitted linear node errors are a subset of the independently admissible child defects measured by §3 for prefix \(j\). Summing those prefix bounds gives
\[
  \sup_{\|A\|_F,\|B\|_F\le1,\ |\delta_\ell|\le u}
   \|\widehat C-C\|_\max
  \le C_1 u (L+1)^3 B^L + O_L(u^2).
\]
Here \(\sum_{j=0}^L (j+1)^3 B^j\le (L+1)^3 B^L/(1-B^{-1})\). For each fixed \(L\) the higher-degree remainder is uniform in the indicated inputs/parameters, since the finite error polynomial has bounded bilinear coefficients; its bound is not asserted independent of \(L\). Thus the first-order upper is an actual error statement, but not a uniform finite-\(u\) theorem for the unreset tree.
## 4. Actual forward error at any strictly larger rate, with arbitrarily small exponent slack

For any stipulated \(b>\sqrt B\), take a depth \(s\) prefix with signed factor \(g\le D_0(s+1)^3 B^s<b^{2s}\), and make \(s\) large enough for \(\log_{4^s}(3/2)\le\varepsilon\). Repeat the whole macro (which resets the debt at its boundary) as an exact recursive formula. The product count of this fixed macro is \(T_s\le(3/2)48^s\); its exact linear work is finite. Thus repeated work is \(O(N^{\log_4 48+\varepsilon})\). The DPS SLP has correct literal positive path envelopes and \(6,7,8\) rounded addition depths (F310), and the schoolbook map has at most 3 rounded additions per output reduction. The macro path depth sum is bounded by \(21s\). The signed decomposition and absolute perturbation source of F316 §3 give \(E_{k+1}\le[g+\eta G]E_k+\eta G\) for \(\eta=(1+u)^{21s}-1\) and a fixed finite \(G\); the macro may have mixed leaves, but the proof only uses its one set of exact linear forms and uniform positive path envelopes. Choose \(u_0>0\) so \(g+\eta G<b^{2s}\) on \(0<u\le u_0\); the geometric series and finite tails prove the stated error. Arithmetic assumptions: normal-range binary arithmetic, exact signs and powers-of-two scaling. The unreset tree has the sharper uniform count in §2 and the signed bound in §3, but this paragraph does not supply a uniform finite-\(u\) forward theorem for that unreset tree.

## Reproduction and scope

Run `python3 f318-replay/check_adaptive_signed_DPS_cost.py`, extending the F316 source pin/Brent/twirl verification. Exact replay: DPS entry means and max atom distribution (both legs), 4096 schoolbook Brent coefficients and projected schoolbook frames, exact state-count and threshold dynamics through 32 quaternary depths. Comparison levels are explicitly distinguished: F316 exact propagation base for a DPS-only orientation tree, here upper for a DPS/schoolbook tree with uniformly bounded arithmetic overhead, D820 concrete finite-\(u\) bounds for repeating the original single DPS SLP. For nonuniform schedules, see also [Ballard et al.](https://epubs.siam.org/doi/abs/10.1137/15M1032168); signs, nonuniform recursion, and switching to schoolbook are not claimed new themselves. No publication.
