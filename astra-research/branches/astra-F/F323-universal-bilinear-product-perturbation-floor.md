# F323 — Universal Frobenius product-perturbation floor for every exact matrix multiplication tape

Let an arbitrary real exact bilinear formula for the \(m\times k\) by \(k\times n\) matrix product use \(R\) scalar products, with coefficient factors \(U_t,V_t,W_t\) in trace order (\(W_t\) is \(n\times m\)). Let \(D=mkn\) and define
\[
  G=\sup_{\|A\|_F,\|B\|_F,\|Z\|_F\le1}
      \sum_{t=1}^R|\langle U_t,A\rangle\langle V_t,B\rangle
                      \langle W_t,Z\rangle|.
\]
This is the worst adversarial signed child-defect norm when each scalar multiplication is independently allowed a relative perturbation (and the linear operations are exact). It is **not** the termwise sum of atom norms used by the nuclear-norm literature and is not a lower bound for deterministic round-to-nearest.

**Theorem.** For every such tape \(G\ge\max(1,D/R)\). If \(R<D\), there is the strict refinement
\[
                 (RG)(RG-D)\ \ge\ (D-R)/6 .
\]
Further, if \(G=1\), every nonzero summand is a positive matched physical rank-one cycle; after the physical shuffle these summands are a product-vector tight resolution of \(I_D\). In particular \(R\ge D\), and the smallest possible count with \(G=1\) is exactly \(D\) by schoolbook. The strict quantitative refinement is not claimed optimal.

An immediate normwise precision consequence in the same adversarial **abstract model** is that square bilinear algorithms with \(R(N)\le C N^\omega\) cannot certify a uniform \(O(u)\) Frobenius forward bound at the same leaf roundoff \(u\) when \(\omega<3\). Their worst abstract error from multiplication perturbations alone is \(\Omega(u N^{3-\omega})\) when the inputs have norm at most one. To guarantee a fixed \(O(u_{\rm target})\) normwise bound in that model with equal precision across leaves requires at least \((3-\omega)\log_2N-O(1)\) guard bits above the target. For instance the worst allowable amplification of **any** \(O(48^L)\)-product bilinear tape on \(N=4^L\) is \(\Omega((4/3)^L)\) in Frobenius output, independent of signed orientation, branch guards, or rule selection. This is not a max-entry lower and does not compare unlike norms from F318–320.

## 1. Direct lower and exact perturbation interpretation

Freeze all linear preprocessing and reconstruction as exact. For scalar leaf product \(p_t=\langle U_t,A\rangle\langle V_t,B\rangle\) let its result be \((1+\delta_t)p_t\), with arbitrary \(|\delta_t|\le u\) (independent choices are **permitted**, not stochastically assumed). The amplification \(\sup_{\delta,A,B}\|\widehat C-C\|_F/u\) is exactly \(G\): for a chosen unit output dual \(Z\), choose the sign of each \(\delta_t\) to align its contribution in the dual functional, or zero when irrelevant. This is linear in the perturbations with no omitted higher-order term. For a recursive bilinear tape the \(R\) products in question are the flattened scalar leaves; the only operations except those products are linear, and zero perturbation on them is an admissible special case. Arithmetic with fused products that have no separate product perturbation, correlated defects required by specific deterministic rounding, or a more general nonbilinear circuit is not asserted covered.

Let \(\lambda_t=\|U_t\|_F\|V_t\|_F\|W_t\|_F\) and \(\tau_t=\operatorname{tr}(U_tV_tW_t)\). A single signed product aligned with its two unit inputs and output dual shows \(G\ge\lambda_t\). Exact matrix multiplication gives
\[
  \sum_t\tau_t=\sum_{i,j,\ell}\sum_t
        U_t(i,\ell)V_t(\ell,j)W_t(j,i)=D.
\]
We have \(|\tau_t|\le\lambda_t\) by Frobenius Cauchy and submultiplicativity. Thus \(RG\ge D\). This is precisely where the known nuclear value \(D\) enters; the sums of atom norms and \(G\) are not equal in general. The separate lower 1 follows because the all-plus sum represents the exact product, of bilinear Frobenius norm 1, attained by matched rank-one inputs.

## 2. Strict quantitative refinement via physical rearrangement

Shuffle the six physical indices by placing \((i,\ell,j)\) on the row and its distinct copy \((i',\ell',j')\) on the column. A tape atom becomes a \(D\times D\) matrix with entries \(U_t(i,\ell')V_t(\ell,j')W_t(j,i')\). Exact multiplication becomes \(I_D\). This is an isometry for Frobenius norms, not a rank-preserving ordinary tensor flattening.

For a nonzero atom normalize the factors to Frobenius norm 1 and put \(\alpha_t=|\tau_t|/\lambda_t\in[0,1]\). Each normalized factor has top singular value at least \(\alpha_t\): bound the cyclic trace by the operator norm of that factor times the unit Frobenius norms of the other two. Independently truncate the three factors to their leading rank-one singular term. Their matched slots need not align, but the physical reshuffle of the truncated tensor is a matrix of rank at most one. Before reshuffling the truncated tensor is an orthogonal component of the original atom, by orthogonality of each leading SVD term to its residual; consequently the squared Frobenius error is at most \(\lambda_t^2(1-\alpha_t^6)\). This is at most \(6 G(\lambda_t-|\tau_t|)\), using \(1-\alpha^6\le6(1-\alpha)\) and \(\lambda_t\le G\). Zero terms have zero approximation error.

The sum of the truncated reshuffles has rank at most \(R\), hence its distance from \(I_D\) is at least \(\sqrt{D-R}\) when \(D>R\) (restrict to its kernel and use an orthonormal basis there). On the other hand
\[
 \left\|I_D-\sum_t \widetilde M_t\right\|_F^2
 \le R\sum_t\|M_t-\widetilde M_t\|_F^2
 \le 6 R G\sum_t(\lambda_t-|\tau_t|)
 \le 6 R G(RG-D).
\]
This proves the claim without relying on compactness, rational coefficients, or a common gauge. It applies to every real exact tape with the prescribed count. The improvement beyond \(D/R\) is small numerically; it is not presented as a stronger asymptotic exponent.

## 3. Necessary geometry at \(G=1\)

For unit physical vectors \(a,b,c\) use the matched rank-one trace chain \(A=a b^\top, B=b c^\top, Z=c a^\top\). The exact trilinear value is 1. If \(G=1\), every summand's value must be nonnegative for every \(a,b,c\). For any nonzero atom choose \(c\) with both \(V_tc\ne0\) and \(W_t^\top c\ne0\), possible outside two proper linear subspaces. On the dense set of \(b\) with \(b^\top V_t c\ne0\), the two linear forms of \(a\), \(a^\top U_t b\) and \(a^\top W_t^\top c\), must have a product of one fixed sign (depending on \(b,c\)) for all \(a\). Hence their normals are proportional or one is zero; otherwise the two-form map on \(a\) surjects onto \(\mathbb R^2\) and both signs occur. Density gives \({\rm im}(U_t)\subseteq{\rm span}(W_t^\top c)\), and cycling the argument shows all three factors are rank one, with their incident physical directions matching projectively. The net sign must be positive, by taking a chain on their own matching directions. The positive reshuffle is therefore
\[
   \lambda_t (a_t\otimes b_t\otimes c_t)(a_t\otimes b_t\otimes c_t)^\top
\]
after normalizing the physical vectors. Their sum is \(I_D\); this establishes the necessary resolution geometry. No converse for arbitrary product-vector tight frames is asserted. For ordinary schoolbook \(G=1\) by \(\||A||B|\|_F\le\|A\|_F\|B\|_F\), so the count at this endpoint is exactly \(D\).

## Literature and exact replay

[Derksen, matrix multiplication tensor SVD](https://arxiv.org/abs/1308.3860) supplies the known nuclear norm/orthogonal standard decomposition, and [Dai–Lim, numerical stability and tensor nuclear norm](https://arxiv.org/abs/2207.08769) treats the termwise sum as growth factor and gives forward-error **upper** bounds. Here the nuclear certificate is explicitly converted into a worst-admissible product-perturbation lower for signed \(G\); the strict gap uses the new physical-rank truncation argument, and the endpoint uses the rank-one-chain sign test. These are scope distinctions, not claims to priority on the nuclear norm. No lower for realizable rounding-to-nearest, a compensated algorithm outside these hypotheses, or an arbitrary model of finite precision.

Run `python3 f323-replay/check_physical_reshuffle_and_leaf_witness.py`. It checks all entries of the reshuffle for exact Strassen, the public DPS and two rectangular/degenerate schoolbook shapes, verifies trace totals and direct one-leaf perturbation witnesses (squared \(8,16,1,1\)), and tests a noncoordinate matched product projector. No publication.
