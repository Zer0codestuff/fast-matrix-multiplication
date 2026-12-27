# A subset lift for Gaussian tensor sums

## Status and scope

TR-18 remains open in this note. The results here concern arbitrary real matrices, tensors with a two-block factorization, and in particular arbitrary entrywise nonnegative tensors with no restriction on the dependence between their entries. There is also a polynomial obstruction to extending this particular factorization argument to every signed tensor.

Use independent real standard Gaussians throughout. Let
\[
 J_p(T)=\sup_{\|x_j\|_p\le1}|T(x_1,\ldots,x_r)|,\qquad
 I_p(T)=\sup_{\|x\|_p\le1}|T(x,\ldots,x)|.
\]
All indices run from 1 to \(d\ge2\), \(r\ge2\), \(2\le p<\infty\), and \(N\ge1\). Write \(a=1/2-1/p\). For a symmetric form, \(I_p\le J_p\le (r^r/r!)I_p\). Indeed, expand
\[
 2^r r! T(x_1,\ldots,x_r)
 =\sum_{\epsilon\in\{-1,1\}^r}(\prod_j\epsilon_j)
 T(\sum_j\epsilon_jx_j,\ldots,\sum_j\epsilon_jx_j).
\]
Only permutations survive. Each sum has norm at most \(r\). Conversely an arbitrary form becomes a symmetric polynomial on \(rd\) coordinates by taking \(P(x)=T(x_1,\ldots,x_r)\) on consecutive blocks and averaging its coefficient tensor over the permutations. Its diagonal norm is exactly \(r^{-r/p}J_p(T)\) by the arithmetic-geometric mean inequality on the block norms to power \(p\), with equality by scaling maximizers. This map is linear.

**Theorem 1.** Suppose \(p\ge 2\lceil r/2\rceil\). For arbitrary real forms,
\[
 \mathbb E J_p(\sum_i g_iT_i)
 \le K\left(\sum_i J_p(|T_i|)^2\right)^{1/2},
\]
where absolute values inside \(J_p\) are entrywise. In particular this gives the requested dimension exponent for all nonnegative symmetric forms, and for forms with arbitrary signs and bounded ratio \(J_p(|T_i|)/I_p(T_i)\). For even orders the threshold is \(r\), for odd orders it is \(r+1\). Neither ranks nor common supports enter. A more general signed version follows below.

Here are explicit constants, using natural logs except where marked.
\[
 L=d^{2a},\quad q=\lceil\log_2( (r+2)Nd^r )\rceil,\quad
 M=\lceil2L\rceil+q+1,\quad h=\lceil\log(2(d+1)^{rM})\rceil,
 \quad K=1+2^{r+1}(q+1)^{r/p}\sqrt{2eh}.
\]
In particular \(K=O_r(d^a\log^{1+r/p}(2+dN))\) since \(L\ge1\), \(M=O_r(L\log(2+dN))\). The proof gives the same formula for other factorizations even when \(p<2\lceil r/2\rceil\).

**Theorem 2.** For arbitrary signed matrices and every \(p\ge2\),
\[
 \mathbb E J_p(\sum_i g_iT_i)
 \le 2\gamma_p d^a\sqrt{2e\lceil\log(2d)\rceil}
 (\sum_i J_p(T_i)^2)^{1/2},\qquad
 \gamma_p=(\mathbb E|g_1|^p)^{1/p}.
\]
The symmetric diagonal version costs at most another factor two. No priority claim is made for this matrix result.

## The signed factorization bound

In a nonempty proper split \(A,B\) of the modes, denote tuples on the two sides by \(u,v\). A nonnegative array \(D\) on side \(A\) is admissible if
\[
 \sum_u D(u)\prod_{j\in A} x_j(u_j)^2\le1
 \quad(\|x_j\|_p\le1).
 \tag{1}
\]
Use the analogous definition on \(B\). A factorization of cost \(c\ge0\) means
\[
 T(u,v)=c\sqrt{D(u)}\,H(u,v)\sqrt{E(v)},\qquad
 D,E\text{ admissible},\quad \|H\|_{2\to2}\le1.
 \tag{2}
\]
Each entry has magnitude at most \(c\), by unit coordinate tests. Different summands may use different splits. We prove
\[
 \mathbb E J_p(\sum_i g_i T_i)\le K(\sum_i c_i^2)^{1/2}. \tag{3}
\]
One may use a finite sum of factorizations per tensor with total cost \(c_i\). This follows by adding the corresponding matrices before the Gaussian estimate and adding the deterministic errors. The same coefficient \(g_i\) multiplies all pieces.

### Nonnegative majorants give (2)

Set \(c=J_p(|T|)\). Skip zero tensors. First take strictly positive coefficients for the majorant \(F\ge|T|\), with \(c=J_p(F)\). Maximize \(F\) on nonnegative unit vectors \(w_j\). For fixed other arguments the linear functional in each slot is strictly positive, so equality in Hölder gives all \(w_j(k)>0\) and the coefficient in position \(k\) is \(c w_j(k)^{p-1}\). Thus
\[
 \mu(u,v)=F(u,v)\prod_j w_j((u,v)_j)/c
\]
is a probability law with one-coordinate marginals \(w_j(k)^p\). Set \(D(u)=\mu_A(u)/\prod_{j\in A}w_j(u_j)^2\), and similarly \(E\). For \(2|A|\le p\), Hölder with exponents \(p/2\) and a constant factor for any unused reciprocal exponent gives
\[
 \mathbb E_\mu\prod_{j\in A}|x_j/w_j|^2
 \le\prod_{j\in A}(\mathbb E_\mu |x_j/w_j|^p)^{2/p}\le1.
\]
This proves (1), and the same holds on \(B\) for a balanced split. Take
\(H(u,v)=(T/F)(u,v)\mu(u,v)/\sqrt{\mu_A(u)\mu_B(v)}\).
Cauchy-Schwarz under \(\mu\) on the functions \(|b(u)|/\sqrt{\mu_A(u)}\) and \(|z(v)|/\sqrt{\mu_B(v)}\) gives \(|b^THz|\le\|b\|_2\|z\|_2\). Substitution proves (2). For zeros take \(F=|T|+\delta\) entrywise and send \(\delta\downarrow0\). The costs converge by the triangle inequality and all arrays in (2) lie in compact sets. This proves Theorem 1 given (3).

### Bernoulli representation

For fixed test vectors let
\[
 t_{jk}=(1-\sqrt{1-x_j(k)^2})/2,\qquad
 b_{jk}=(\sqrt{1-t_{jk}},\operatorname{sgn}(x_j(k))\sqrt{t_{jk}}).
\]
Take sign zero to be one. Then \(t_{jk}\le x_j(k)^2\), and the product of the two coordinates is \(x_j(k)/2\). The unit vector \(b=\bigotimes_{jk} b_{jk}\) is indexed by \(r\) subsets of \([d]\). Its squared coordinates give independent Bernoulli inclusions of probabilities \(t_{jk}\).

For each tuple \((u,v)\), a matrix \(U_{uv}\) changes one bit per mode. In \(A\) the row has the selected bit one and the column zero. In \(B\) the row has zero and the column one. Other bits match. Such entries equal one and all others vanish. Therefore
\[
 b^TU_{uv}b=2^{-r}\prod_j x_j((u,v)_j).
 \tag{4}
\]
The unselected bits in this sum have the independent law above, even if a selected coordinate is zero, in which case every contribution vanishes.

### Cutoffs and the uniform error

For subset tuples \(R\) put
\[
 F_D(R)=\sum_{u:\ u_j\in R_j\ (j\in A)}D(u),\qquad
 B_A=2(q+1)^{2|A|/p}.
\]
Use \(F_E,B_B\) on the column side. Start from \(\sum T(u,v)U_{uv}\). Keep only rows and columns with every subset size at most \(M\), rows with \(F_D\le B_A\) and columns with \(F_E\le B_B\). Call the result \(Z_T\), using zero entries for failed weight tests on the common size-restricted space. Its dimension is at most \((d+1)^{rM}\) by listing each subset in order and padding with zeros.

Fix any tuple in (4). In each mode one bit is forced and the others have the product law. For the unforced count \(Y\), \(\mathbb E 2^Y\le\exp(\sum_k t_{jk})\le e^L\) by Hölder. Thus the probability either size exceeds \(M\) in that mode is at most \(2^{-q}\), since \(2\log 2>1\).

For the row weight, even after forcing up to \(m\) inclusions per mode in \(A\), the expected weight is bounded by \((1+m)^{2|A|/p}\). Indeed the inclusion probabilities \(z_j(k)\) have \(\sum_k z_j(k)^{p/2}\le1+m\). Apply (1) to \(z_j^{1/2}/(1+m)^{1/p}\) using independence. Initially one inclusion is forced in each such mode. Expand \(F_D^q\) into products of indicators with nonnegative coefficients. Conditioning on the first \(s\) tuples being included forces at most \(1+s\) inclusions per mode and leaves all remaining bits independent. Terms of probability zero can be dropped. Successive summation gives
\[
 \mathbb E F_D^q\le\prod_{s=0}^{q-1}(2+s)^{2|A|/p}
 \le(q+1)^{2q|A|/p}.
\]
Markov's inequality bounds rejection by \(2^{-q}\). The column proof is identical. By a union bound the discarded fraction for every tuple is at most \((r+2)2^{-q}\). All contributions for a fixed tuple have the same sign. Writing \(b_0\) for the size-restricted vector of norm at most one, (4) gives uniformly
\[
 |T(x_1,\ldots,x_r)-2^r b_0^TZ_Tb_0|
 \le d^rc(r+2)2^{-q}\le c/N. \tag{5}
\]
The matrices were defined independently of the test vectors.

### Operator bound

For each common context \(C\) of unselected bits (selected positions set to zero), an allowed row is \(C+u\), adding the selected bits only in \(A\), and an allowed column is \(C+v\), adding them only in \(B\). Require the added positions to be absent in their respective contexts. This enumerates each transition once. The row test depends only on \(C,u\), the column test only on \(C,v\). For any vectors \(y,z\), restriction to this context and (2) bound the absolute contribution by
\[
 c\Big(\sum_{u\text{ allowed}} D(u)y(C+u)^2\Big)^{1/2}
 \Big(\sum_{v\text{ allowed}} E(v)z(C+v)^2\Big)^{1/2}.
\]
Sum over contexts by Cauchy-Schwarz. A row is counted with weight at most \(F_D(R)\) because each present tuple specifies one context by deletion. Its retained weight is at most \(B_A\), and likewise for columns. Hence
\[
 \|Z_T\|_{2\to2}\le c\sqrt{B_AB_B}=2c(q+1)^{r/p}. \tag{6}
\]

### Gaussian matrix estimate and conclusion

For real rectangular matrices \(Z_i\) take their symmetric dilations \(S_i\) with zero diagonal blocks and off-diagonal blocks \(Z_i,Z_i^T\). Their norms equal the original operator norms by squaring. Put \(S=\sum_i g_i S_i\), \(V=\sum_i S_i^2\) and let \(n\) be the dilation size. For every integer \(m\ge1\),
\[
 \mathbb E\operatorname{tr} S^{2m}\le n(2m-1)!!\|V\|^m.
\]
Indeed Gaussian integration by parts (integrate the derivative of the Gaussian density against the polynomial, with zero boundary term) gives the sum over \(i\) and \(0\le l\le b'=2m-2\) of
\(\mathbb E\operatorname{tr} S_i S^l S_i S^{b'-l}\).
In the eigenbasis of \(S\), bound each eigenvalue product in absolute value by the weighted arithmetic mean of the corresponding absolute powers \(b'\) with weights \(l/b',1-l/b'\). Symmetry of the squared entries gives at most \(\operatorname{tr} S_i^2 S^{b'}\), also directly true for \(b'=0\). Summing over \(i\) gives at most \(\|V\|\operatorname{tr} S^{b'}\) per \(l\). Induction proves the claim. As the even trace dominates the operator norm to that power, for \(m\ge\log n\)
\[
 \mathbb E\|S\|\le\sqrt{2em}\|V\|^{1/2}. \tag{7}
\]
Use \(m=h\), \(\|V\|\le\sum_i\|Z_i\|^2\), (5), (6), and \(N^{-1}\sum c_i\mathbb E|g_i|\le(\sum c_i^2)^{1/2}\). This gives (3).

## Proof of Theorem 2

We give a separate, shorter argument. Put \(s=p/(p-2)\), with \(s=\infty\) at two. For a matrix \(T\) there is a nonnegative diagonal \(P\) with diagonal in the unit \(\ell_s\) ball such that
\[
 TT^T\preceq \gamma_p^2 J_p(T)^2 P.
 \tag{8}
\]
Here \(\preceq\) denotes positive semidefinite order. To see it, let \(Q\succeq0\) and take a centered Gaussian vector \(X\) of covariance \(Q\) by applying its positive square root to standard Gaussians. Then
\[
 \operatorname{tr}(QTT^T)=\mathbb E\|T^TX\|_2^2
 \le J_p(T)^2\mathbb E\|X\|_p^2
 \le J_p(T)^2\gamma_p^2\|\operatorname{diag}Q\|_{p/2}.
\]
The first bound uses \(B_2\subset B_p\), the second Jensen. The last norm is \(\max_P\operatorname{tr}(QP)\) by Hölder duality. If (8) failed, the closed convex set of matrices \(\gamma_p^2 J_p(T)^2 P-R\), \(R\succeq0\), would omit \(TT^T\). It is closed by compactness of the diagonal choices. The difference of the omitted point and its closest point in this set strictly separates them under the trace pairing, by differentiating squared distance along segments from the closest point. This separator must be positive semidefinite since subtracting arbitrary positive multiples of any rank-one positive matrix stays in the set. That contradicts the trace bound. This proves (8), and transposing gives \(T^TT\preceq \gamma_p^2J_p(T)^2 P'\).

Let \(S^2=\sum_i J_p(T_i)^2>0\), with the zero case immediate. Set
\[
 W=d^{-2a}I+S^{-2}\sum_i J_p(T_i)^2P_i,
 \qquad W'=d^{-2a}I+S^{-2}\sum_i J_p(T_i)^2P'_i.
\]
Their diagonals have \(\ell_s\) norm at most two, and both dominate \(d^{-2a}I\). For \(Z_i=W^{-1/2}T_i(W')^{-1/2}\),
\[
 \sum Z_i Z_i^T\preceq d^{2a}W^{-1/2}(\sum T_iT_i^T)W^{-1/2}
 \preceq d^{2a}\gamma_p^2 S^2 I.
\]
The transpose bound is the same. Apply (7) to the dilations and use \(\|W^{1/2}x\|_2\le\sqrt2\|x\|_p\) and its primed version. This proves Theorem 2.

## Polynomial cost of the missing signed extension

For any split, a piece (2) satisfies
\[
 \sum_{u,v}|T(u,v)|
 \le c\sqrt{\sum D\sum E}\,\|H\|_F
 \le c d^{r/p+\lfloor r/2\rfloor/2}.
 \tag{9}
\]
Indeed use the flat vectors in (1), and bound the squared Frobenius norm by the smaller matrix dimension using the row and column norms. This persists for total cost under arbitrary additive decompositions and splits by the triangle inequality.

For each \(d,r\) there is a sign array \(T\) with
\[
 J_p(T)\le C_r d^{(r+1)/2-r/p},
 \quad C_r=2\sqrt{2(\log 4+r\log(1+4r))}.
\]
On the Euclidean unit ball choose a maximal \(1/(2r)\)-separated set. The balls of half that radius are disjoint up to boundaries and contained in the ball of radius \(1+1/(4r)\), so the net size is at most \((1+4r)^d\). For independent sign entries, at any fixed product point the coefficients have squared sum at most one, giving tail \(2e^{-t^2/2}\) by the exponential moment bound \(\cosh u\le e^{u^2/2}\) from the power series and optimization of Markov's inequality. Use \(t=C_r\sqrt d/2\). The union bound on the product net is at most \(2\cdot4^{-d}<1\). Replacing arguments successively by net points costs at most \(J_2(T)/2\), so \(J_2(T)\le2t\) for some choice. Scale arguments by \(d^a\) for the claim.

Thus even the best total cost divided by \(J_p(T)\) can be at least
\[
 C_r^{-1}d^{(\lceil r/2\rceil-1)/2}.
\]
This also holds up to order-dependent constants for symmetric arrays. Use the block symmetrization above in dimension \(rd\). All \(r!\) block placements are disjoint, each scaled by \(1/r!\), so the entrywise sum remains \(d^r\), while the diagonal norm is \(r^{-r/p}J_p(T)\). Use (9) in dimension \(rd\). This obstruction is about the proof method only. A single such tensor has Gaussian ratio \(\sqrt{2/\pi}\).

## Reductions and counterexample checks

**Dependence on the number of summands.** Put \(m=\binom{d+r-1}{r}\), the number of degree-\(r\) monomials by counting weak compositions. Identify symmetric tensors with their \(m\) coordinates. Ignore zero terms and write \(T_i=\sqrt{w_i}u_i\) with \(I_p(u_i)=1\). Preserve simultaneously \(\sum w_i\) and \(\sum w_i u_i u_i^T\). When more than \(1+m(m+1)/2\) terms remain, the vectors \((1,u_i u_i^T)\) are dependent. Take a nonzero relation \(b\) and subtract \(b_i\min_{b_j>0}w_j/b_j\) from each weight. The first coordinate forces both signs. The new weights are nonnegative and at least one vanishes. Iteration terminates and preserves the Gaussian law since the covariance determines a centered Gaussian, as seen from its characteristic function. The denominator is unchanged. This works also for an entrywise sign restriction because surviving tensors are positively rescaled. Thus polynomial \(N\) suffices for TR-18. To refute the claim one needs growth beating every fixed logarithmic exponent, which need not be polynomial.

**Lower examples.** For \(d=m+1\) take the polynomials \(x_0^{r-1}x_j\), \(1\le j\le m\). The norm of a combination is
\[
 ((r-1)/r)^{(r-1)/p}r^{-1/p}\|c\|_{p/(p-1)}.
\]
Optimize first in the last block by Hölder and then maximize \(t^{r-1}(1-t)\) at \(t=(r-1)/r\) for \(t=|x_0|^p\). Hence the Gaussian ratio is at least \(\sqrt{2/\pi}m^a\), using the flat sign test and the Gaussian absolute mean by direct integration. These tensors are nonnegative. At \(p=2\), index \(d=2^n\) diagonal coordinates by sign strings \(s\) and use \(P_i(x)=\sum_s s_i x_s^r\). Each diagonal norm is one and every combination has norm \(\sum_i|c_i|\) by a coordinate test and \(\sum|x_s|^r\le1\). This gives \(\sqrt{2n/\pi}\). In particular the logarithmic obstruction already occurs without a Clifford representation.

**One-coordinate slices.** For disjoint blocks and \(P_i(x,y,z)=x_i y^TM_i z\), maximization of the three block scales gives \(I_p(P_i)=3^{-3/p}J_p(M_i)\). Hölder in the first block bounds the norm of the sum by \(3^{-3/p}\|(g_iJ_p(M_i))_i\|_{p/(p-1)}\). Jensen on its Euclidean norm gives ratio at most \(N^a\), with \(N\) at most the ambient dimension. This includes arbitrary Walsh, permutation and signed slices in this form.

**Signed Steiner cubics.** In a Steiner triple system on \(d\) vertices each pair occurs in one triple, and each vertex occurs in \(k=(d-1)/2\) triples by counting the incident pairs. For line coefficients \(b_e\), use Cauchy-Schwarz over incidences \((i,e)\), pairing \(b_e x_i\) with the product on the other two vertices. For \(\|x\|_2=1\) this gives
\[
 9\left|\sum_e b_e\prod_{i\in e}x_i\right|^2
 \le \left(\max_i\sum_{e\ni i} b_e^2\right)\sum_{j<l}x_j^2x_l^2
 \le \frac{d-1}{2d}\max_i\sum_{e\ni i} b_e^2 .
\]
With \(b_e=1\) the flat vector attains equality and the norm is \(k/(3\sqrt d)\). The same holds for signs induced by vertex signs. For \(N\) such forms the Gaussian combination has line coefficients of variance \(N\). Bounding by the maximum absolute line coefficient and using the Gaussian maximum estimate below gives ratio at most \(\sqrt{2\log(2dk/3)}\).

In the Fano plane take the seven triples on \(1,\ldots,7\) with binary XOR zero. Enumerating all vertex signs produces 16 line words. Take the eight words having first sign negative as the input forms. The seven columns are orthogonal with squared length eight. Over all 256 Rademacher combinations the maximum dot product of the resulting line coefficients with a line word has histogram
\[
 (0,2),\ (8,70),\ (10,112),\ (12,56),\ (14,16),
\]
where each pair records value and frequency. These are flat-vector tests only. Their mean is \(2576/256\), so the Gaussian ratio is at least \(\sqrt{2/\pi}\,2576/(256\cdot7\sqrt8)\) by Jensen conditioning on the Gaussian signs. The upper bound above excludes a polynomial violation from this family in all dimensions.

**Tensor powers.** For diagonal sign examples the coefficients under independent Gaussian summation at power \(k\) do not factor. The diagonal coordinates number \(D=d^k\), and each has variance at most the sum of squared individual diagonal norms. For any centered Gaussian coordinates with variance at most \(s^2\), Jensen on the exponential of their maximum absolute value and the bound by the sum of both signed exponentials give \(\mathbb E\max|X_j|\le s\sqrt{2\log(2D)}\) after optimization. Even deterministic multiplicativity fails for real symmetric cubics. Take \(P(x,y)=x^3-3xy^2\), the real part of \((x+iy)^3\), with norm one. The grouped tensor square evaluated at \((e_1\otimes e_1+e_2\otimes e_2)/\sqrt2\) equals \(\|T\|_F^2/2^{3/2}=\sqrt2\).

**Interpolation.** For \(P(x)=x_1^r+d^{-b}\sum_{j=2}^{d+1}x_j^r\), take \(0<b<1/2\). Its norms are one for \(2\le p\le r\) by the coordinate test, and at least \(d^{1/2-b}\) for \(p=2r\) by the flat last block. Thus the product of endpoint norms with the positive interpolation weights for any fixed \(2<p<r\) can exceed the middle norm by a power. Interpolating the output and separately multiplying the two endpoint bounds does not establish the needed input estimate.

## Source audit and remaining question

- [TR-18](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/tensor-computations/TR-18/README.md) and [Randomstrasse101, Entry 8, Conjecture 16](https://arxiv.org/pdf/2603.29571) use the symmetric diagonal norm. The original paper [Bandeira, Gopi, Jiang, Lucca and Rothvoss](https://arxiv.org/pdf/2411.10633), Theorems 1.2 and 4.19 and Corollary 3.6, gives the exponent \(1/2-1/\max(p,2r)\). The order-\(j\) residual Frobenius term can cost \(d^{(j/p-1/2)_+}\), entering with power \(1/j\). The worst term \(j=r\) explains the threshold. Remark 1.3 alone yields \(d^{1-2/p}\) for matrices. Theorem 2 above supplies a direct proof of the stronger matrix claim.
- [Aden-Ali, Theorem 1.2 and Corollary 1.3](https://arxiv.org/pdf/2503.10580) removes a logarithmic loss via Gaussian smoothing but retains the high-order Frobenius terms. [Dartois and McKenna](https://arxiv.org/pdf/2603.01342) give projection-moment estimates for specific ensembles. [Dai and Wang](https://arxiv.org/pdf/2611.02813) treat independent entries. These model assumptions do not cover the full question.
- [Pisier, final remarks](https://arxiv.org/abs/1103.2090) and [Briët, Naor and Regev](https://doi.org/10.3934/era.2012.19.120) concern projective cotype. [Fang, Xu, Liu and Li, Theorem 1](https://arxiv.org/pdf/2612.23743) give a complemented real cube of dimension \(n\) using Hilbert dimensions \(n,2^n,2^n\). Their finite scale is compatible with a polylogarithmic type bound. [Zhang et al.](https://arxiv.org/pdf/2612.25963) concern two projective factors with one exponent below two. In the coefficient pairing, forms on \(\ell_p\) have dual ball the closed convex hull of signed products of \(\ell_p\) unit vectors, by separation, or signed powers in the symmetric case. The underlying projective exponent in this convention is \(p\). Qualitative failure of finite cotype does not provide the required dimension dependence.

The missing step is a bound for unrestricted signed series at low \(p\), in particular cubics at \(p=2\), or a superpolylogarithmic violation. The finite checks do not prove the uniform estimates or settle this step. Run `python3 -B verify.py` for the finite arithmetic replay.
