# Exact singular-spectrum characterization of optimal all-order noisy matrix chains

## Scope and main theorem

For an arbitrary finite real matrix chain
$$ A_i:V_i\to V_{i-1},\quad \dim V_i=n_i>0,\quad P=A_1\cdots A_L,\quad L\ge1,$$
allow every invertible internal gauge $S_i$ with $S_0=S_L=I$. After the exact gauge change $B_i=S_{i-1}^{-1}A_i S_i$, independently perturb the entries of each factor with zero mean and variance
$$\tau_i=a_i\|B_i\|_F^2,\qquad a_i>0.$$
The objective is exact $\mathbb E\Vert\widehat B_1\cdots\widehat B_L-P\Vert_F^2$, not its leading-order approximation. This is the relative-isotropic numerical model analyzed in
[COVARIANCE.md](COVARIANCE.md), §2 (the leaf-only, Frobenius-weight case). It permits rectangular and singular factors and exact cancellation. It is not a deterministic floating-point or worst-case hardware roundoff model.

**Theorem.** Let $r=\operatorname{rank}P$, and let $\sigma_1,\ldots,\sigma_r>0$ denote the nonzero singular values of $P$. The unrestricted full-gauge infimum depends **only on these singular values, all ambient dimensions $n_i$, and all noise coefficients $a_i$**, not on the original chain's remaining subproduct ranks, singular values, or noncommuting factors. It equals the infimum of a scalar convex log-domain optimization on $r$ full-length diagonal positive wires, with every other factor entry zero and all ambient dimensions retained. The limiting construction is realized to arbitrary prescribed tolerance by genuine invertible gauges. If $r>0$, the reduced optimization has a finite minimum and the original full-gauge infimum is attained **if and only if** every factor itself has rank $r$. If $r=0$, the infimum is zero and is attained if and only if some factor is zero. Once $\sigma_j$ and dimensions are supplied, the reduced all-order objective and its gradient cost $O(Lr+L)$ scalar arithmetic. The theorem does not obtain the singular spectrum or the implementing gauge for free; the numerical change of basis may be ill-conditioned in a degenerate case.

The proof below introduces an endpoint-constrained interval-wire normal form, then uses the full geodesic convexity in COVARIANCE.md, not a simultaneous SVD assertion for arbitrary matrices.

## 1. Orthogonal endpoint interval-wire normal form

View this equioriented finite chain as a one-parameter persistence module with reversed indexing. By the classical interval decomposition theorem (Crawley-Boevey, [arXiv:1210.0819](https://arxiv.org/abs/1210.0819), also finite type A), arbitrary invertible bases at all vertices put it in a direct sum of interval wires $[a,b]$ for $0\le a\le b\le L$. One such wire has one coordinate at each vertex $a,\ldots,b$, with arrow weights one between successive live coordinates and zero outside that interval. Multiplicities are independent labelled wire copies. Exactly $r$ wires span $[0,L]$.

We need the stronger normalization that *the endpoint coordinate changes are orthogonal*, while keeping every matrix partial monomial and allowing a positive weight $\sigma_j$ on one edge of each full-length wire. Here is why the endpoint constraint does not obstruct the normal form.

In a wire decomposition, a morphism from interval $[a,b]$ to $[c,d]$ can be nonzero exactly when
$$a\le c\le b\le d.$$
In that case it is one freely chosen scalar on the overlap $[c,b]$, zero elsewhere. Indeed commuting adjacent nonzero arrows equates all overlapping scalars. At the left boundary if $a>c$ the source's missing arrow forces this scalar zero; at the right boundary if $b>d$ the target's missing arrow forces zero. Disjoint intervals have no coefficient at all. The indicated inequalities are precisely the two surviving boundary tests, so the scalar-on-overlap assignment is a morphism.

At the left endpoint the flag is the nested prefix image spaces
$$I_j=\operatorname{im}(A_1\cdots A_j)\subset V_0,\quad 0\le j\le L;$$
it is the span of left-anchored wires with right endpoint at least $j$. At the right endpoint the descending flag is
$$K_j=\ker(A_{j+1}\cdots A_L)\subset V_L,\quad 0\le j\le L;$$
it is the span of right-anchored wires with left endpoint strictly greater than $j$. Thus any left flag-preserving basis transformation has precisely the allowed left-left interval morphism entries (target right endpoint at least source right endpoint), and any right flag-preserving transformation precisely the allowed right-right entries (target left endpoint at least source left endpoint). An allowed arbitrary pair of such endpoint basis transformations extends to a chain automorphism whenever it is compatible with $P$. Compatibility means the two full-wire blocks agree: in interval coordinates $P$ identifies the full wires, kills the other right wires, and maps onto their left span, so $F_0 P=P F_L$ is exactly that common-block condition besides the two flag conditions.

To extend, use the scalar-on-overlap morphism for each prescribed left-left or right-right entry and the common block for pairs sharing both endpoints. Set every unspecified entry to zero except the identity on the multiplicity blocks of internal-only intervals. These assignments agree where both endpoint lists apply. This is an automorphism: order interval *types* by $a+b$; a nonzero morphism between different types strictly increases this order (both endpoints weakly increase and at least one strictly), so the map is block triangular at every vertex. Its diagonal multiplicity blocks at the endpoints are invertible by the flag-preserving assumption; for internal-only blocks they are the identity. Hence every vertex map is invertible. This proves the claimed extension, including repeated interval types.

Now in $V_0$ choose orthonormal bases in all differences of the $I_j$ flag, using left singular vectors of $P$ on $I_L$; in $V_L$ choose orthonormal bases of the differences of $K_j$, with right singular vectors on $K_0^\perp$. Temporarily scale each left singular vector by its positive singular value. The resulting two endpoint bases are compatible, because $P$ maps each right singular vector to the scaled left one and kills $K_0$. Apply the automorphism construction just proved to the original interval decomposition. The internal bases are unrestricted. Finally undo only the temporary scales at the left endpoint: this makes both endpoint changes orthogonal and replaces the first-arrow entry of each full wire by its $\sigma_j$. Every other interval arrow weight remains one. For $r=0$, no full wire or temporary scaling is needed.

This proves the asserted normal form. Orthogonal endpoint changes preserve factor Frobenius norms, isotropic covariances and the output Frobenius error. Internal basis changes merely reparameterize exactly the original full gauge orbit. Hence the infimum is unchanged by replacing the given chain by this partial-monomial representative $M_i$.

## 2. Full noncommuting gauges reduce to diagonal gauges by exact wire symmetries

Set $H_i=S_iS_i^T$ for $0<i<L$, $H_0=H_L=I$. For any deterministic chain segment with ungauged product $M_{s:t}=M_{s+1}\cdots M_t$ we have
$$h(s,t)=\operatorname{tr}(H_s^{-1}M_{s:t}H_t M_{s:t}^T),\qquad h(s,s)=n_s.$$
This is its squared Frobenius norm after gauge. In the exact loss expansion of the base proof, for a nonempty noise set $J=\{i_1<\cdots<i_k\}$ the term is
$$
\left[\prod_{j\in J} a_j h(j-1,j)\right]
 h(0,i_1-1) \prod_{\ell<k} h(i_\ell,i_{\ell+1}-1)\,h(i_k,L).       \tag{1}
$$
This holds for all shapes, including consecutive noisy factors (the empty segment contributes its dimension), and for singular factors. It can also be proved directly by independent second moment propagation. Every coefficient is nonnegative.

The total $F$ is jointly log-geodesically convex in all SPD metrics by the base proof: positive trace forms are quadratic forms of tensor-product inverse-and-forward SPD metrics, and products and nonnegative sums preserve log-convexity. If the entire loss is zero, the following inequality remains true without logarithms.

For each labelled interval wire independently, let $D_i$ flip that wire's sign when it is alive at vertex $i$ (identity otherwise). These diagonal orthogonal transformations preserve every monomial arrow, $D_{i-1}M_iD_i=M_i$. They consequently preserve every segment norm formula and $F$ under simultaneous reflection $H_i\mapsto D_i H_i D_i$ (the endpoint identities are unchanged). The componentwise SPD geodesic midpoint of any metric family and its reflected family has objective no larger by log-convexity and is invariant under that reflection by midpoint symmetry and congruence equivariance. Previously enforced wire reflections commute with the new one and remain enforced. After processing all labelled wires every interior metric commutes with every coordinate sign, hence is diagonal in the wire basis. The objective has never increased. This proves that the global infimum is precisely the diagonal-gauge infimum, even though arbitrary full noncommuting gauges are permitted.

## 3. Dead wires disappear from the infimum, with effective finite approximation

In diagonal gauges each live arrow weight on its wire can be modified by an arbitrary positive factor from its two endpoint scalings. For a full wire the product of its $L$ weights is fixed at $\sigma_j$; for any nonspanning interval with at least one arrow **each of its positive arrow weights is freely independently assignable**. Indeed choose logarithmic gauge coordinates successively along that interval to realize the prescribed log-ratio of successive scalings. There is at most one fixed endpoint coordinate, so this recurrence has no cycle or inconsistent two-end constraint; read backwards if the fixed endpoint is the right one. If it is internal-only choose one free coordinate as the initial anchor. Singleton intervals have no arrow weight.

Every deterministic segment norm in the diagonal wire basis is the sum, over wires spanning that segment, of the products of its squared edge weights on that segment. Empty segment norms are precisely $n_s$, even on dead coordinates. Thus (1) is a polynomial with nonnegative coefficients in all squared arrow weights, fixed ambient dimensions and noise coefficients. With the full weights fixed it is nondecreasing in every non-full weight. Shrink every non-full arrow weight to a common $\varepsilon>0$ using the allowed gauge ratios just described. In the limit $\varepsilon\downarrow0$, discarding non-full arrows gives the lowest value with the given full weights. Conversely, every positive $\varepsilon$ is an admissible invertible gauge. Therefore the exact full-gauge infimum is the reduced full-wire optimum. It depends only on the $\sigma_j,n_i,a_i$; actual intermediate noise variables still range over the *entire* $n_i$-dimensional spaces, not a cropped model.

This limit is effective. Hold full weights fixed and let $F(\varepsilon)$ denote the full chain loss with each originally nonspanning nonzero arrow assigned weight $\varepsilon$. Then for $0<\varepsilon\le1$,
$$
0\le F(\varepsilon)-F(0)\le \varepsilon^2(F(1)-F(0)).             \tag{2}
$$
All the changed terms have at least one squared dead-arrow factor, by positivity. Compute the two finite objective values by the covariance recurrence (below). For positive $F(0)$ one may e.g. choose $\varepsilon^2\le\eta F(0)/F(1)$ to attain relative excess at most $\eta$; if $F(0)=0$ use an absolute target instead. If $F(1)=0$ there is nothing to shrink. The diagonal scalings on these dead intervals, relative to their original unit arrow weights, are bounded between $\varepsilon^L$ and $\varepsilon^{-L}$ by the explicit forward/backward recurrence on each wire, after anchoring one free coordinate as one. Existing basis-change condition costs are separate. No claim is made that ill-conditioned original chains can be optimally gauged in ordinary hardware precision.

**Attainment:** if $r=0$, the reduced loss is identically zero. If any $A_i=0$, its noise variance is zero and the whole noisy contraction is zero at every gauge. If no factor is zero, every $\tau_i>0$ at every finite invertible gauge; the all-noise term
$(\prod_{i=0}^L n_i)\prod_{i=1}^L \tau_i$
is strictly positive. Thus the zero infimum is not attained. For $r>0$ all factors have nonzero full wires. If any non-full arrow exists, then reducing its positive finite weight strictly reduces the all-noise term, while no other term increases. No diagonal gauge can minimize the unrestricted objective. Nor can a full gauge do so: its reflection-midpoint diagonalization would also minimize. The absence of non-full arrows is equivalent to every factor rank being $r$, because any extra interval arrow contributes an additional independent monomial row/column pair to precisely those factors it traverses. In that case the reduction is already an honest diagonal family and its finite minimum is attained as proved next. This gives the sharp claimed criterion.

## 4. Reduced convex optimizer, linear rank-width recurrence, finite radius

Assume $r>0$. Let $g_{ij}>0$ be the accumulated squared weight up to layer $i$ along full wire $j$, with $g_{0j}=1$, $g_{Lj}=\sigma_j^2$. The diagonal squared arrow weight is $d_{ij}=g_{ij}/g_{i-1,j}$. Thus $\tau_i=a_i\sum_{j=1}^r d_{ij}$. The noise law explicitly still includes the whole $n_{i-1}n_i$-entry factor.

Use nonnegative error moments $u_{ij}$ on the full wire coordinates and a common error moment $v_i$ on each of the $n_i-r$ dead coordinates. Initialize $u_{0j}=v_0=0$. Define
$$
s_{i-1}=\begin{cases}
n_0,&i=1,\\
\sum_{j=1}^r g_{i-1,j},&i>1,
\end{cases}
\qquad
t_i=\tau_i\left(s_{i-1}+\sum_j u_{i-1,j}+(n_{i-1}-r)v_{i-1}\right).
$$
Then update
$$
u_{ij}=d_{ij}u_{i-1,j}+t_i,\quad v_i=t_i,\qquad
F_{\rm reduced}=\sum_j u_{Lj}+(n_L-r)v_L.                        \tag{3}
$$
Indeed expected prefix Gram moments obey
$M_i=B_i^T M_{i-1} B_i+\tau_i\operatorname{tr}(M_{i-1})I_{n_i}$ from isotropic independent noise and its zero mean. Their noiseless part is indexed by the cumulative full wire weights after layer 1 (and the identity before layer 1). Subtracting the *known* deterministic recurrence algebraically gives (3) with positive quantities only; dead coordinates have the same noise contribution and no deterministic propagation. This proves exact evaluation and reverse differentiation in $O(Lr+L)$ operations, with no need to evaluate the exponentially many sets in (1). For $F(1)$ in (2), carry one moment per live canonical coordinate instead of collapsing dead coordinates; the corresponding partial-monomial update costs $O(\sum n_i)$.

Writing $x_{ij}=\log g_{ij}$, (1) is a positive sum of exponential affine forms in $x$, so its log is convex. Common per-layer scalar changes telescope: multiplying all $g_{i,j}$ by the same scalar leaves the full loss unchanged, preserving endpoints. Normalize $x_{i,1}=0$ at all intermediate vertices. For the proof of finite radius first harmlessly rescale the entire end product by $\sigma_1^{-1}$ at one factor, which multiplies all MSE values by $\sigma_1^{-2}$; then $x_{L,1}=0$ as well. Choose any finite reference value $F_0>0$ in the reduced family. The all-noise term alone bounds
$$
F_{\rm reduced}\ge C_*\prod_{i=1}^L\sum_{j=1}^r
                 \exp(x_{ij}-x_{i-1,j}),\qquad
C_*=\left(\prod_{i=0}^L n_i\right)\left(\prod_{i=1}^L a_i\right).
$$
Every displayed sum contains the reference value one. On $F\le F_0$ every difference therefore is at most $D=\log(F_0/C_*)\ge0$. By telescoping, all free variables obey
$$x_{L,j}-(L-i)D\le x_{i,j}\le iD.$$
The sublevel is contained in a finite closed box. Continuity and compactness give an attained reduced minimum. This also covers $r=1$ (no free normalized wire ratios) and $L=1$ (no internal gauges).

For completeness the Hessian of $\log F$ is a covariance of the exponent vectors of its positive exponential terms. On a given interior vertex each term's covered path segments contribute at most one $+1$ and one $-1$ (empty-segment exponents are zero); squared exponent norm is at most $2(L-1)$. Thus the smooth log-objective has gradient Lipschitz bound $2(L-1)$, and standard compact-box convex optimization yields a relative-loss approximate minimizer with the same iteration bound as the square case but $r$ in place of square width. This is optimization of the reference gauge value, **not** a faster method for obtaining $P$, its singular spectrum or the canonical interval bases. The previous all-order stochastic-grid bit allowance and continuous precision allocation companion apply because the chain is a special case of their hypotheses, with infima interpreted as above.

## 5. Analytical significance: even balanced stationary gauges may be far from optimal

Let all dimensions be $n\ge2$, all $a_i=a>0$, $L\ge n$, and $P=\mathrm{diag}(1,\delta^L,\ldots,\delta^L)$ with $\delta=1/n$. Set $q=1+(n-1)\delta^2\le1+1/n$. The two-factor-inspired stationary prefix gauge $G_i=(PP^T)^{1/2}$ at every interior vertex has exact loss
$$F_{\rm stationary}={\|P\|_*^2\over n}\left((1+n^2a)^L-1\right).$$
The distributed diagonal factors all equal to $\mathrm{diag}(1,\delta,\ldots,\delta)$ have leading (linear in $a$) loss at most
$$a[2nq^2+(L-2)q^3],$$
because each nonempty deterministic-segment squared norm is at most $q$, and the two boundary empty segments have squared norm $n$. The stationary leading loss is $aLn\Vert P\Vert_*^2\ge aLn$. Their ratio is $\Omega(n)$ for $L\ge n$. In fact by two- and three-factor Schatten Holder, the contribution of any first/last single-noise term is at least $an\Vert P\Vert_*^2\ge an$ and every interior single-noise contribution at least $a\Vert P\Vert_{S_{2/3}}^2\ge a$; distributed factors are within $q^3$ of the optimum leading loss.

For finite $a$, the expected full prefix covariance diagonals of the distributed factors iterate $D+aq\,{\bf 1}{\bf 1}^T$ with $D=\operatorname{diag}(1,\delta^2,\ldots)$, starting from the vector of ones. Its operator norm is at most $1+aqn$, hence expected final squared Frobenius norm and a fortiori error at most $n(1+aqn)^L$. The stationary loss is at least $((1+an^2)^L-1)/n$, so their exact all-order loss ratio is at least
$$\frac{(1+an^2)^L-1}{n^2(1+aqn)^L}.$$
For fixed $n$, $a$ and $\delta<1$ this grows exponentially with depth. This is an analytic family about the specified idealized quantization-noise model (singular condition grows with depth); not a measured runtime result or a comparison against every numerical preconditioning method.

## Primary gate and prior attribution

- [Crawley-Boevey interval decomposition, 2012](https://arxiv.org/abs/1210.0819) and [parallel computation of interval bases, 2021](https://arxiv.org/abs/2106.11884) establish the classical unconstrained interval decomposition used in §1. We do not claim a new barcode theorem or algorithm. The endpoint orthogonal adaptation and its use for numerical optimization are the additional steps.
- [Contraction-Gauge Preconditioning, arXiv:2607.18745v1](https://arxiv.org/html/2607.18745v1) analyzes fixed pairs, exact covariance, restricted diagonal global optimization; [Nuclear-Norm Lower Bound, arXiv:2609.05641v1](https://arxiv.org/html/2609.05641v1) establishes two-factor leading-noise full-gauge and flattening results. We do not claim these tools.
- [Regularized Deep Matrix Factorization, arXiv:2603.27072](https://arxiv.org/abs/2603.27072) studies squared-error objectives with layerwise Frobenius regularization, not this exact all-order forward noise.
- [Minimal canonical forms of tensor networks](https://arxiv.org/abs/2209.14358), [Interior-Point Methods on Manifolds, 2026](https://link.springer.com/article/10.1007/s10208-026-09756-8) and the original all-order proof establish the distinct prior invariant/geodesic optimization tools. This work does not claim general geodesic optimization or orthogonal reflection averaging as novel in isolation.
- Dec24 fresh arXiv/GitHub/2025–26 searches found no matching all-order singular-spectrum characterization, sharp full-gauge attainment criterion, and rank-width scalar reduction for all matrix-chain shapes. This is a comparison statement; the proof and exact fixtures were independently reviewed. No hardware extrapolation.

Replay: exact rational checks cover interval Hom boundary conditions, compatible flag changes and full extension, orthogonal endpoint frame examples, noncommuting sign midpoints, dense covariance vs partial-monomial and reduced rank recurrences, finite dead-wire tolerance and sharp stationary/distributed comparisons. See chain_verified.json for counts.
