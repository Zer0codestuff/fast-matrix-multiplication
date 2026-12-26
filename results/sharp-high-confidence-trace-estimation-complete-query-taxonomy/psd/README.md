# The exact high-confidence frontier of PSD trace estimation

December 26, 2026. **Complete exact-real query theorem.** Given an arbitrary unknown real symmetric PSD matrix $A$ of order $n\ge1$, access only exact matvecs $Av$ (or also $A^Tv$), and let $0<e<1/2$, $0<\eta\le1/10$, $\ell=\log(1/\eta)$. Find $\widehat T$ with $|\widehat T-\operatorname{tr}A|\le e\operatorname{tr}A$ with probability at least $1-\eta$ on every fixed input. Then the optimal worst-case CAPPED query budget is
$$
 \boxed{\Theta\!\left(\min\!\left\{n,\frac{\sqrt\ell}{e}+\frac{\ell}{\log(2+e\ell)}\right\}\right).}             \tag{T}
$$
Constants are absolute; the upper is FULLY NONADAPTIVE, a single Gaussian Nyström sketch followed by an independent Gaussian trace sketch, both precommitted. The lower covers ANY measurable adaptive randomized procedure and uncharged exact computation. The active lower inputs are SPD (padding gives PSD), and zero trace is handled exactly. Thus at fixed accuracy and extremely high confidence the optimal complexity is $\Theta(\min(n,\ell/\log(2+\ell)))$, NOT $\Theta(\ell)$; the exact transition also depends on accuracy. This settles the arbitrary-confidence logarithmic gap left by optimal sketching for trace estimation (2021), removes the extra log-confidence term in the upper, and strengthens its nonadaptive high-confidence lower to the unrestricted adaptive setting. No finite-word/high-confidence hardware or numerical conditioning claim, indefinite signed trace or Kronecker query restriction.

**Prior gate:** [Jiang–Pham–Woodruff–Zhang, Optimal Sketching for Trace Estimation, NeurIPS2021, arXiv:2111.00664](https://arxiv.org/pdf/2111.00664), Theorems4.1–4.3 and Appendix C, gives $O(\sqrt\ell/e+\ell)$ nonadaptive upper and lower $\Omega(\sqrt\ell/e+\ell/\log\ell)$ for nonadaptive algorithms, with the two regimes in Thm4.2 (small accuracy) and Thm4.3 (general confidence). They already use shifted GOE versus planted rank-one spike for the second lower. Our upper actually improves their high-confidence complexity, and our modified lower uses unconditioned actual adaptive posterior and hidden-block coupling; no claim to a new basic GOE or Nyström distribution. [Meyer–Musco–Musco–Woodruff, Hutch++, SOSA2021, arXiv:2010.09649](https://arxiv.org/abs/2010.09649) is the original variance-reduction method. [Woodruff–Zhang–Zhang, Optimal Query Complexities for Dynamic Trace Estimation, NeurIPS2022, arXiv:2209.15219](https://arxiv.org/abs/2209.15219) treats dynamic traces and static Frobenius-additive lower bounds, not this exact all-confidence relative PSD frontier. [Edelman–Rao, Random Matrix Theory, Acta Numerica 2005, §4.1 eq.(4.5)](https://math.mit.edu/~edelman/publications/random_matrix_theory.pdf) supplies the classical real Wishart unordered joint density and normalization; [Halko–Martinsson–Tropp arXiv:0909.4061](https://arxiv.org/abs/0909.4061), §§9–10 gives standard Gaussian product norm bounds. The adaptive GOE innovation mechanism is classical (e.g. [Simchowitz–El Alaoui–Recht, STOC2018, arXiv:1804.01221](https://arxiv.org/pdf/1804.01221), §§3–4). We give the needed actual hidden-block likelihood computation here. Fresh Dec26 arXiv/GitHub/2025–26 searches before and after the proof found no same-scope sharp dimension/accuracy/confidence trace law. The estimator is precisely the classical Nyström++ construction of [Persson–Cortinovis–Kressner, arXiv:2109.10659v3, Algorithm 5](https://arxiv.org/pdf/2109.10659v3); their Theorem 3.4 had the same older additive log-confidence cost. [Persson–Boullé–Kressner, arXiv:2404.00960](https://arxiv.org/pdf/2404.00960), Theorems 2.3 and 2.6, give related spectral/nuclear and Frobenius Nyström tails based on inverse-norm bounds; they do not give the present simultaneous rare-event bound and exact trace-query law. [Epperly–Tropp–Webber, XTrace, arXiv:2301.07825v2](https://arxiv.org/html/2301.07825v2), Theorem 1 and Sections 1–2, gives exchangeable trace estimators and detailed variance bounds; [parameter-dependent trace estimation, arXiv:2502.18626](https://arxiv.org/abs/2502.18626), concerns common randomness across parameter values. We claim the new confidence analysis and matching lower bound, not a new use of Nyström++ or Gaussian trace correction. See [general additive trace](../general/README.md) and [nonadaptive forward-only lower](../forward-only/README.md) for complementary results. The key new upper is the *ordered* small singular value bound and a good/bad split of the inverse Gaussian pseudoinverse in Schatten 4, using Gaussian concentration on the other product's Schatten 4 norm. A bound on the single smallest singular value and residual spectral norm alone would lose the important accuracy in the critical transition.

## 1. Ordered small singular values of a wide real Gaussian matrix

Let $q=4r$, $r\ge1$ integer, $G$ an $r\times q$ standard real Gaussian matrix, and $0<\lambda_1\le\cdots\le\lambda_r$ the eigenvalues of $GG^T$. There are absolute constants $b,c>0$ such that for every $1\le k\le r$ and $0<a\le b$,
$$
               \Pr(\lambda_k\le a q)\le (C_0 a)^{c q k}.              \tag{1}
$$
We include the proof and normalization ledger, rather than assuming a tail for several small singular values from a one-vector tail.

The symmetric UNORDERED real Wishart eigenvalue density is proportional on $(0,\infty)^r$ to
$$
 e^{-\sum x_i/2}\prod_i x_i^{(q-r-1)/2}\prod_{i<j}|x_i-x_j|,
$$
with full integral (Edelman–Rao eq.(4.5), $\beta=1$)
$$
 Z_{q,r}=2^{qr/2}\prod_{j=1}^r
 \frac{\Gamma(1+j/2)\Gamma((q-r+j)/2)}{\Gamma(3/2)} .
$$
Use $Z_{s,0}=1$. On the event the $k$ smallest variables are at most $a q$, select their indices (at most $\binom r k$), then separate $x$ small and $y$ large. Each cross difference $|y-x|$ is at most $y$ because these are the $k$ smallest; the small Vandermonde at most $(a q)^{k(k-1)/2}$. Dropping the small exponential and integrating its powers over $[0,a q]$ costs at most $(a q)^{k(q-r+k)/2}$ since each exponent plus one is at least one. After the cross bound the large exponent is $(q-r-1)/2+k$, precisely the joint density exponent at dimensions $(q+k,r-k)$. Extend its domain unrestricted, obtaining
$$
 \Pr(\lambda_k\le aq)\le \binom r k (a q)^{E_k} Z_{q+k,r-k}/Z_{q,r},
 \qquad E_k=k(q-r+k)/2 .                                               \tag{2}
$$
The normalization powers of two divide to $2^{-E_k}$. After cancellation of equal gamma factors in the ratio there are at most $4k$ terms: $k$ factors from $\Gamma(1+j/2)$ and at most $3k$ from the shifted range of indices of the second gamma product (original indices $1,\ldots,r$, new indices $2k+1,\ldots,r+k$). Uniformly for $1/2\le x\le2q+2$, Stirling gives $\log\Gamma(x)=(x-1/2)\log q+O(q)$, since $x\log(x/q)=O(q)$ there. The exact coefficient of $\log q$ in the two gamma-product ratios (before the constant $\Gamma(3/2)^k$) is $-E_k-k/2$: for the first product it is $-k(2r-k+3)/4$, for the second $-kq/2+kr-3k^2/4+k/4$. Thus
$$
 Z_{q+k,r-k}/Z_{q,r}\le 2^{-E_k} q^{-E_k-k/2}\exp(C q k).
$$
This also covers $k=r$ with empty large bank. As $E_k\ge3qk/8$, and $\binom r k\le2^r$, (2) implies (1) with absolute constants for $a\le b\le1$. All cancellations are explicit, not $O(qr)$ error bounds when $k$ is small.

Fix absolute $a_0\le b$ small enough that $C_0 a_0\le1/2$. Let $G^\dagger=J_g+J_b$ split its singular-value expansion according as the corresponding $\lambda_i$ is at least $a_0q$ (good) or smaller (bad). It follows immediately that $\Vert J_g\Vert\le1/\sqrt{a_0q}$. For every $u\ge1$, the ordered tail implies
$$
 \Pr\left(\|J_b\|_{S_4}^2>C_1\frac{\sqrt u}{q}\right)
                  \le C_2 e^{-c_2 q\log(2+u)}.                        \tag{3}
$$
Indeed use thresholds $a_k=\min(a_0,k/\sqrt u)$ in (1). When no threshold is violated, for every bad eigenvalue $\lambda_k<a_0q$ we necessarily have $\lambda_k\ge qk/\sqrt u$, so $\sum_{\rm bad}\lambda_i^{-2}\le (u/q^2)\sum_{k\ge1} k^{-2}$. Its square root is exactly $\Vert J_b\Vert_{S_4}^2$. The union bound has terms $(C_0 a_k)^{c q k}$. For all $k$, $k\log(1/(C_0 a_k))\ge c'\log(2+u)$: for $u$ large split at $k=u^{1/4}$, below which $a_k\le u^{-1/4}$ and above which the logarithm is at least $\log2$; bounded $u$ is immediate. The factor $r$ in the union is absorbed in the exponential by choosing a sufficiently large absolute minimum width $q$ (or by enlarging prefactor). This is a tail on just the genuinely bad inverse singular directions, not on all $r$ directions.

## 2. A sharp two-norm Nyström residual tail

Let $T=\operatorname{tr} A>0$, $A\succeq0$. Fix Gaussian width $q=4r$ as above. If $\operatorname{rank} A\le r$, a Gaussian sketch of width $q$ spans the active range almost surely and its Nyström reconstruction is exact. Otherwise in a fixed eigenbasis write $A=\operatorname{diag}(\Lambda_1,\Lambda_2)$ with leading $r$ positive eigenvalues, and split a standard Gaussian $n\times q$ probe $\Omega$ into top $G=\Omega_1$ and independent remainder $\Omega_2$. Put
$$
 \widetilde A=A\Omega(\Omega^TA\Omega)^\dagger\Omega^T A,
 \quad B=A-\widetilde A=A^{1/2}(I-P)A^{1/2}\succeq0,
$$
where $P$ projects onto $\operatorname{range}(A^{1/2}\Omega)$. This is an actual one-pass Nyström map, no $A^{1/2}$ is needed to compute it. The square root is analytical only. Set $\Gamma=\Lambda_2^{1/2}\Omega_2$, $M=\Gamma^T\Gamma$ and $J=G^\dagger$. The range of $A^{1/2}\Omega$ contains columns $[\Lambda_1^{1/2};\Lambda_2^{1/2}\Omega_2J]$. Applying to a vector $x=(x_1,x_2)$ and comparing its projection residual with subtracting that explicit range vector at coefficients $x_1$ gives
$$
 x^TBx\le\|\Lambda_2^{1/2}(x_2-\Omega_2Jx_1)\|^2,
 \qquad B\preceq2\operatorname{diag}(J^TMJ,\Lambda_2).                 \tag{4}
$$
All orders are ordinary PSD Loewner. Also $(J_g+J_b)^TM(J_g+J_b)\preceq2 J_g^TMJ_g+2 J_b^TMJ_b$. The good/bad decomposition from §1 is essential: using only the worst inverse singular value on *all* directions would give the weaker Frobenius tail based on spectral-norm times trace.

The tail spectrum has trace at most $T$, $\Vert\Lambda_2\Vert\le T/r$, $\Vert\Lambda_2\Vert_F\le T/\sqrt r$. We use two Gaussian inequalities for the independent product $\Gamma$:
$$
 \|M\|\le C T\sqrt u,\qquad
 \|M\|_F\le C T(\sqrt q+u)                                            \tag{5}
$$
with failure at most $C\exp(-c q\log(2+u))$ for every $u\ge1$. For the first, the Gaussian operator comparison $\mathbb E\Vert\Gamma\Vert\le\sqrt T+\sqrt q\sqrt{T/r}$ and Lipschitz concentration with Lipschitz constant $\sqrt{T/r}$ bound $\Vert\Gamma\Vert$ by $C\sqrt T u^{1/4}$ except $C\exp(-c q\sqrt u)$ (enlarge the constant, including bounded $u$). For the second, apply the SAME Gaussian Lipschitz concentration to the Schatten-four norm $\Vert\Gamma\Vert_{S_4}$, whose Lipschitz constant is at most $\sqrt{T/r}$ by $\Vert X\Vert_{S_4}\le\Vert X\Vert_F$. Its mean is at most $(\mathbb E\operatorname{tr}(M^2))^{1/4}\le C\sqrt T q^{1/4}$: the exact Gaussian fourth moment is
$$
 \mathbb E\operatorname{tr}(M^2)=q(\operatorname{tr}\Lambda_2)^2
                          +q(q+1)\operatorname{tr}(\Lambda_2^2)\le C q T^2.
$$
The offdiagonal column pairs contribute $\operatorname{tr}(\Lambda_2^2)$ and each diagonal pair contributes $(\operatorname{tr}\Lambda_2)^2+2\operatorname{tr}(\Lambda_2^2)$. Deviation $C\sqrt{uT}$ has failure $\exp(-c q u)$; squaring the resulting bound gives the second part of (5), using $(a+b)^2\le2(a^2+b^2)$. Both exponential rates dominate the announced logarithmic rate for $u\ge1$. This Schatten-4 concentration of the PRODUCT is needed to avoid multiplying the baseline Frobenius bound by a large operator-norm fluctuation.

On the joint events (3),(5), the good piece has spectral norm $\le C T\sqrt u/q\le C T u/q$ and Frobenius norm $\le C T(1/\sqrt q+u/q)$, because $\Vert J_g\Vert^2\le C/q$. The bad piece has Frobenius (and also operator) norm at most
$$
 \|J_b^T M J_b\|_F\le\|M\|\|J_b\|_{S_4}^2
                   \le C T\sqrt u\,\frac{\sqrt u}{q}=C T u/q.
$$
The first inequality is Schatten Hölder, with exponents $4,\infty,4$. Combine PSD monotonicity of both norms in (4), the good/bad PSD inequality, and the tail spectrum estimates. We have proved for EVERY $t\ge1/q$ (take $u=tq$),
$$
 \boxed{\Pr\left\{\|B\|>C T t\ \text{OR}\ \|B\|_F>C T(q^{-1/2}+t)\right\}
             \le C'\exp[-c q\log(2+qt)].}                             \tag{6}
$$
Only an absolute-constant-width minimum $q$ is assumed; the bound includes arbitrary rank-deficient A. This is a genuinely stronger rare-event joint bound than constant-factor Frobenius Nyström error with exponentially small width failure. The $t$ in the error analysis is a free analytical test parameter, not a threshold the algorithm must know.

## 3. Fully nonadaptive optimal high-confidence trace estimator

Draw independent standard Gaussian matrices $\Omega$ (width $q=4r$) and $g_1,\ldots,g_q$ up front. Issue all $2q$ matvecs before processing any. Form $Y=A\Omega$ and $K=\Omega^TY$ and use the exact finite map $\widetilde A=YK^\dagger Y^T$ above. The returned estimate is
$$
 \widehat T=\operatorname{tr}(K^\dagger Y^T Y)+
            \frac1q\sum_{j=1}^q [g_j^T A g_j-(Y^Tg_j)^T K^\dagger (Y^Tg_j)].
$$
Both trace and sample corrections use only known data of size $n\times q$ or $q\times q$. The A=0 case gives zero identically. Conditional on $\Omega$, these are fresh Gaussian quadratic-form samples of $B$. The standard Gaussian quadratic Bernstein bound by the exact diagonal chi-square mgf gives
$$
 \Pr(|\widehat T-T|>eT\mid\Omega)
 \le2\exp[-c\min(e^2 T^2 q/\|B\|_F^2, eT q/\|B\|)],                 \tag{7}
$$
where zero norm is exact rather than division by zero. No additional matvec when applying $B$ or a range basis.

Set $D=\min(e^2 q,\log(2+eq))$. We show unconditional failure at most $C\exp(-c q D)$. If $D\le1$, we necessarily have $D=e^2 q$ (if $\log(2+eq)<1$ then $eq<.7183$, hence $e^2q<.36$). Use (6) at $t=1/q$, giving typical bounds with failure $e^{-c q}$; (7) then exponent $c e^2 q^2$. Both dominate $c qD$. If $D\ge1$, use (6) at $t=e/D$, which obeys $qt\ge1/e>2$ because $D\le e^2q$. The conditional exponent in (7) is at least a constant times
$$
 q\min\{(1/(e^2 q)+1/D^2)^{-1},D\}\ge c qD.
$$
The exceptional Nyström event has exponent $c q\log(2+eq/D)\ge c' qD$, since $D\le\log(2+eq)$ and $\log(2+x/\log(2+x))\ge c_0\log(2+x)$ for $x\ge0$ (use $\log(2+x)\le C\sqrt{2+x}$ and bounded-x constants). Thus
$$
                \Pr(|\widehat T-T|>eT)
        \le C\exp[-c\min(e^2 q^2,\ q\log(2+eq))].                   \tag{8}
$$
Choose the smallest multiple of four at least $C_0(\sqrt\ell/e+\ell/\log(2+e\ell))$ with $C_0$ sufficiently large. It satisfies both exponent constraints in (8) by the same elementary logarithm comparison; if $2q\ge n$, read all $n$ coordinate responses and evaluate trace exactly instead. This proves the claimed upper for every dimension, accuracy and confidence without an additive $\ell$ term. In particular simple Nyström trace correction, not a different multi-round adaptive estimator, reaches the improved supercritical confidence exponent.

## 4. Adaptive lower, Gaussian conditional trace uncertainty

We give the two lower mechanisms in detail. A standard real normalized GOE of order $d$ has independent upper offdiagonal $N(0,1/d)$, diagonal $N(0,2/d)$, symmetric completion. Its unnormalized density is $\exp(-d\Vert W\Vert_F^2/4)$. A $1/4$-net of size $9^d$ and the scalar quadratic form variance $2/d$ give $\Pr(\Vert W\Vert>16)\le2\cdot9^d e^{-16d}<.01$ for $d\ge1$.

On symmetric inputs transpose is identical. Fix the seed, orthogonalize every adaptive query innovation against previous axes and normalize, recover other response parts by linearity, omit dependent steps and pad after the algorithm stops to the prescribed cap, without changing output. Thus suppose exactly $p\le d/8$ orthonormal calls in active dimension $d$. At each fixed previous transcript the fresh complement noise block of W is independently normalized GOE there, by induction using rotational invariance and independent coordinates. The chosen query axis/completion depend only on previous replies and the seed. A public scalar shift or analytically fixed planted matrix is subtracted before this induction. This is conditional coordinate rotation, not a global differentiable change of an arbitrary adaptive policy. Let P project onto the final query span, $R=I-P$, and write $\mathcal E_P(W)=W-RWR$, the exposed block completely determined by the responses. Under the public-shift experiment $A=100I+W$ the remaining block is independent GOE in a measurable orthonormal complement, of order $m=d-p\ge7d/8$ with original variance scaling $d$. The event $\Vert\mathcal E_P(W)\Vert\le32$ is measurable in the transcript, and probability $>.99$ because $\Vert\mathcal E_P(W)\Vert\le2\Vert W\Vert$ for every P including adaptive. On that event the known trace portion is $T_0=100d+\operatorname{tr}\mathcal E_P(W)\in[68d,132d]$.

Write the residual GOE block as traceless component plus $(Z/m)I_m$, where $Z$ is its trace, independent of the traceless component by orthogonal Gaussian decomposition. Conditional on the transcript, $Z\sim N(0,2m/d)$, variance in $[7/4,2]$, and the traceless component has norm at most 32 with probability $>.99$ (derive from the same GOE norm net bound with dimension $m\le d$ and subtract the trace mean). These events are not assumed independent of the original full W norm; the probability of the observable event above is taken first and the residual laws are then truly conditional.

Take $e\le.01$, $d\ge8$. Put $h=200ed+1/4$. On either interval $Z\in[h,h+1]$ or $Z\in[-h-1,-h]$ the scalar shift magnitude $|Z|/m\le(200ed+1.25)/(7d/8)<4$. With the observable and traceless norm guards, the WHOLE actual A is SPD, since $100>32+32+4$. The traces on the two intervals are respectively at least $T_0+h$ and at most $T_0-h$. Their relative acceptance sets are disjoint because $h>e T_0$, i.e. $(1-e)(T_0+h)>(1+e)(T_0-h)$. Whatever output is fixed by the transcript, one entire interval is failure. Each interval has probability at least $c\exp(-C(1+e^2 d^2))$ under the actual conditional independent Gaussian trace, by direct lower bounding the density, uniformly in its stated variance range. Thus unconditionally the probability of failure AND SPD is at least $c'\exp(-C'(1+e^2d^2))$. For bounded confidence logarithm, when $ed\le.001$ the interval probability is at least $(4\pi)^{-1/2}\exp(-1.45^2/(7/2))>.15$, so including the two $.99$ guards still gives failure AND SPD greater than .1. No estimate is made on the complement of the bounded events.

For $\ell$ above a sufficiently large absolute constant choose active $d=\lfloor c_3\min(n,\sqrt\ell/e)\rfloor$ with small enough universal $c_3$. The displayed lower on failure is strictly greater than $e^{-\ell}$ whenever $p\le d/8$. For smaller $\ell$ decrease the SAME $c_3$ to satisfy $ed\le.001$, giving the constant-confidence estimate just proved. If $d$ is bounded or the floor is zero, the no-query lower of one suffices: for two positive scalar multiples of I whose relative acceptance intervals are disjoint, a seed independent of the input cannot succeed on both with probability $.9$. Zero-padding the active block into an arbitrary known location of the requested dimension preserves trace exactly; any query of the padded matrix can be simulated by restricting its vector and padding the response. A success guarantee on EVERY PSD input would bound failure AND SPD under the unconditioned Gaussian experiment by $\eta$, contradicting the lower. This proves $\Omega(\min(n,\sqrt\ell/e))$ for $e\le.01$, including the saturation regime; for larger e the next bound will subsume this one up to an absolute constant.

## 5. Adaptive lower, hidden-block spike for the entire confidence range

Use the same normalized W and an independent uniform unit sphere vector $u\in\mathbb R^d$, with $d\ge8$ and padded cap $p\le d/8$. Define two unconditioned experiments
$$
 A_0=\sigma(17I+W),\qquad A_1=\sigma(17I+W')+uu^T,
 \qquad \sigma=\min(1,1/(8\cdot33 e d)),                             \tag{9}
$$
with $W'$ an independent normalized GOE in the planted experiment. Use the exact adaptive likelihood computation from the Gaussian innovations on the actual transcript. Fixing u in the analysis, subtract the public shift and the analytically known fixed spike from earlier responses under each law. The fresh Gaussian complement has identical covariance in both laws; its new diagonal and new unused offdiagonal coordinates have variance $2\sigma^2/d$ and $\sigma^2/d$ respectively. Their additive shifts under the planted law are the corresponding entries of $uu^T$. Multiply conditional densities at the same transcript (each innovation and its completion are deterministic there). The sum of the fresh diagonal squares plus twice the offdiagonal squares is precisely the final exposed Frobenius square, since later complement rotations preserve those squared row norms. At the end enlarge each transcript by the untouched **noise** block on R in its final measured completion. It is conditionally independent and identically distributed under the two laws, including conditional on u, so its likelihood is one. On the enriched reference coordinates, with $\Delta=uu^T-Ruu^TR$, the exact likelihood ratio becomes
$$
 \log\mathcal L=\frac{d}{2\sigma}\langle W,\Delta\rangle_F-
                    \frac{d}{4\sigma^2}\|\Delta\|_F^2.              \tag{10}
$$
In those SAME evaluation coordinates the actual planted input is exactly
$$
     W'=W-\Delta/\sigma,\qquad A_1=A_0+(Ru)(Ru)^T.                   \tag{11}
$$
It preserves every original response and hence its adaptive transcript and output. Equation (11) is a density-coordinate coupling, NOT an assertion that the transformed W' is independent of u under the reference law. All finite-dimensional coordinates whose densities are divided are ordinary nonsingular Gaussian innovations; no ratio of singular response laws or assumption of adaptive orthogonal-frame independence is used.

Under the reference experiment and seed, the full null matrix and its query span are independent of u. On the event
$$
 \mathcal H=\{\|W\|\le16,\ \|Pu\|\le a\sigma\},\qquad a=1/16,
$$
we have $\Pr_0(\mathcal H)\ge c(c_4\sigma)^p$ for absolute constants. Indeed condition on the entire null matrix and seed; write $u=g/\Vert g\Vert$ in a basis adapted to the actual query span, with standard Gaussian independent components. If all $p$ span components have modulus $\le a\sigma/2$ and the remaining squared norm is $\ge d/4$, the required overlap holds. These independent events have probabilities $\ge(c_4\sigma)^p$ by the scalar Gaussian density and an absolute positive constant by a chi-square second-moment bound. This holds uniformly on the full null norm event. Moreover $\Vert\Delta\Vert_*\le3a\sigma$ and $\Vert\Delta\Vert_F\le3a\sigma$ by the two cross rank-one terms and within-P term. Thus on $\mathcal H$, (10) gives $\mathcal L\ge e^{-C d}$ by nuclear/operator duality.

Both actual matrices (11) are SPD on this event, because the null base spectrum lies in $[\sigma,33\sigma]$ and the addition is PSD. The trace increase is $\Vert Ru\Vert^2\ge1-a^2\sigma^2$. Also $e\operatorname{tr} A_0\le e\,33\sigma d\le1/8$ by (9). Hence $(1-e)\Vert Ru\Vert^2>2e\operatorname{tr} A_0$ even for $e=1/2$, so their relative acceptance intervals are disjoint. At each enriched null point, the common output necessarily fails on at least ONE of the two actual matrices. If the required guarantee held on all PSD inputs, the reference mass of null failures on $\mathcal H$ would be at most $\eta$, while the true planted failure mass on actual SPD would be at least
$$
 e^{-Cd}\big[\Pr_0(\mathcal H)-\eta\big].                             \tag{12}
$$
This lower integrates the actual planted likelihood over the appropriate portion of the null event, does not condition either distribution on a spectral or trace event, and does not assume the planted *failure* event independent of the adaptive query span. Since $\log(C_4/\sigma)=O(\log(2+ed))$, choosing
$$
 d=\left\lfloor c_5\min\{n,\ell/\log(2+e\ell)\}\right\rfloor,
 \quad p\le d/8
$$
for a sufficiently small absolute $c_5$ and large $\ell$ makes $\Pr_0(\mathcal H)\ge e^{-\ell/4}$ and $e^{-Cd}\ge e^{-\ell/4}$. Formula (12) exceeds $\eta=e^{-\ell}$, contradiction. Bounded $d$ or bounded $\ell$ cases use the one-query floor as in §4. Padding again preserves trace and permits arbitrary queries. This proves $\Omega(\min(n,\ell/\log(2+e\ell)))$ for every e in range under arbitrary adaptivity, including all dependence on the accuracy in the high-confidence logarithm.

For $e>.01$, $\sqrt\ell/e\le100\sqrt\ell\le C\ell/\log(2+e\ell)$, since $\ell\ge\log10$ and $e<1/2$. Thus the two lower bounds together yield (T) with absolute constants, by $\max(\min(n,a),\min(n,b))\ge\min(n,a+b)/2$. The floor choices and padding ensure valid finite-dimensional lower bounds, not just unbounded ambient dimension. The upper and lower are independent; using both proves unrestricted minimax nonadaptive optimality.

## 6. Reproduction and scope

The exact standard-library checker verifies the gamma-ratio exponent and ordered small-eigenvalue integration degree ledger (half-integer factorial cancellation, not estimating Wishart probabilities numerically), literal PSD Nyström and residual domination in rational low-rank and full-rank examples, the good/bad PSD cross-term bound and Frobenius product moment identity via Wick contractions, actual precommitted trace correction, adaptive exposed GOE trace/noise coupling exponents and literal transcript invariance, both trace-gap constructions, and the confidence/accuracy integer scale ledger. Distributional and concentration statements are the written analytic arguments or credited standard facts, not statistical simulation. No finite-word/hardware or indefinite trace claim. All originals intact.
