# High-accuracy arbitrary ℓ_p regression in truly matrix multiplication time

28 December 2026. **Theorem.** For every fixed finite real \(p>1\), every consistent real system \(Ax=b\) with \(m\) variables and at most \(m\) independent equations, and \(0<\epsilon<1\), there is a Las Vegas scalar-arithmetic algorithm returning a literally feasible \(x\) with
\[
 Ax=b,\qquad \|x\|_p\le(1+\epsilon)\min_{Au=b}\|u\|_p.
\]
It uses expected \(m^{\omega+o(1)}\operatorname{polylog}(m/\epsilon)\) operations, where \(\omega\) is the square matrix multiplication exponent over the reals. Its arithmetic count is independent of the conditioning and exponent spread of the entries. The scalar model explicitly includes exact fixed-exponent nonnegative real powers (as in the usual real-arithmetic analysis of fixed-p regression); all newly introduced scalar monotone inverses are implemented by bounded bisection. Exact real arithmetic, not a floating-point/bit complexity or arbitrary-p-uniform claim. An inconsistent system is detected by ordinary rank computation. The equivalent unconstrained residual problem \(\min_u\|Bu-c\|_p\) follows by computing the affine space of attainable residuals and lifting the final residual by exact linear algebra. For rectangular input, the bound is stated in the larger ambient dimension; no claim of optimal tall-skinny input-sparsity time.

**Strongest statements.** [DETERMINISTIC.md](DETERMINISTIC.md) removes randomness via a sublevel ℓ1 curvature bound and ordinary greedy coordinate descent, giving deterministic worst-case work for every fixed real p>1 in the exact fixed-power model. [ORDINARY.md](ORDINARY.md) removes noninteger-power primitives for every fixed rational p>1: deterministic ordinary field arithmetic, exact rational feasibility on rational input, and polynomial rational bit heights (not a near-MM individual-bit exponent). The quantitative comparison with the prior 2022 bound below is at the named November 2026 exponent; the arithmetic bound in terms of the true square exponent is unconditional. All three proofs were independently adversarially audited, with 30,065 exact controls; `bash replay_ordinary.sh` replays the three fixture banks.

**Primary prior gate.** [Adil–Kyng–Peng–Sachdeva, arXiv:1901.06764v1, SODA 2019, Theorem 4.1 and §§5–6](https://arxiv.org/abs/1901.06764) gives the iterative residual-refinement framework and work \(\widetilde O_p(m^{\max(\omega,7/3)})\) in the balanced dense setting. At the named [November 2026 square exponent \(9/4\)](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), this leaves a polynomial overhead. [Jambulapati–Liu–Sidford, STOC 2022, Improved iteration complexities for overconstrained p-norm regression](https://arxiv.org/abs/2111.01848) improves tall-system iteration bounds, and [Adil–Kyng–Peng–Sachdeva, Fast Algorithms for ℓ_p-Regression, arXiv:2211.03963v2](https://arxiv.org/pdf/2211.03963), Theorem 1.2, already describes matrix-multiplication-time regression under its then-current \(\omega\approx2.37\) and polynomially conditioned input. Its explicit Theorem 5.1 and §5.2 analysis give, in its notation for an \(m\)-by-\(n\) bank, total residual-solver work \(O(mn^{\omega-1}+p^{3-\omega}n^2m^{\omega-2}+p^{3-\omega}n^2m^{(p-(10-4\omega))/(3p-2)})\). For balanced dimensions, the last exponent is \(2+(p-1)/(3p-2)>9/4\) for every fixed \(p>2\) when \(\omega=9/4\). Thus its \(\widetilde O(n^\omega)\) headline at the then-current exponent does not already supply true-MM work after the 2026 exponent change. We credit its refined inverse-maintenance proof and improved p-dependence fully; we make no claim of a new asymptotic exponent at the old \(\omega\ge7/3\). We credit [Jiang–Kyng–Zöcklein, arXiv:2612.24403v1, December 15, 2026, Theorems 1.1 and 2.8 and §5](https://arxiv.org/abs/2612.24403), the very recent truly-MM-time LP algorithm, for its nonlinear reflection and coordinate-mirror ideas. Their fixed-point equation is for LP recentering; their algorithm needs \(\widetilde O(m^2)\) randomized coordinate steps and a special fast residual sampler. Our transformed residual objective is genuinely convex with a *monotonically decreasing computable potential*, has \(O(m)\) total adaptive mirror weights, and uses only \(\widetilde O_p(m)\) coordinate steps each costing \(O(m)\), with no such data structure or inverse maintenance. We credit the AKPS refinement motif fully. Direct current arXiv/GitHub/2025–26 searches found no equal-scope truly-MM-time all-fixed-p high-accuracy arbitrary dense regression algorithm. This is a bounded novelty assessment. The runtime formula is unconditional in terms of the true \(\omega\), numerical specialization \(9/4\) uses the explicitly named theorem. No new ordinary MM exponent, practical runtime benchmark, or finite-word backward-stability claim.

## 1. A convex reflection for a normalized quadratic-plus-power affine problem

Throughout §§1–3 let \(p\ge2\) be fixed, \(q=p/(p-1)\) and \(\alpha=2-q=(p-2)/(p-1)\in[0,1)\). Consider the auxiliary task
\[
 \min_{Bv=d} F(v),\qquad F(v)=\sum_{i=1}^m(r_iv_i^2+|v_i|^p),\quad r_i\ge0. \tag{1}
\]
The only promise needed of this task is \(\min F\le m\). The oracle either rejects or returns an actual affine-feasible vector with \(F\le K_pm\), for a constant \(K_p\). Under the promise it succeeds with probability at least .99 in a capped run. On nonpromised calls, it can reject or return any vector meeting its literal acceptance test, spending no more than the same budget.

Put \(s_i=\sqrt{1+r_i}>0\), \(x_i=s_iv_i\), and define
\[
 \phi_i(x_i)=2x_i^2+c_i|x_i|^p,\quad c_i=s_i^{-p}\in(0,1],\quad \phi=\sum_i\phi_i.
\]
In original variables this adds a benign quadratic floor: \(\phi(Sv)=2\sum(1+r_i)v_i^2+\sum|v_i|^p\ge F(v)\). If \(F(v)\le m\), then by Hölder \(\sum v_i^2\le m^{1-2/p}(\sum|v_i|^p)^{2/p}\le m\), so \(\phi(Sv)\le4m\). The transformed constraint is \(B S^{-1}x=d\). From it compute its row-space orthogonal projector \(P\) and its minimum Euclidean norm feasible point \(x_0\). Ordinary exact rank reduction and multiplication/inversion suffice in \(m^{\omega+o(1)}\) work; redundant consistent constraints are harmless. Feasibility is literally \(Px=x_0\) and \(Px_0=x_0\). Reject an inconsistent constraint or \(\|x_0\|^2>4m\), which is impossible on a promised call.

Let
\[
 k_i(t)=\phi_i(t)-t^2/2=\tfrac32t^2+c_i|t|^p,\quad
 x_i(z_i)=(k_i')^{-1}(z_i),\quad
 \psi_i(z_i)=2k_i^*(z_i).
\]
Here \(k_i'\) is strictly increasing on the real line with derivative at least 3. Thus \(x_i(z_i)\) is 1/3-Lipschitz and \(|x_i(z_i)|\le |z_i|/3\), and \(\psi_i'(z_i)=2x_i(z_i)\). Define the full unconstrained convex objective and its gradient
\[
 G(z)=\|(I-P)z\|^2+\sum_i\psi_i(z_i)-2\langle x_0,z\rangle,\qquad
 R(z)=2(I-P)z+2x(z)-2x_0. \tag{2}
\]
If \(x^*\) minimizes \(\phi\) over the transformed affine space, then \(y^*=\nabla\phi(x^*)\) belongs to the row space, by the usual first-order condition. The root \(z^*=y^*-x^*\) satisfies \(x(z^*)=x^*,\ (I-P)z^*=-(I-P)x^*\), and hence \(R(z^*)=0\). Conversely \(R(z)=0\) implies \(P x(z)=x_0\) and \((I-P)(z+x(z))=0\). Since \(z+x(z)=\nabla\phi(x(z))\), this is exactly primal feasibility and stationarity. The minimizer exists uniquely by strict convexity and coercivity of \(\phi\); \(\psi_i\) is strictly convex, so \(z^*\) is the unique root.

Crucially \(G\) has global gradient Lipschitz constant \(L=3\): the quadratic Hessian is \(2(I-P)\), and \(0<\psi_i''\le2/3\). On the promise, \(\phi(x^*)\le4m\) and direct expansion gives the exact initialization identity
\[
 G(0)-G(z^*)=2\phi(x^*)-\|x_0\|^2\le8m. \tag{3}
\]
Indeed \(\sum k_i^*(z_i^*)=\langle y^*,x^*\rangle-\|x^*\|^2/2-\phi(x^*)\), \(\langle x_0,z^*\rangle=\langle x^*,y^*\rangle-\|x_0\|^2\), and \(\|(I-P)z^*\|^2=\|x^*\|^2-\|x_0\|^2\). All formulas use actual vectors and the original affine constraint.

The same optimum has bounded q-mass:
\[
 \sum |z_i^*|^q\le C_p m. \tag{4}
\]
In fact \(z_i^*=3x_i^*+p c_i\operatorname{sign}(x_i^*)|x_i^*|^{p-1}\), \(|x^*|^q\le1+|x^*|^2\) coordinatewise, and \(c_i^q|x_i^*|^p\le c_i|x_i^*|^p\). This mass is not a bound on the Euclidean norm of \(z^*\) independent of p.

## 2. Adaptive mirror curvature budget and a monotone coordinate algorithm

Use one fixed differentiable even mirror \(\chi\), normalized by \(\chi(0)=\chi'(0)=0\), with
\[
 \chi''(t)=(1+|t|)^{-\alpha},\quad
 \chi'(t)=\operatorname{sign}(t)\frac{(1+|t|)^{1-\alpha}-1}{1-\alpha}. \tag{5}
\]
Its derivative is onto, and its inverse is the literal signed power. Write \(D_\chi(a,z)=\sum_i[\chi(a_i)-\chi(z_i)-\chi'(z_i)(a_i-z_i)]\). For all t, if \(x_i=x_i(t)\), then \(|t|=3|x_i|+p c_i |x_i|^{p-1}\) and \(c_i |x_i|^{p-2}\le p^{-\alpha}|t|^\alpha\), including the continuous zero-case. Consequently
\[
 \psi_i''(t)=\frac{2}{3+p(p-1)c_i|x_i(t)|^{p-2}}
 \ge \mu_p(1+|t|)^{-\alpha}=\mu_p\chi''(t) \tag{6}
\]
for a fixed \(\mu_p>0\). In particular \(G(z)-G(a)\ge\mu_pD_\chi(z,a)\) at \(a=z^*\); both Bregman orientations satisfy the same following mass bound. For scalars,
\[
 D_\chi(u,v)\ge \frac{(u-v)^2}{2(1+|u|+|v|)^\alpha}.
\]
It follows from splitting \(|z_i|\ge2|a_i|+2\) and its complement that either orientation, together with (4), bounds \(\sum|z_i|^q\) by \(C_p(m+D_\chi)\). Thus every point in the true sublevel \(G(z)\le G(0)\) satisfies
\[
 \sum_i |z_i|^q\le C_p m,\qquad \|R(z)\|^2\le2L(G(z)-G(a))\le C_p m. \tag{7}
\]
The gradient-inequality follows from the ordinary global smooth descent step to \(z-R(z)/L\), without claiming that the step is the algorithm.

First use exact scalar roots for the analysis. At \(z\), let \(w_i=(1+|z_i|+|R_i|)^\alpha,\ W=\sum w_i\). By (7), Jensen/Hölder and \(\alpha\le q,2\), \(m\le W\le C_pm\). Sample \(i\) with probability \(w_i/W\) and move just that coordinate by
\[
 \chi'(z_i')=\chi'(z_i)-h R_i/w_i \tag{8}
\]
with fixed \(0<h\le1/(32L)\). Along \(|t-z_i|\le |R_i|\), the mirror Hessian is at least \(1/w_i\). Thus the signed movement has \(|z_i'-z_i|\le h|R_i|\), and is opposite the gradient. Global smoothness gives \(G(z')\le G(z)\) for every possible selected coordinate. This proves the sublevel invariant, not just an expected invariant.

For completeness the actual one-coordinate Bregman identity in dual mirror coordinates is
\[
 D_\chi(a,z')-D_\chi(a,z)
 \le -\frac{hR_i(z_i-a_i)}{w_i}+\frac{h^2R_i^2}{2w_i}.
\]
The second term uses the inverse mirror gradient's Lipschitz bound \(w_i\) on the literal interval traversed by (8). Integrating the relative Hessian (6), and using co-coercivity of gradients of convex L-smooth functions, gives
\[
 R(z)^T(z-a)\ \ge\ \frac{\mu_p}{2}D_\chi(a,z)+\frac{1}{2L}\|R(z)\|^2.
\]
One may obtain the second bound by the standard smooth descent inequality applied to \(G(u)-\langle R(v),u\rangle\) with optimum v, and summing the two orientations. Relative Hessian integration gives the first inequality individually before averaging. Taking expectation in the one-coordinate identity and choosing h as above gives
\[
 \mathbb E[D_\chi(a,z')\mid z]\le (1-c_p/m)D_\chi(a,z). \tag{9}
\]
The new ingredient is the average weight \(O_p(m)\) and a true decreasing convex objective. There is no cleanup phase, no stochastic estimate of a dense residual, no need to evaluate the unknown comparator a, and no global Euclidean conditioning hypothesis.

## 3. Capped implementation, inexact scalar inversions, literal recovery

The scalar inverse \(x_i(z_i)\) is not a new exact primitive. Compute an approximation \(\widetilde x_i\) of absolute error \(\eta=m^{-C_p}\) times a sufficiently small fixed constant, using bisection on \([-|z_i|/3,|z_i|/3]\). This requires \(O_p(\log(2m))\) evaluations on the bounds (7); integer or noninteger fixed powers are permitted scalar evaluations. Start with \(\widetilde x(0)=0\), maintain \(u=(I-P)z\) by adding the one literal updated projector column times the movement, and recompute only the changed coordinate inverse. Put \(\widetilde R=2u+2\widetilde x-2x_0\). For the coordinate update use \(r_i=\widetilde R_i\) if \(|\widetilde R_i|\ge4\eta\), and zero otherwise. Then \(|r_i-R_i|\le6\eta\), and every nonzero r_i has the true gradient sign with \(|r_i|\le2|R_i|\). Recompute weights \((1+|z_i|+|r_i|)^\alpha\) and probabilities for this actual approximate r. Exactly the same argument gives \(|z_i'-z_i|\le h|r_i|\); with the true sign and the bound \(2h|R_i|\), true \(G\) is monotone. All mass bounds persist.

The one-coordinate mirror inequality is valid with r replacing R. In its averaged form the first inner product differs from the true \(R^T(z-a)\) by at most \(6\eta\|z-a\|_1\le C_p\eta m\) (use (4), (7) and Hölder). Also \(\|r\|^2\le2\|R\|^2+72m\eta^2\). Absorb the residual square with the smaller h. We obtain the actual estimate
\[
 \mathbb E[D_\chi(a,z')\mid z]\le (1-c_p/m)D_\chi(a,z)+C_p\eta. \tag{10}
\]
Initially \(D_\chi(a,0)\le C_p m\), by (3), (6). From (4), (7), each coordinate is \(\le C_p m^{1/q}\) in magnitude, and \(D_\chi(a,z)\ge c_pm^{-\alpha/q}\|z-a\|^2\). Thus by choosing the fixed exponent and coefficient in \(\eta\) large/small enough and using \(T=C_pm\log(2m)\) rounds, Markov gives \(\|z-a\|\le1\) with probability at least .99 (or any desired fixed constant closer to 1). The total operation count is \(O_p(m^2\log(2m))\) outside setup, using a fresh uniform scalar on [0,1] and prefix masses. Alternatively dyadic finite random strings approximating each prefix cumulative probability to inverse polynomial absolute accuracy give total variation \(<.001\) across the entire capped run; the finite-support implementation has the same success constant. The exact powers in (5) and (8) are in the stated real arithmetic model.

On nonpromised calls cap the observed \(\sum |z_i|^q,\ \sum r_i^2,\ W\) at the displayed sufficiently large \(C_pm\), rejecting if any exceeds its cap. Reject also any coordinate violating the corresponding polynomial bound before running its bisection. The true sublevel proof shows no cap fires on a promised call. Thus erroneous guesses cannot require unbounded time or a large scalar root search.

The physical affine solution is
\[
 \widehat x=(I-P)\widetilde x(z)+x_0,\qquad \widehat v=S^{-1}\widehat x. \tag{11}
\]
It is exactly feasible regardless of the quality of the sampled iterate. On the good event, \(\|\widehat x-x^*\|\le\|x(z)-x(a)\|+\sqrt m\,\eta\le1\) by the 1/3-Lipschitz inverse and projection contraction. Therefore by Minkowski in ℓ2 and ℓp (and \(c_i\le1\)), \(\phi(\widehat x)\le K_pm\) with fixed K_p. As \(\phi(Sv)\ge F(v)\), test the actual returned \(F(\widehat v)\le K_pm\), accepting only if it holds. This is the promised oracle for (1) with capped \(m^{\omega+o(1)}\operatorname{polylog}m\) work. No approximate factorization, numerical projection or uncertified scalar inverse is used to establish feasibility.

## 4. High relative accuracy for p≥2 by geometric residual refinement

Here we give the full reduction rather than assuming a high-accuracy solver for a different loss. It is the classical residual-refinement idea of AKPS2019. Write \(J(x)=\sum |x_i|^p,\ g=\nabla J(x)\) for the current actual feasible physical x. For scalar t,d and p≥2 there are fixed \(0<a_p\le b_p\) with
\[
 a_p(|t|^{p-2}d^2+|d|^p)
 \le |t-d|^p-|t|^p+p|t|^{p-2}td
 \le b_p(|t|^{p-2}d^2+|d|^p). \tag{12}
\]
Use continuous meanings when t=0 (p=2 is immediate). Taylor's integrated second derivative is \(p(p-1)d^2\int_0^1(1-s)|t-sd|^{p-2}ds\). The upper bound follows from \(|t-sd|\le|t|+|d|\). For the lower, if \(|d|\le|t|/2\), the integrand is at least \((|t|/2)^{p-2}\) apart from its weight. Otherwise \(|t|\le2|d|\); on \(s\in[0,3/4]\), the set where \(|t-sd|<|d|/4\) has length at most 1/2, so the remaining integral is at least \((1/16)(|d|/4)^{p-2}\). These constants depend only on p.

For homogeneous feasible corrections \(Ad=0\) set
\[
 W_x(d)=\sum (|x_i|^{p-2} d_i^2+|d_i|^p),\qquad
 M(d)=g^Td-a_p W_x(d).
\]
If \(J_*=\min_{Au=b}J(u)\) and \(M_*=\max_{Ad=0}M(d)\), then plugging \(d=x-x^*\) in (12) proves \(M_*\ge J(x)-J_*\). For the constant \(\lambda=\min(1,a_p/b_p)/2\), because \(W_x(\lambda d)\le\lambda^2W_x(d)\), the actual update improves \(J\) by at least \(\lambda M(d)\). Hence \(\lambda M_*\le J(x)-J_*\). The maximizer d* exists by coercivity on the linear subspace. If \(M_*>0\), the derivative in its radial direction gives
\[
 g^Td^*=a_p(2R_2+pR_p),\quad M_*=a_p(R_2+(p-1)R_p),
\]
where \(R_2,R_p\) are the two nonnegative pieces of \(W_x(d^*)\). In particular \(M_*\le g^Td^*\le2M_*\).

Start at the exact minimum Euclidean norm feasible point \(x^{(0)}\), where \(J_0=J(x^{(0)})\le m^{p/2-1}J_*\) by norm equivalence. If \(J_0=0\), finish. On each epoch with current feasible x, include zero as a valid correction and try all dyadic values \(t=J_0\,2^j\) between endpoints rounded outward at \(\delta/(2m^{p/2-1})\) and \(4/\lambda\) in units of \(J_0\), where \(\delta\) is the requested inner powered-objective accuracy. If \(J(x)-J_*>\delta J_*\), one of these O_p(log(m/δ)) grid values satisfies \(g^Td^*/2\le t\le g^Td^*\). For this value the actual affine residual program
\[
 \min W_x(d)\quad\text{subject to }Ad=0,\ g^Td=t
\]
has a witness \((t/g^Td^*)d^*\) of cost \(\le2t/a_p\). Normalize \(d=s v\) with \(s=(2t/(a_pm))^{1/p}\); then \(W_x(sv)/s^p=\sum (|x_i/s|^{p-2}v_i^2+|v_i|^p)\), whose optimum is at most m. The affine right side is \(g^Tv=t/s\). Apply the capped oracle §§1–3, rejecting inconsistent guesses. Every oracle acceptance supplies actual affine d with \(W_x(d)\le2K_p t/a_p\); in particular a feasible good guess succeeds with high constant probability. Set \(\beta=1/(4K_p)\) (increase K_p to at least 1), so \(M(\beta d)\ge\beta t/2\). The actual candidate \(x-\lambda\beta d\) improves J by at least \(\lambda\beta t/2\), which on the good guess is \(\ge(\lambda\beta/4)(J(x)-J_*)\). Evaluate all actual candidate objectives and keep only the best including x itself. Each update preserves the original constraints.

Run \(T_{\rm out}=C_p\log(m/\delta)\) epochs, independently repeating each capped residual trial \(O(\log(2T_{\rm out}))\) times. Conditional on the whole past whenever the target is not yet met, the specific good guess fails with probability at most \(1/(10T_{\rm out})\). Union bound over epochs and geometric improvement prove that the final feasible x has \(J(x)\le(1+\delta)J_*\) with probability at least .9 (increase constants if needed). The count of coordinate updates, projections and objective checks is \(m^{\omega+o(1)}\operatorname{polylog}(m/\delta)\), with no dependence on coefficient spread nor use of a bit-size-driven line search. The grid scale J_0 is a nonzero actual objective and all other ratios have dimension-controlled bounds. The known source refinement gave improvement once a nonlinearly smoothed residual is solved; the new oracle solves the residual by one projector setup and near-quadratic nonlinear work.

## 5. The range 1<p<2 and a true Las Vegas certificate

Fix \(1<p<2\), put \(q=p/(p-1)>2\), and let P be the original row-space orthogonal projector and \(x_0\) the minimum Euclidean norm feasible point. If \(x_0=0\), the zero solution is exact. Else form the nonempty dual affine minimization
\[
 \min_{Pu=u,\ \langle x_0,u\rangle=1}\|u\|_q^q. \tag{13}
\]
It is just another ordinary affine q-norm problem in m variables, with redundant rows allowed. If \(u^*\) is its minimizer then the affine KKT equations and \(\langle x_0,u^*\rangle=1\) give
\[
 x^*=\frac{\operatorname{sign}(u^*)|u^*|^{q-1}}{\|u^*\|_q^q},
 \qquad Px^*=x_0. \tag{14}
\]
Indeed \(P(\operatorname{sign}u^*|u^*|^{q-1})=\|u^*\|_q^q x_0\) by taking its inner product with \(u^*\). Hölder at any feasible x, \(\langle x,u^*\rangle=1\), proves that (14) is a true primal norm minimizer (its norm is \(1/\|u^*\|_q\)). Apply §4 to (13) with powered relative accuracy \(\delta'\). By (12) for q and stationarity,
\(\|u-u^*\|_q\le C_q(\delta')^{1/q}\|u^*\|_q\).
The pointwise mean-value bound for the signed \((q-1)\)-power and Hölder yield
\[
 \|\operatorname{sign}u|u|^{q-1}-\operatorname{sign}u^*|u^*|^{q-1}\|_p
 \le(q-1)(\|u\|_q+\|u^*\|_q)^{q-2}\|u-u^*\|_q.
\]
Thus the approximate formula \(x'=\operatorname{sign}u|u|^{q-1}/\|u\|_q^q\) has
\(\|x'-x^*\|_p\le C_p(\delta')^{1/q}\|x^*\|_p\). Repair by \(x=(I-P)x'+x_0\) giving literal primal feasibility and
\[
 \|x-x^*\|_p\le m^{1/p-1/2} C_p(\delta')^{1/q}\|x^*\|_p
\]
by Euclidean contraction and norm equivalence. Taking \(\delta'\) polynomially small in \(\epsilon/m\) has only logarithmic cost. At p=2 the direct exact Euclidean solution suffices.

Finally, for every p, verify the returned primal vector using its own actual row-space witness \(w=P(\operatorname{sign}(x)|x|^{p-1})\). If the nonzero optimum case holds, accept only when
\[
 \langle x_0,w\rangle>0,\qquad
 \|x\|_p\|w\|_q\le(1+\epsilon)\langle x_0,w\rangle. \tag{15}
\]
Every such acceptance is a valid relative guarantee by Hölder on every feasible point; no stochastic assumption enters the test. To see the test succeeds with high probability using a tighter internal tolerance, let \(x^*\) be the true minimizer and \(w^*=\operatorname{sign}(x^*)|x^*|^{p-1}\) (already in the row space). For p≥2 the internal relative powered-objective bound δ implies by (12) and stationarity \(\|x-x^*\|_p\le C_p\delta^{1/p}\|x^*\|_p\). For p<2 use the just-proved recovery bound. In either case choose this relative vector error \(\rho\) polynomially small in \(\epsilon/m\). The signed power map has the bound
\[
 \|\operatorname{sign}(x)|x|^{p-1}-\operatorname{sign}(x^*)|x^*|^{p-1}\|_q
 \le C_p\rho^{\min(1,p-1)}\|x^*\|_p^{p-1}.
\]
For \(p\ge2\) this is the same mean-value/Hölder proof as above; for \(p<2\) the signed power of exponent \(p-1\in(0,1)\) is Hölder with scalar constant \(2^{2-p}\), and \((p-1)q=p\). The operator norm \(\|P\|_{q\to q}\le m^{|1/q-1/2|}\) by Euclidean contraction. Consequently \(\|w-w^*\|_q\le \gamma\|x^*\|_p^{p-1}\) with \(\gamma=\epsilon/100\) by the polynomial tightening. Then
\[
 \langle x_0,w\rangle=\langle x^*,w\rangle\ge(1-\gamma)\|x^*\|_p^p,\quad
 \|w\|_q\le(1+\gamma)\|x^*\|_p^{p-1},\quad
 \|x\|_p\le(1+\rho)\|x^*\|_p .
\]
For \(\rho\le\epsilon/100\), (15) holds with strict room. Thus one complete capped trial passes the actual certificate with probability at least .9. Repeat independent complete trials until it passes. Every accepting output is feasible and relatively optimal, and the expected work remains \(m^{\omega+o(1)}\operatorname{polylog}(m/\epsilon)\). Here all scalar objective, gradient, and certificate calculations use the stated exact-power arithmetic convention; arbitrary precision bit complexity is not asserted.

The proof is for explicit general-purpose numerical linear algebra. It is not a row-query or sketching theorem, not an inverse-stability result, and neither assumes a diagonal preconditioner of the original problem nor needs any condition-number estimate.

## Exact reproduction scope

The fixture validates the algebraic core of the new convex reflection, literal physical constraints and duality, mirror-coordinate descent through actual exact scalar cases, and the range/normalization and feasible-repair identities. It does not empirically establish the dimension-uniform analytic inequalities or the asymptotic runtime.
