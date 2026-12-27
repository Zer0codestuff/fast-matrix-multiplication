# Optimal diagonal preconditioning at square-root optimal condition cost

December 27, 2026. **Resolution of the explicit outer-scaling algorithmic question in Jambulapati--Li--Musco--Shiragur--Sidford--Tian (NeurIPS 2023), §1.3 and conditional Theorem 16.** This is an algorithm for arbitrary positive definite matrices, not a heuristic, restricted spectrum, or improvement to the Jacobi approximation factor.

Let K be any real symmetric positive definite n-square matrix, with read access to its diagonal and vector multiplication at cost T_mv(K) >= n (in particular O(nnz(K)) for a sparse input). Set

    kappa_* = min_{D>0 diagonal} cond_2(D K D).

For every 0<eps<=1/2 and 0<delta<1, an algorithm without prior knowledge of kappa_* returns a positive diagonal D with

    cond_2(D K D) <= (1+eps) kappa_*

with probability >=1-delta. Its expected real arithmetic work and, with probability >=1-delta, its realized work are

    T_mv(K) sqrt(kappa_*) poly(eps^-1, log(2n kappa_*/(eps delta))).       (T)

All preconditioning work is charged. For fixed relative preconditioner accuracy this is soft-O(nnz(K) sqrt(kappa_*)), matching the asymptotic work of the optimally preconditioned CG iteration when the best diagonal scaling is known in advance. It reduces the previous unconditional kappa_* exponent from 3/2 to 1/2. The same proof applies to complex Hermitian positive definite input using complex matrix-vector products and real Rademacher probes. It is an exact-real scalar-work theorem with the standard scalar square-root operation for the initial diagonal normalization; all subsequent arithmetic can use +,-,*,/, comparisons and random fair bits. No ideal transcendental or matrix-function oracle is necessary. The [finite-word companion](../finite-word/README.md) separately establishes an ordinary bit-arithmetic implementation. No claim for inner rectangular row scaling or arbitrary nonsymmetric two-sided scaling; no general change to the square matrix multiplication exponent.

## 0. Direct prior and significance

- Jambulapati, Li, Musco, Shiragur, Sidford, Tian, [Structured Semidefinite Programming for Recovering Structured Preconditioners](https://arxiv.org/pdf/2310.18265), NeurIPS 2023, Theorems 1 and 14: constant-relative optimal outer scaling in T_mv(K) times kappa_*^(3/2) times polylogarithmic factors. Their §1.3 explicitly asks for exponent 1/2 to match the best subsequent solver, and Appendix D Theorem 16 obtains it CONDITIONAL on Assumption 1 (a then open general width-independent mixed positive SDP solver). We obtain that exponent unconditionally for the outer scaling task by a different algorithm. We credit their Appendix A shift monotonicity and homotopy ingredients, Appendix C Jacobi kappa_*^2 guarantee, and their earlier [arXiv:2008.01722](https://arxiv.org/abs/2008.01722). The fact that diagonal regularization preserves optimal conditioning is not new.
- Qu, Gao, Hinder, Ye, Zhou, [Optimal Diagonal Preconditioning](https://arxiv.org/abs/2209.00809), proves SDP formulations and interior-point algorithms.
- Dogan, Ergur, Tsigaridas, [Optimal Preconditioning is a Geodesically Convex Optimization Problem, arXiv:2512.06618v1](https://arxiv.org/html/2512.06618v1), general geodesic convexity for unitarily invariant condition objectives (Theorem 2.2); their quantitative smooth first-order algorithms in §2.3 and §5.4 use the Frobenius condition, with dimension-dependent bounds (Theorem 2.6). We credit convexity, not first proof of log-convexity. Their Frobenius condition cannot replace the spectral condition up to a dimension-free constant. The new specific ingredients are the Schatten-log approximation with operator-direction smoothness, l1-accurate power-diagonal gradients, box optimization that is monotone and dimension-free in its number of iterations, and the safe homotopy/capped unknown-optimum search.
- Gao, Qu, Udell and Ye, [Scalable Approximate Optimal Diagonal Preconditioning, arXiv:2312.15594v2](https://arxiv.org/html/2312.15594v2), develops practical black-box dimension reduction and column generation, with experiments above dimension 10^7. Its Theorem 4.1 controls a fixed low-dimensional subspace optimum using a separation oracle; it is not the full diagonal near-input square-root optimum bound here.
- [arXiv:2509.23439](https://arxiv.org/abs/2509.23439) develops alternative kappa and omega optimal diagonal preconditioning by subgradient/affine formulations. Direct current 2025--26 arXiv/GitHub searches for optimal outer scaling at sqrt(kappa_*), width-independent mixed positive SDPs, log-geodesic first-order scaling and 2026 preconditioning identified no unconditional matching outer-scaling complexity theorem. The 2025 dynamic power paper still notes the error in the earlier mixed packing/covering SDP convergence claim. We do not assume any disputed width-independent solver. This is a bounded novelty check, not an absolute claim about all literature.

## 1. Scalar log domain, smoothing with absolute curvature, and shift path

Obtain the unit-diagonal Hermitian positive definite H=J K J, J=diag(K_ii^(-1/2)). The optimum kappa_* is unchanged. For D(x)=diag(exp(x_i)), M_t(x)=D(x)(H+tI)D(x), every minimizer of cond_2(M_0) may be represented in a finite box: diagonal Rayleigh bounds imply

    exp(2(max x_i-min x_i)) <= cond_2(M_t(x))

because the diagonal of H+tI is constant. Global scalar dilation does not change conditioning. Restricting min_i x_i=0 shows compactness of every bounded condition sublevel and attainment of the infimum. If a positive diagonal D achieves a condition <=k, then cond_2(D^2)<=k, and since D H D has maximum diagonal max_i D_ii^2, its least eigenvalue is >=max_i D_ii^2/k. Congruencing back gives lambda_min(H)>=1/k. Thus

    lambda_min(H)>=1/kappa_*, lambda_max(H)<=n.                         (1)

For every t>=0 the optimal condition for H+tI is at most kappa_*: use an optimal diagonal D at t=0, for which D H D and tD^2 each have condition <=kappa_* (the zero second term is harmless). A sum of two positive matrices with condition <=k has condition <=k by Rayleigh quotients. In particular every shifted optimum is attained, and its representative x with min x=0 has max x<= (log kappa_*)/2.

For an even integer p≥2 define

    F_t(x) = (log tr(M_t(x)^p) + log tr(M_t(x)^(-p))) / p.
    log cond_2(M_t(x)) <= F_t(x) <= log cond_2(M_t(x))+2 log(n)/p.        (2)

The algorithm never needs to evaluate these logarithms. We use this analytic objective as a Lyapunov function.

Here is the crucial dimension-independent curvature bound. Let V=diag(v) for an arbitrary real direction v and let M(s)=exp(sV) M exp(sV). Then M'=VM+MV. Write S=tr M^p, N=tr VM^p. The directional derivative of log(S)/p is 2N/S. Differentiate using the product rule:

    S' = 2p N,
    N' = sum_{j=0}^{p-1} [tr(V M^j V M^(p-j))
                            + tr(V M^(j+1) V M^(p-1-j))].

In a unitary eigenbasis of M, each term with exponents j and p-j is sum_{a,b} |V_ab|^2 lambda_b^j lambda_a^(p-j). It is nonnegative, at least sum_a |V_aa|^2 lambda_a^p, and at most ||V||_op^2 S by the scalar weighted AM--GM inequality and row/column squared norm bounds for V. The first lower bound is at least N^2/S by scalar Cauchy--Schwarz. This gives

    0 <= (log S/p)'' = 2N'/S - 4p N^2/S^2 <= 4p ||v||_infty^2.

Since M(s)^(-1)=exp(-sV) M^(-1) exp(-sV), the same estimate applies to the inverse term. Hence for all x,v,

    grad F_t(x) = 2(diag(M_t^p)/tr(M_t^p) - diag(M_t^(-p))/tr(M_t^(-p))),
    0 <= v^T Hess F_t(x) v <= 8p ||v||_infty^2.                         (3)

This proves ordinary Euclidean convexity in the log coordinates, including repeated eigenvalues. By positive semidefiniteness of the Hessian and Cauchy--Schwarz for its quadratic form,

    ||grad F_t(x)-grad F_t(y)||_1 <= 8p ||x-y||_infty.                  (4)

No Frobenius radius or dimension factor enters the smoothness bound or dual gradient norm. This choice of geometry is essential.

For a proposed optimum-condition guess k>=1, set tau=eps/100, take even p>=max(2, 8 log(2n)/tau) (integer powers of two give an equivalent integer bound), and let R=1+ceil(log_2(2k)); use the box C=[-R,R]^n. All needed integers can be chosen by doubling. Set a shift sequence t=n,n/2,n/4,..., ending at the FIRST t<=1/(2k), then append t=0 exactly. There are O(log(2nk)) stages. Whenever k>=kappa_*, every shifted optimum is represented in C. The first x=0 has condition <=2. Consecutive positive shifts are Loewner-comparable within factor two, and by (1) the final jump to zero is comparable within factor 3/2. The same bounds hold after any diagonal congruence. Therefore any (1+O(tau))-optimal scaling from one stage is a constant-condition-factor warm start at the next, relative to kappa_*. We use this to control the cost of every gradient evaluation, not only the terminal preconditioner.

## 2. A monotone polylogarithmic log-box optimizer

For a fixed stage suppose we can calculate a vector g with ||g-grad F_t(x)||_1<=eta, where eta=tau/(8R). Choose s minimizing g^T s over C coordinatewise (s_i=-R sign(g_i), arbitrary endpoint if g_i=0). Denote G=g^T(x-s)>=0. If G<=tau/2, convexity gives

    F_t(x)-min_C F_t <= max_{y in C} grad F_t(x)^T(x-y)
                       <= G+2R eta <= 3tau/4.

Otherwise update x <- (1-alpha)x+alpha s with fixed rational

    alpha=tau/(128 p R^2).

By (3), the descent inequality along the actual line segment is

    F_t(x+alpha(s-x)) <= F_t(x) - alpha(G-2R eta)
                         + (8p/2)alpha^2(2R)^2
                      <= F_t(x) - alpha tau/8.                         (5)

The whole candidate line lies in C. This uses a true inexact-gradient stop criterion and strict objective monotonicity on all nonterminal steps, without computing objective values or doing uncharged searches.

For good k>=kappa_*, at each finished stage F_t(x) <= log(kappa_*)+tau+2 log(n)/p <= log(kappa_*)+2tau; in particular the condition is at most exp(2tau) kappa_*. The first warm start has F<=log 2+tau, and each later one has F<=log(2k)+3tau < log(4k). The exact objective is nonnegative. Monotonicity then keeps EVERY evaluation point at condition <=4k and guarantees termination within

    N_cap = 1+ceil(16 (1+ceil(log_2(4k)))/(alpha tau))                   (6)

updates per stage. This cap is deliberately generous. At a wrong guess, or if random estimates misbehave, abort that guess if the iteration cap is met. On a correct guess with the promised gradient accuracy no such abort occurs. The number of iterations is polylogarithmic in n,k for fixed eps, independent of dimension apart from those logarithms. The selection, dot product, and update use O(n) operations.

## 3. Actual inexpensive stochastic gradients with unknown condition

Here and below every random call is fresh conditional on its history. No independence of the adaptively chosen current matrix from previous calls is assumed.

**Scalar exponential evaluation.** At conceptual x in C calculate positive diagonal E with relative entry errors <=zeta where zeta=eta/(128p). An ordinary polynomial Taylor sum of degree O(R+log(2/zeta)) suffices: for |x|<=R the remainder is <=exp(R)R^(q+1)/(q+1)!, while exp(x)>=exp(-R), so by the elementary factorial bound one can choose q by integer upper bounds. Thus no exact exponential is used. Put x'=log diag(E), so ||x'-x||_infty<=2zeta and (4) pays at most eta/8. The physical matrix B=E(H+tI)E has condition <=exp(8zeta) times cond_2(M_t(x)). In the good induction this is <=5k. Each B multiplication uses one actual K product plus diagonal operations, not a constructed dense matrix.

**Top eigenvalue scale.** For any Hermitian positive definite B and 0<r<1/4 obtain ell<=lambda_max(B) and ell>=(1-r)lambda_max(B) with failure probability <=beta in O(r^-1 log(2n/r) log(2/beta)) products. Use independent random sign vectors g, their normalized Rayleigh quotients after O(r^-1 log(2n/r)) powers, and choose the largest. Indeed for any fixed unit (real or complex) eigenvector u, E|u* g|^2=1 and E|u* g|^4<=3, so Paley--Zygmund gives Pr(|u* g|^2>=1/2)>=1/12. Writing the normalized squared spectral amplitudes of B^d g, the total mass of labels <=(1-r/2)lambda_max relative to the top atom is <=2n(1-r/2)^(2d). For d large as stated this is <=r/2, so the Rayleigh quotient is >=(1-r)lambda_max. Repetition and union handles every call. The quotient always lies in the spectral interval. One may maximize with max_i B_ii, which preserves the bounds. All operations are elementary. Use r=tau here and set b=ell/(1-tau), hence on success lambda_max(B)<=b<=lambda_max(B)/(1-tau).

**Inverse power approximation.** Set a=b/(100k). If B has condition <=5k and the power scale is good, its entire spectrum is in [a,b]. Uniformly on x in [a,b], let

    c=(b+a)/(b-a), d=2/(b-a),
    Q_m(x) = [1-T_m(c-d*x)/T_m(c)]/x.

The numerator vanishes at x=0, so Q_m is a polynomial of degree m-1. It is evaluated without inverting B: the divided difference U_j(x)=(T_j(c)-T_j(c-d*x))/x satisfies U_0=0, U_1=d,

    U_{j+1}(x)=2(c-d*x) U_j(x)+2d T_j(c)-U_{j-1}(x),

and Q_m=U_m/T_m(c). Scalar Chebyshev recurrence supplies T_j(c); each vector U update costs one B multiplication. For a known rational xi=eta/(128p), choose m with T_m(c)>=1/xi by doubling m then evaluating the scalar recurrence, or use an explicit upper integer bound. Since c>1 and arcosh(c)=log((sqrt(b/a)+1)/(sqrt(b/a)-1))>=2/sqrt(b/a), this takes m=O(sqrt(k) log(2/xi)) steps up to a constant. Then

    |x Q_m(x)-1|<=xi on [a,b].

The degree depends only on k,eps,p,R and not on any proposed unknown lower eigenvalue. Even if the guess is wrong the polynomial operations remain defined and their number stays capped. In the good case r_p=p/2 repeated polynomial-vector applications commute, so every eigenvalue of Q_m(B)^p differs from the corresponding eigenvalue of B^(-p) by relative <=2p xi (using xi p<=1/16). This is a Loewner relative sandwich for the entire resulting covariance, not just for its trace. There is no k^p precision or iteration factor in exact arithmetic.

**Diagonal masses by signs.** For any fixed real or complex matrix C0, the nonnegative random variable |(C0 g)_i|^2 has mean ||(C0)_{i,:}||_2^2 and variance <=2 times its squared mean, by the same fourth moment identity. A median of O(log(2n/beta)) independent averages of O(theta^-2) probes therefore estimates every row squared norm within factor (1±theta), with failure probability <=beta, by Chebyshev, a binomial Chernoff bound and a union bound. Zero means are returned as zero. Use theta=eta/128 for C0=B^(p/2) and C0=Q_m(B)^(p/2), via actual matrix and polynomial-vector actions. On good calls their expected diagonal masses are respectively the exact diag B^p and diag Q_m(B)^p. The Loewner sandwich above gives relative errors <=theta+2p xi+2theta p xi <=eta/16 compared to diag B^(-p). The same holds for the forward masses. If each nonnegative mass is estimated within 1±z, where z<1, normalization by its total gives l1 error at most 2z/(1-z); the totals are strictly positive in a good call. With the chosen constants the combined error of twice the difference of these normalized vectors is <=7eta/8 (and the exponential debit <=eta/8). For example each z<=eta/16 gives sum <=8z/(1-z)<(3/4)eta for eta<=1. Thus the returned g satisfies the promised l1 error. Abort an invalid zero normalization, possible only on bad calls/guesses.

Each full gradient uses

    O(T_mv(K) sqrt(k) poly(eps^-1, log(2nk/(eps beta))))

work, including preprocessing diagonal operations, power scales, all probe actions, median and normalization, and the actual x-coordinate update. The bound is worst-case on the number of arithmetic operations at a given guess even for a failed random seed. On every good gradient the deterministic monotone proof §2 closes inductively with B conditioned by <=5k; this is not a circular conditioning assumption.

## 4. Unknown optimum, reliable final test, and complete ledger

Guess k_j=(1+tau)^j for j=0,1,..., restarting the entire log-box and shift path at each guess. Keep the caps (6). Upon completion of the zero-shift stage compute the positive physical E as in §3 and test the actual B=E H E for acceptance. The returned scaling is D=E J. Here is a spectrum condition test whose cost is O(T_mv(K) sqrt(k_j) poly(eps^-1,log(2nk_j/beta))). Compute the same top b=ell/(1-tau). Define A0=b/((1+10tau) k_j), so 0<A0<b. If the true minimum eigenvalue is >=A0 and b>=lambda_max, the test must accept. If the minimum is <=(1-tau) A0, it rejects with probability >=1-beta (conditional on the independent top scale). Use

    P_l(B)=T_l((b+A0-2B)/(b-A0)),

with degree l chosen so that T_l(1+2tau A0/(b-A0))>=4 sqrt(n). Its degree is O(sqrt(k_j/tau) log(2n)) since arcosh(1+2tau/((1+10tau) k_j-1)) >= c sqrt(tau/k_j) (use the elementary arcosh bound for arguments in [1,2], and monotonicity for larger ones). On [A0,b] all |P_l|<=1. For a sign probe g its output squared norm is then <=n, deterministically. If the smallest label is <=(1-tau)A0, a probe has projection squared >=1/2 on its eigenvector with probability >=1/12, on which the norm squared is >=8n. Reject when any of O(log(2/beta)) fresh probes exceeds n. The degree and scalar checks are finite and all comparisons can use squared norms; no eigenvalue oracle and no exact square root beyond the original normalization.

For k_j>=kappa_* and all good gradient calls, the final physical B has condition <=exp(2tau+8zeta) kappa_* <=(1+4tau) k_j. Since b<=lambda_max/(1-tau), this ensures lambda_min >=A0; final test passes on a good top scale. Conversely whenever a candidate is accepted under good top and test events, the actual condition obeys

    cond_2(B) <= (1+10tau) k_j/(1-tau) <= (1+12tau) k_j.               (7)

This converse is true even when the previous optimization or the kappa_* guess is wrong; it does not depend on tracing gradients at a wrong conditioning guess. The first guess j_* at least kappa_* has k_j_* <=(1+tau)kappa_*. Thus, if all relevant random calls are good, the algorithm stops no later than j_* and any accepted matrix meets the desired 1+eps factor by (7).

For implementation set delta0=min(delta,1/16). At guess j allocate total call failure beta_j=delta0/[2(j+1)^2], divided evenly among a deterministic polynomial/polylogarithmic upper bound on the number of calls (stages, capped updates, final tests). For the good-guess analysis each call's error probability is conditional on the transcript up to its issuance and on the good-guess induction, so a union bound suffices; on bad guesses only the unconditional top/test calls need accuracy. The total failure before and including j_* is <=delta. No distribution is conditioned on a final acceptance event.

The per-guess *capped* work is T_mv(K) sqrt(k_j) times a fixed polynomial in eps^-1 and log(2n k_j (j+1)/(eps delta0)); scalar diagonal normalization performed once. Summing geometrically before j_* costs at most an extra O(1/tau) factor. At all guesses from j_* onward, conditional on any earlier failures, independent fresh randomness gives success of that guess's optimization and test with probability >=1-beta_j >=15/16. Costs grow by sqrt(1+tau) per guess times a polynomial in its logarithm, so the expected additional cost after j_* is bounded by the same order as the first good guess: explicitly for l further guesses, the survival probability <=16^(-l), and the ratio of the polynomial log factors is bounded by a fixed polynomial in (l+1), while sqrt(1+tau)^l<2^l. This also proves almost-sure termination under the input SPD promise. This establishes both the expected and the stated high-probability work bound (T) without a prior kappa_* bound or an uncharged lower-eigenvalue oracle.

The resulting D can be used repeatedly, with standard CG or Chebyshev iteration in O(T_mv(K) sqrt(kappa_*) log(2 kappa_*/tol)) operations for a relative energy/forward tolerance, in the same arithmetic setting. This directly realizes the previously conditional square-root dependence for the **preconditioning computation itself**, and hence for a single optimally diagonally scaled solve as well as many subsequent solves. The factor involving the original unscaled condition is absent.

## 5. Exact controls and limitations

The accompanying standard-library rational checker exercises the literal derivative/product/Hessian identities for noncommuting SPD examples, the normalized physical gradient, inverse divided-difference polynomial action, full sign mass expectations, log-box descent constants, shifted Loewner and diagonal inequalities, the actual conditional final certificate and guess ledger. Such finite controls supplement the analytic proof and do not replace the probabilistic or asymptotic steps.

This is not an assertion that the many polylogarithmic factors or eps dependence are small on current hardware; no runtime speedup measurements, ordinary exponent, or optimal finite-bit implementation are claimed. For sparse input the bound improves the known asymptotic kappa_* dependence unconditionally; for arbitrarily large condition one may separately use standard dense solvers, taking the better cost. The full mixed positive SDP and inner scaling problems remain open in this proof.
