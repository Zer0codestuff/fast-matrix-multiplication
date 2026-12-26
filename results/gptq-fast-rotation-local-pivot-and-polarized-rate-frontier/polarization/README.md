# Exact limiting rate on aligned two-round Walsh inputs, and a strict mean-gap counterexample

This companion strengthens the fixed-order obstruction in the [main GPTQ proof](../README.md). It concerns exactly R=D1 H_n D2 H_n, independent fair signs and normalized Sylvester Walsh, ordinary binary lexicographic order, no output permutation. The input is Sigma_n=diag(lambda_+ I_m,lambda_- I_m), n=2m, 0<lambda_-<lambda_+ fixed. The main proof gives its two actual independent-internal-coordinate blocks with complementary iid two-point eigenvalues.

**The full normalized pivot mean converges almost surely to a scalar A/H recursion limit**, described below. Moreover for the specific bounded-condition spectrum {1,1/64}, equal multiplicities, the limiting high-rate rate gap is STRICTLY SMALLER than the Haar gap. We give an exact integer certificate with a separated rational comparison, not a floating-point estimate or inference from a prefix discrepancy. The gap difference is at least (1/2)log_2(125/124)>0. This explicitly establishes that even the complete high-rate basis gap, not just individual pivot profiles or condition (L), need not follow Haar for the practical sign-only two-round law. It does not assert the worst-case gap among arbitrary inputs, low-rate performance, hardware, or any LLM task accuracy.

## 1. Literal binary arithmetic/harmonic Cholesky recursion

For any positive diagonal eigenvalue list x of length 2s in the ordinary Sylvester order, write x=(u,v) with equally sized lists. The matrix H_(2s) diag(x) H_(2s) has blocks

    A=H_s diag((u+v)/2) H_s,    B=H_s diag((u-v)/2) H_s,
    [[A,B],[B,A]].

Since A and B commute under their common real orthogonal diagonalization, its leading s pivots are those of A. The trailing s pivots are precisely those of the Schur complement A-B A^-1 B, which is H_s diag(2uv/(u+v)) H_s. All operations on lists here are componentwise. This is a literal exact Cholesky identity, with no numerical approximation. Recursively, the pivot sequence of a Walsh-conjugated diagonal matrix is that of the binary arithmetic and harmonic mean recursion, in binary order.

Now start with an iid two-point law nu on {lambda_+,lambda_-}, with equal probabilities. For each binary word w in {A,H}^d define a probability law nu_w: at a step take two independent draws x,y from the current law and replace them by A(x,y)=(x+y)/2 or H(x,y)=2xy/(x+y), according to that word. At depth d, every empirical list for a fixed branch in the length-m recursion consists of independent draws from nu_w, because its elements depend on disjoint groups of 2^d original independent values. Lists of DIFFERENT branches need not be independent.

Every subsequent Cholesky pivot is positive; arithmetic mean of those pivots is no larger than the mean eigenvalue of that subproblem (sum of squared Cholesky diagonal entries is at most the sum of squares of all Cholesky entries, the trace), and no smaller than its geometric mean (AM-GM and determinant invariance). Therefore for each fixed depth d, with m>=2^d the full mean pivots of the sign-only example lie between the averaged empirical geometric means and arithmetic means of all depth-d lists, applied separately to the two blocks. Their eigenvalue lists have the same marginal iid law; complementing the signs in the other block need not create independence. By bounded scalar concentration, a union over the finitely many fixed branches and Borel--Cantelli along Walsh sizes, these bounds tend almost surely to

    L_d=2^-d sum_w exp(E_{nu_w} log X),
    U_d=2^-d sum_w E_{nu_w} X.                               (1)

The same conclusion holds for the whole input, not just a distributional average over Cholesky steps. No interchange of a growing depth with sample size is used.

## 2. A convergent exact description

The arithmetic-harmonic pair satisfies A(x,y)H(x,y)=xy and (A+H)/2<=A. Hence L_d is nondecreasing (the two child expected logarithms average to the parent expected logarithm, then exponential Jensen), and U_d is nonincreasing.

Let Z=log X and Z' an independent copy in a branch. Child log values are (Z+Z')/2 plus or minus g((Z-Z')/2), with g(z)=log cosh(z). If V denotes the parent log variance, averaging the two child log variances cancels the cross covariance and gives

    (V_A+V_H)/2 = V/2 + Var(g((Z-Z')/2)).
 
All original and derived values stay in [lambda_-,lambda_+]; put K=lambda_+/lambda_->1, c=tanh((log K)/2)<1. On this fixed interval of arguments, |g(z)|<=c|z| by the derivative bound and g(0)=0. Thus the average child variance is <=(1+c²)V/2. Iterating and taking the equally weighted average over branches gives a geometric decay in d of the average log variance. Taylor's inequality on the bounded log interval gives E exp Z-exp(E Z)<=lambda_+ Var(Z)/2. Consequently U_d-L_d tends to zero geometrically for each fixed K, and they squeeze a common limit D_pol(nu). Inequality (1), simultaneously on countably many fixed depths, proves almost sure convergence of the actual full mean pivot to D_pol(nu). The exact limiting rate is (1/2) log_2[D_pol(nu)/GM(nu)]. This characterization uses no assumption of independence between different branch lists or across sizes.

## 3. Exact strict separation of the full mean for one fixed bounded spectrum

By scale invariance multiply the normalized eigenvalues {1/64,1} by64 and work with {1,64} equally likely. Write nu_64=(delta_1+delta_64)/2. The associated Haar profile from Definition 1 of arXiv:2611.01669v1 satisfies the exact quadratic

    2(1-t) h² + (2t-1)65 h - 128 t =0                       (2)

with its unique positive root for t>0 (linear at t=1). This follows by eliminating s from T(s)=t and h=ts/(1-t). The profile is nonincreasing. The checker uses the 4096 right endpoints of a uniform partition of [0,1], brackets the root of (2) below to a multiple of 2^-16 by exact integer bisection, and sums those lower values. Every polynomial sign is computed by clearing the positive denominators. Thus this is a certified lower Riemann sum, and it gives

    D_Haar(nu_64) > 25/2.                                 (3)

All quantities in this calculation correspond to the scaled equal-mass law nu_64.

For the polarized mean, we give a rigorous stochastic upper to U_9 by the following finite integer recursion. Grid points are x/16 for integer x from16 to1024. Represent each distribution by nonnegative integer masses summing to M=2^30. Initial masses are M/2 at grid 16 and1024. Whenever two independent values i/16,j/16 couple at a step, their arithmetic mean rounds UP to integer grid ceil((i+j)/2) and their harmonic mean rounds UP to ceil(2ij/(i+j)). Both operations are increasing in both arguments. Accumulate exact integer mass products (denominator M²), with the usual factor of two for unordered unequal pairs. Then round each cumulative mass DOWN to a multiple of M by floor(cumulative/M); differences are the next integer masses (total M). This CDF rounding moves any affected mass upward in stochastic order, and upward value rounding also preserves an upper stochastic bound. Inductively the current laws dominate the true branch laws separately, and so their equally weighted average means bound U_d above. This is a one-sided rigorous numerical enclosure with integer calculations, not a heuristic approximation. Exact checker verifies the total mass at every branch, then at depth 9 obtains

    upper U_9 = 108789780070304 / 8796093022208 < 62/5.       (4)

In particular D_pol<=U_9<12.4<12.5<D_Haar. Only monotonicity and a finite upper bound are needed to separate the two limits; the convergence proof in Section 2 identifies the sign-only limit as well. Since GM of the original spectrum is the same in both comparisons, (3)--(4) imply

    Delta_Haar - Delta_fixed >= (1/2) log_2(125/124)>0.

The strict inequality could be strengthened with a finer enclosure; no claim to a sharp numerical gap constant. The exact checker additionally verifies the literal arithmetic/harmonic pivot recursion on rational diagonal examples. It contains no fitted floating-point constants or measured model quantization result.

## 4. Prior distinction and replay

Primary comparison: arXiv:2611.01669v1, Definition 1, Proposition 1, Theorem 1, §9 and Appendix A.5 (§E.2--E.3 experiments). The primary explicitly leaves the worst-case sign-only law open; its empirical Hadamard comparisons do not give this limiting aligned two-point rate formula or strict separated mean-pivot example. The scalar A/H identity and AM-GM are classical. The new conclusions concern their exact repeated use in the actual aligned *two-round* covariance, a convergent rate characterization of that family, and a rigorous separated comparison with Haar. Fresh direct searches on "GPTQ Hadamard arithmetic harmonic Cholesky polarization" found no equal-scope limiting comparison. This result is independent of the random-output-order positive result in the main proof. No assertion about general fixed-order worst case or finite-rate quantization.

The complete standard-library Python program is verify.py; all mass calculations, Schur/Cholesky identities and (2)--(4) are exact integers/rationals. It reproduces its small JSON output byte-identically using replay.sh. Its deterministic finite inequalities are part of the proof of the separated constant.
