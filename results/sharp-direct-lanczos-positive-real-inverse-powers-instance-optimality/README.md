# Sharp direct Lanczos instance optimality for all higher real inverse powers

December 28, 2026. **Theorem (full order/condition/iteration law).** For q>=1 REAL, a positive definite real symmetric or complex Hermitian A, and b nonzero, consider the ordinary exact arithmetic m-dimensional Lanczos approximation L_m=Q_m (Q_m* A Q_m)^(-q) Q_m*b to A^(-q)b. Compare it to the best Euclidean approximation from the SAME Krylov space K_m(A,b), without loss of iterations even if m<q. Define C_(m,q)(K) as the supremal error ratio over all finite A,b with condition number <=K, taking the ratio to be 1 in exact invariant cases. For m>=1, K>=1, set a=K-1, r=q-1, and give U in [0,1] the probability density proportional to

    (1-u)^(m-1) (1+a u)^r.

Define

    L(u)=K u/(1+a u),    X=a(1+r E L(U)).

Then with absolute constants uniformly in m,q,K,

    1+ X²/[4096(1+X)] <= C_(m,q)(K)² <= 1+2 X²/(1+X),              (1)
    C_(m,q)(K)² <= 1+X <= 1+q(K-1) <= qK.

The lower supremum is already approached by genuine real diagonal matrices of dimension m+1, with exact condition K. This resolves the empirical sqrt(q K) gap for the standard Lanczos-FA method in the direct same-iteration sense, extends it to every real q>=1, and sharply describes the full joint transition including K near 1. In particular at m=1, E L>=1/2, so the worst over all m at K>=2 is Theta(sqrt(q K)); for m<=K the same holds with an absolute constant (un-tilted Beta event U>=1/(2m) has probability >=1/2 and L>=1/3, and the tilt favors large U). For fixed q,K as m->infty, E L->0 and X->K-1. Thus the dependence on q genuinely changes with m; replacing it everywhere by qK is not sharp. The scalar incomplete-Beta integral is explicit and valid across every intermediate regime. K=1 exact.

**Direct priority gate December 28 2026.** [Amsel–Chen–Greenbaum–Cameron Musco–Christopher Musco, NeurIPS 2024](https://proceedings.neurips.cc/paper_files/paper/2024/file/fcc3dc27672a12510babe448d665e152-Paper-Conference.pdf), Theorem 4, Section 4.1 and Figure 3 gives an integer inverse-power example and the prior bound q K^q, with a lost q-1 degrees in the reference approximation. Their experiments maximize over iterations on a tightly clustered spectrum and find the scale sqrt(q K); they explicitly conjecture a substantially tighter upper. [Musco's direct slides](https://www.chrismusco.com/talks/lanczos_optimality.pdf), pp.70–71 explicitly pose tightening this gap. [Schweitzer 2503.04427](https://arxiv.org/abs/2503.04427) and [Chen–Persson 2608.07160v1](https://arxiv.org/pdf/2608.07160v1), Theorems 1/2/5, cover Stieltjes and f/z Stieltjes, including q=1 and fractional 0<q<1, but not higher inverse powers. For q=1 the exact sharp Kantorovich ratio (sqrt(K)+1/sqrt(K))/2 is already known and credited; no novelty for that special case. For q>1 the present theorem is an asymptotically sharp direct joint law, including noninteger q, not a claim for arbitrary rational functions with arbitrary poles. The orthogonal polynomial and weighted projection argument, classical Hermite–Genocchi divided differences, and the spectral extreme-bank reduction developed in the [independently audited direct exponential theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/672d10482c79a6ad6eb59af0200379da0a852f24/results/sharp-direct-lanczos-exponential-instance-optimality) are credited. New mechanism is the reciprocal-simplex identity plus sharp conditional monotonicity and the matching physical clustered input. Direct arXiv/GitHub/2025–26 searches before and after the proof found no equal-scope higher-power result. Bounded gate, not exhaustive precedence guarantee. This analyzes an existing exact Lanczos action, not an inverse-solving algorithm, matrix inverse computation, roundoff theorem, or MM exponent advance.

## 1. Literal fixed-Ritz spectral reduction (self-contained)

Scale A to have positive spectral interval inside [1,K]; the scalar change cancels in the ratio. Normalize b and write its positive spectral weights w_i on distinct x_i. If there are <=m such labels, the method is exact. Otherwise pi(z)=det(zI-T_m) is the degree-m monic orthogonal polynomial for w, and L_m=p(A)b where p degree<m interpolates f(z)=z^(-q) at its simple Ritz roots theta_j. Keep pi fixed. The compact polytope of weights satisfying sum w'=1 and sum_i w'_i pi(x_i)x_i^j=0 for j=0,...,m-1 has extremes with <=m+1 nonzero entries (otherwise nullspace weight perturbation). If an extreme has a root of pi as a support node it is that single root atom, since the atom itself satisfies every constraint. Otherwise Vandermonde annihilation requires exactly m+1 nodes, which still have actual monic orthogonal polynomial pi and same interpolant p. Numerator squared N(w)=sum w|f-p|² is linear, best degree<m error squared E(w) is concave as an infimum of linear forms. Thus an upper ratio on the extremes transfers to every original input, in the same norm and same degree, since zero-root atoms give N=E=0.

For an extreme bank x_0<...<x_m let P(z)=prod_i(z-x_i). By orthogonality the vector w_i pi(x_i) is proportional to 1/P'(x_i), the 1D nullspace of lower-degree Vandermonde rows. Consequently the normalized residual probability weights are

    R_i=w_i pi(x_i)^2/sum_j w_j pi(x_j)^2=pi(x_i)/P'(x_i)>0.

The sum is 1 by the leading coefficient identity. Sign alternation implies x_(j-1)<theta_j<x_j. Conversely any strictly positive probability R_i gives pi(z)=sum_i R_i P(z)/(z-x_i), and weights proportional to R_i/pi(x_i)^2 give actual orthogonality (and real diagonal A with actual start b_i=sqrt(w_i)).

Write D(y_0,...,y_m)=(-1)^m f[y_0,...,y_m]>0, the positive sign-adjusted divided difference; repeated nodes use continuity. Then f(x)-p(x)=(-1)^m pi(x)s(x), s(x)=D(x,theta_1,...,theta_m). The ordinary Euclidean orthogonal complement to degree<m in the bank is the line pi, so EXACTLY

    N/E = (sum_i R_i s(x_i)^2)/(sum_i R_i s(x_i))²,
    sum_i R_i s(x_i)=D(x_0,...,x_m).                              (2)

The mean identity is the top divided difference of f-p using R_i=pi(x_i)/P'(x_i). It is crucial that these are actual residual probabilities from the input, rather than fictitious free Ritz nodes.

## 2. Reciprocal simplex, and the extremal replacement ratio

Classical Hermite–Genocchi with V uniform on the m-simplex gives, with rising factorial (q)_m,

    D(y_0,...,y_m) = (q)_m/m! E[(sum_i y_i V_i)^(-q-m)].

In particular it decreases in every node. The exact reciprocal-simplex change V_i=(W_i/y_i)/S, S=sum_j W_j/y_j, with W uniform on the same simplex, gives

    D(y_0,...,y_m) = (q)_m/m! (prod_i 1/y_i) E[S^(q-1)].           (3)

For clarity the Jacobian on the m independent coordinates is (prod_i 1/y_i)/S^(m+1): write c_i=1/y_i, W_0=1-sum_{i>=1} W_i, S=c_0+sum_{i>=1}(c_i-c_0)W_i. The derivative of V_i=c_i W_i/S (i>=1) has determinant prod_{i>=1}c_i/S^m times 1-sum_{i>=1}(c_i-c_0)W_i/S=c_0/S by the rank-one determinant lemma. Also sum y_i V_i=1/S. This proves (3) for arbitrary real q>=1, not just integer powers.

By interlacing,

    max_i s(x_i)/D(x_0,...,x_m)
        <= D(x_0,x_0,x_1,...,x_(m-1))/D(x_0,x_m,x_1,...,x_(m-1)).

Normalize reciprocal nodes by 1/x_m; the two denominator extreme reciprocals are 1 and K'=x_m/x_0<=K, and the intermediate reciprocals lie in [1,K']. The product factor in (3) contributes exactly K'. Below write K for K' during the extremization and a=K-1. The remaining ratio of simplex expectations replacing one extreme 1 by K is maximized when ALL intermediate reciprocals are 1. Here is the full monotonic comparison, rather than an assumption that all nodes can be coalesced.

For m>=2 group the two extreme simplex masses into T, condition on T, and write Z in [1,K] for the independent normalized intermediate reciprocal average. Conditional on T, the two relative extreme masses are uniform, so the ratio of expectations in question is

    E[((1-T)Z+KT)^r] / E[((1-T)Z+WT)^r],

where W independent uniform on [1,K] (W=1 when K=1). Let D_Z(t)=E_W[((1-t)Z+tW)^r]. The pointwise ratio ((1-t)Z+Kt)^r/D_Z(t) decreases in Z and increases in t: its reciprocal is the average of ((1-t)Z+tW)^r/((1-t)Z+tK)^r, with the underlying linear ratio increasing in Z and decreasing in t (W<=K). It is therefore bounded above by the increasing function R(t)=((1-t)+Kt)^r/D_1(t).

Also D_Z(t)/D_1(t) is a nonincreasing function of t. Indeed with h=t/(1-t), let I(Z,h)=E_W(Z+hW)^r. The derivative of log I with respect to h is r times the expectation of W/(Z+hW) under density proportional to (Z+hW)^r. Compared to Z=1 this density has decreasing likelihood factor ((Z+hW)/(1+hW))^r in W. Since W/(Z+hW) is increasing in W and <=W/(1+hW), its expectation is no greater than the Z=1 value (use nonpositive covariance with a decreasing scalar). Thus derivative of log(I(Z,h)/I(1,h)) <=0. Endpoints follow by continuity, and r=0 is constant. Averaging this decreasing ratio over independent Z preserves monotonicity. The denominator probability of T therefore differs from the all-intermediate-1 denominator by a nonincreasing tilt. The expectation of increasing R(t) is no larger under that tilt. This proves the claimed extremization, including arbitrary real r>=0.

In the maximizing confluent banks the numerator two high reciprocals have merged total U'~Beta(2,m-1), denominator one high reciprocal U~Beta(1,m). Their normalized expectation ratio of (1+a u)^r equals

    (m-1) E_tilt[U/(1-U)] = 1+r a E_tilt[U/(1+a U)],

by integrating the derivative of u(1-u)^(m-1)(1+a u)^r, with zero endpoint boundary. For m=1 use the direct numerator K^r and denominator integral int_0^1 (1+a u)^r du; integrating the derivative of u(1+a u)^r gives the same identity with its endpoint K^r. Hence the product-inclusive replacement ratio is at most

    K(1+r a E[U/(1+a U)]) = 1+a(1+r E L(U)) = 1+X.               (4)

When K increases, the tilted density has increasing likelihood ratio in u, and L(u)=Ku/(1+(K-1)u) increases pointwise; thus X is increasing and the bound at actual K' transfers to supplied K. Equation (2), E_R s²<=max(s) E_R s, and Section 1 transfer prove C²<=1+X.

A second bound is essential when X is small. For fixed theta_j in [1,K], apply (3) to the ratio s(1)/s(K). Its product factor is K. In the remaining simplex let u be the first reciprocal's weight (Beta(1,m)) and Z>=1 the other normalized reciprocal average (after the same reciprocal scaling). The denominator factor ((1-u)Z+u)^r is nonincreasing in u, and the numerator-to-denominator pointwise factor is <=(1+a u)^r. Consequently

    s(1)/s(K) <= K E_Beta[(1+a U)^r].

The log of the tilted normalizer as a function of r has derivative E_r log(1+a U) increasing in r (variance). Therefore its value at r>=0, starting at log 1=0, is <=r E_r log(1+a U)<=r E_r[a K U/(1+a U)]=X-a. Since log K<=a, log(s(1)/s(K))<=X. Kantorovich's elementary expectation estimate E_R s²/(E_R s)²<=(M+l)^2/(4Ml) for l<=s<=M follows by averaging (M-s)(s-l)>=0 and optimizing the mean. Thus excess <=sinh²(X/2)<=X²/2 when X<=1. Combine with (4) for X>=1 to obtain the upper in (1). All bounds transfer by the exact polytope argument, no changed Lanczos method.

## 3. Sharp lower uniformly in all order, condition and iteration parameters

Fix K>1, q>=1 and m. Let x_0=1, x_1<...<x_m=K all tending to K, with m=1 simply endpoints. Choose R_0=alpha in (0,1), and the other R_i fixed positive summing to 1-alpha. Use the converse construction in Section 1. The actual pi(z) tends to (z-K)^(m-1)(z-c), where c=1+alpha(K-1)=1+alpha a. Thus actual Ritz roots tend to c,K,...,K, and the limiting denominator mean is D0=D(1,K,...,K)>0. Continuity of divided differences (3) handles coincident limiting nodes. Put zeta=1-1/c=alpha a/(1+alpha a). The ratio of the limiting high-node s(K) to D0, from (3), is exactly

    h = D(c,K,...,K)/D0 = (1-zeta) E[(1-zeta L(U))^r],             (5)

under the tilted Beta(1,m) law of the theorem. Indeed the changed reciprocal at the first node is K/c instead of K, the other reciprocal nodes are 1, and (1+(K/c-1)u)/(1+a u)=1-zeta K u/(1+a u). The product factor contributes 1/c. Formula (2), using the two limiting residual groups, then gives the exact excess

    lim(N/E-1)=((1-alpha)/alpha)(1-h)^2.                           (6)

Every finite stage is a noninvariant actual real diagonal Krylov input with exact condition K; only the limit of their ratios is taken. In particular there is no reliance on a singular coalesced limiting bank.

Take alpha=min(1/2,1/X), so alpha X<=1, alpha>=1/(2+X), alpha a<=1 and zeta>=alpha a/2. The tilted U density is log-concave since m-1 and r are nonnegative. For any positive log-concave density, the hazard increases because survival/density is the integral of a decreasing-in-t likelihood ratio density(t+v)/density(t); hence survival S is log-concave and S(t+s)<=S(t)S(s) (S(0)=1). Integrating gives its second moment <=2(mean)^2. The survival of L(U) is also log-concave: the inverse L^-1 is convex increasing, so composing the concave decreasing log survival of U with this convex map is concave. The SAME survival integration therefore gives E L(U)^2<=2(E L(U))^2.

For Y=r zeta L, E Y<=1, use 1-e^-Y>=Y/(1+Y) and Cauchy–Schwarz:

    E[Y/(1+Y)] >= (E Y)^2 / (E Y + E Y²) >= E Y/3.

This includes r=0 by continuity and uses no pointwise upper bound on Y. Substituting in (5) gives 1-h>=zeta+(1-zeta) r zeta E L/3 >= zeta (1+r E L)/6 >= alpha X/12. Equation (6) gives excess >=alpha(1-alpha)X²/144 >=X²/[576(1+X)], in particular the stated 4096. All constants absolute. No numerical experiment drives the lower.

Finally the un-tilted Beta(1,m) expectation of U is 1/(m+1) and U<=L(U)<=1. The tilt is increasing in u, proving the claimed m=1 and m<=K regimes. For fixed q,K and m->infty the tilt is bounded by the fixed K^r and ordinary Beta mass concentrates at zero, so E L tends to zero. This completes the joint law.

## Exact support and limitations

The verifier checks direct rational reciprocal-simplex Jacobians, actual finite orthogonal polynomials and Ritz-based rational-function remainders for integer q, actual half-integer-power physical diagonal banks with perfect-square spectral labels and Ritz nodes, literal divided-difference mean and residual-ratio identities, exact Beta normalizer coefficients and conditional monotonicity cells, and exact rational/enclosed half-integer tilted integrals and confluent ratio guards. The analytic proof covers every real q>=1 and all dimensions, not only the checked rational cases. No finite precision solver or matrix inverse implementation is asserted.
