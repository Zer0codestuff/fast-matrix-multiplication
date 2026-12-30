# The sharp-order price of anytime expert prediction: an exact clipped-heat envelope and a discrete multi-time lower bound

**Candidate theorem.** In ordinary full-information prediction with n≥2 experts and arbitrary losses in [0,1], there is a new deterministic, horizon-free algorithm satisfying, for every loss sequence and every integer t≥1,

    R_t ≤ (d_n/2) sqrt(t),

where d_n is the unique positive solution of

    d_n I(d_n) - exp(d_n²/2) = n-1,
    I(z) = integral from 0 to z of exp(s²/2) ds.

The algorithm needs only two monotone scalar searches per round and O(n) scalar evaluations per search evaluation; no numerical precision or hardware-timing claim is made. In particular

    d_n² = 2 log n + 2 log log n + O(1).

The previous all-time large-n excess estimate in Cai et al., September 2026, was O(sqrt(log log n)) in the normalized regret constant. The above reduces it to O(log log n / sqrt(log n)); the order is optimal, not merely an upper bound.

Let V_n(T) denote the exact known-horizon minimax expected-mixture gain regret over T rounds. Define c_n=limsup_(T→∞) V_n(T)/sqrt(T). Let A_n be the optimal horizon-free uniform normalized-regret constant. We also obtain all the lower bounds below for the limit of finite-cap anytime games (algorithms may know a common upper cap but must guarantee every prefix), and for uniform asymptotic worst-case guarantees that ignore any fixed warm-up.

    (i) For every fixed finite n≥2, A_n>c_n strictly, by a positive n-dependent amount.
    (ii) As n→∞,
         c_n = (1/2) sqrt(2 log n - log log n + O(1)).
         A_n ≥ (1/2) sqrt(2 log n + log log n - O(log log log n)).
         A_n ≤ (1/2) sqrt(2 log n + 2 log log n + O(1)).

Consequently A_n-c_n=Theta(log log n/sqrt(log n)); equivalently the relative anytime price is 1+Theta(log log n/log n). Both normalized constants approach sqrt(log n/2) relatively. We do not assert the exact log-log coefficient in A_n², nor the exact minimax anytime constant for n>2. All large-n lower asymptotics here take T→∞ first at each fixed n. The upper is exact for every integer t,n. No stochastic data/model training, coupling of Gaussian processes, or GPU/LLM hardware benchmark is involved.

## 1. Primary prior art and model

Cai, Gupta, Jiang, Liaw, Mehta, Velegkas, Wang, *Prediction with Expert Advice: Anytime Regret with Many Experts Matches the Fixed-Time Constant* [arXiv:2609.27206v1](https://arxiv.org/abs/2609.27206), [direct PDF](https://arxiv.org/pdf/2609.27206), Theorem 1.1, §1.1: horizon-free guarantee (1+O(sqrt(log log n/log n))) sqrt(t log n/2) simultaneously for every t and every loss sequence; their leading asymptotic is already established and is not our novelty. They explicitly describe the fixed-horizon inherited leading lower as the only previous large-n obstruction. Our new exact bound replaces the correction by O(log log n/log n), with a matching-order lower relative to the actual fixed-horizon optimum.

Harvey, Liaw, Perkins, Randhawa, [arXiv:2002.08994](https://arxiv.org/abs/2002.08994), [published primary](https://ems.press/content/serial-article-files/28946), Theorem 2.1: exact two-expert anytime value gamma/2, gamma the first positive backward-heat Kummer root. Their scalar backward-heat potential and conjecture are credited; our n-bank envelope below is different, and does not improve the exact n=2 value. Harvey, Liaw, Portella, [JMLR 2024](https://www.jmlr.org/papers/v25/22-0803.html), Theorem 5.2: continuous independent-gain leading bound, distinct from arbitrary discrete gains and the present sharp-order price. The fixed-time/geometric balanced-adversary minimax framework is credited to Gravin–Peres–Sivan [arXiv:1409.3040](https://arxiv.org/abs/1409.3040). Recent five-expert stationary/geometric work [2609.14892](https://arxiv.org/abs/2609.14892), [2609.17986](https://arxiv.org/abs/2609.17986) has a different horizon model. The classic NormalHedge potential and one-dimensional scale search are explicitly prior: Chaudhuri–Freund–Hsu [arXiv:0903.2851v2](https://arxiv.org/abs/0903.2851), [PDF](https://arxiv.org/pdf/0903.2851), Theorem 1 and Corollary 2 provide quantile regret, with their best-expert large-t upper normalized coefficient sqrt(3(1+log n)). NormalHedge's objective is broader in quantile adaptation and no domination in those other regimes is claimed. The present clipped envelope uses two searches with the known number of experts, not NormalHedge's adaptive scale. The newer JMLR 2024 independent-gain bound has coefficient lambda(3n−1) in its unit-variance continuous model (Theorem 5.2), while Cai's 2026 Theorem 1.1 directly addresses arbitrary discrete [0,1] losses and is the equal-scope comparator. Current search on 30 December 2026 (direct arXiv/GitHub, late-2026 exact scope, all-horizon and second-order terms) found no matching all-time bound or sharp-order large-n price.

Use gains g_t=1-loss_t in [0,1]^n, let x_t=sum_(s≤t) g_s, and let the learner select a simplex vector p_t before observing g_t. The regret is max_i x_t,i − sum_(s≤t) p_s·g_s. For randomized learners, the same arguments apply to expected-mixture regret (or conditional expected actual loss). Every upper bound is deterministic and pathwise. Stopping times used in lower bounds are functions only of generated gain histories; they do not depend on learner decisions. A guarantee for every deterministic gain sequence and every prefix implies the same bound at such a random prefix by conditioning on the sequence, hence they prove lower bounds in the stated ordinary model, not an altered stochastic-stopping objective.

## 2. Exact one-dimensional supermartingale envelope

Set sigma=1/2, d>0, c=1/I(d). Write E(z)=exp(z²/2), h(z)=z I(z)-E(z), defining the integral with its usual signed sense for negative z. Then h is even, h(0)=-1, h'=I and h''=E. For t>0 and x real, set

    G(t,x) = c sigma sqrt(t) h(x/(sigma sqrt(t))).

The following integral identity is useful (ordinary improper real integral):

    G(t,x) = c sqrt(2/pi) integral_0^infty
                    [exp(-sigma² t lambda²/2) cosh(lambda x)-1] / lambda² d lambda.        (1)

Indeed the integral has second derivative in x equal to sqrt(pi/2)/(sigma sqrt(t)) exp(x²/(2sigma²t)), first derivative zero at x=0, and value at x=0 equal to -sigma sqrt(t) sqrt(pi/2), by integration by parts. These agree with h and its derivatives after rescaling. Differentiation for t>0 is justified by the quadratic exponential decay and cancellation at lambda=0.

Define G(0,0)=0, G(0,x)=+infty for x≠0; this is also the natural integral interpretation at t=0. Let xi be any mean-zero random variable supported in an interval of length at most one. Hoeffding's elementary lemma gives E exp(±lambda xi)≤exp(lambda²/8)=exp(sigma²lambda²/2). Therefore, for every finite G(t,y),

    E G(t+1,y+xi) ≤ G(t,y).                                 (2)

Use (1) pointwise in lambda and both signs in cosh. This includes t=0,y=0. All the displayed t+1 integrals are absolutely convergent uniformly for bounded xi (mean zero and bounded interval imply bounded xi); near zero the integrands are bounded, so expectation and integration interchange. This is a scalar integral identity and elementary bounded-variable inequality; no Gaussian process or coupling is used.

Clip by infimal convolution with the positive-part function:

    U(t,x) = inf_y [ G(t,y)+(x-y)_+ ].

At t=0, U(0,x)=x_+. For t>0, G'(t,y)=c I(y/(sigma sqrt t)), strictly increasing from -infinity to +infinity. The minimizing y is x clamped to [0,d sigma sqrt(t)]. Consequently

    U(t,x) =
       -c sigma sqrt(t)                                  if x≤0,
       c sigma sqrt(t) h(x/(sigma sqrt(t)))              if 0≤x≤d sigma sqrt(t),
       x-c sigma sqrt(t) E(d)                            if x≥d sigma sqrt(t).

In particular U is convex, nondecreasing, 1-Lipschitz and continuously differentiable in x for t>0. Its two linear supports imply the exact bounds

    U(t,x) ≥ -c sigma sqrt(t),
    U(t,x) ≥ x-c sigma sqrt(t) E(d).                     (3)

Crucially (2) passes to the clipped U **exactly in discrete time**. For a minimizing y in the current infimum, use y+xi as a candidate for the next one; the positive part is unchanged. Hence

    E U(t+1,x+xi) ≤ U(t,x).                              (4)

Minimizers exist also at t=0 (y=0). This infimal-convolution inheritance avoids boundary/Taylor discretization losses.

## 3. Horizon-free learner by two scalar searches

At current time t (before playing round t+1) define

    P(t,x)=min_b [ b+sum_i U(t,x_i-b) ].

The objective is convex in b, tends to +infinity in either direction for n≥2 (the left plateau gives growth as b→+infinity, slope-one right tail gives growth as b→-infinity), so a minimizer exists. At t>0 its derivative is 1−sum_i U_x(t,x_i-b); choose any b where the sum of clipped slopes is one, by monotone scalar search. At t=0, P(0,x)=max_i x_i, and for x_0=0 use b=0.

Fix a minimizing b and let s_i=x_i-b. For a in [0,1] put

    D_i(a)=U(t+1,s_i+1-a)-U(t+1,s_i-a).

Each D_i is in [0,1], continuous and nonincreasing in a by convexity. Choose a and p as follows:

* If sum_i D_i(0)≤1, use a=0, take any p≥D(0) coordinatewise with sum one (distribute the remaining nonnegative mass).
* Else if sum_i D_i(1)≥1, use a=1, take any p≤D(1) coordinatewise with sum one (for instance normalize by the sum).
* Otherwise use the intermediate value theorem to choose a with sum_i D_i(a)=1, and set p=D(a).

The two tests overlap only in the harmless equality case, where either choice is valid. In all cases p belongs to the simplex and depends only on current scores and time. No horizon is needed. A convex root search costs O(n) scalar function evaluations per iteration. The theorem describes exact real-valued mathematical decisions, not fixed-width arithmetic; arbitrarily accurate approximate searches can also be handled by summably small per-step error using the Lipschitz bounds, but are not needed for the exact statement.

To prove the one-step inequality, for any scalar gain g in [0,1] use the chord of the convex function U(t+1,·):

    U(t+1,s+g-a)
        ≤ (1-g) U(t+1,s-a)+g U(t+1,s+1-a)
        ≤ U(t,s)+(g-a) D(a).                            (5)

The last step is precisely (4) applied to Bernoulli(a)−a. This law has mean zero and supporting interval length one. Thus (5) holds deterministically for **every** g, even though we used an elementary expectation to obtain a scalar inequality. Use b+a as a candidate for the next P; summing (5),

    P(t+1,x+g) ≤ P(t,x)+a+sum_i (g_i-a) D_i(a)
               ≤ P(t,x)+p·g.                           (6)

For the interior case this is equality in the last step. At a=0 use p≥D and g_i≥0. At a=1 use p≤D, g_i−1≤0 and sum p=1. The proof does not choose a after seeing g.

Starting P(0,0)=0, (6) telescopes exactly. For every b, use the right support in (3) at one maximum score and the left support at the other n−1 scores; hence

    P(t,x) ≥ max_i x_i − sigma [E(d)+n−1]/I(d) sqrt(t).

Therefore all prefix regrets satisfy that coefficient times sqrt(t). The function [E(d)+n−1]/I(d) is minimized at the unique positive d_n satisfying h(d_n)=n−1: derivative has sign h(d)−(n−1), and h'=I>0 for d>0 with h(0)=-1 and h→∞. At that root the coefficient is sigma d_n=d_n/2 exactly.

For completeness the expansion I(z)=E(z)/z [1+1/z²+O(1/z⁴)] as z→∞ follows by two integrations by parts on [1,z], with the remaining integral bounded by splitting at z/2 and comparing exp(s²/2) to E(z)exp(-z(z-s)/2). Thus h(z)=E(z)/z² [1+O(1/z²)]. Setting h(d_n)=n−1 gives d_n²=2 log n+2 log log n+O(1).

## 4. Exact known-horizon dual and its large-n second-order value

For a fixed remaining horizon r and scores x, let v_r(x) be the value of the game with terminal reward max score and subtracting future learner gains. Its exact recursion is

    v_0(x)=max_i x_i,
    v_r(x)=min_(p simplex) max_(g in [0,1]^n) [v_(r-1)(x+g)-p·g].

Inductively v_r is translation equivariant along all-ones, monotone coordinatewise and convex. For convexity use joint convexity in x,p of the maximum, and partial minimization over the common convex simplex; monotonicity and equivariance follow directly. The maximization of a convex function of g on a cube attains its maximum at a vertex. Finite minimax therefore expresses v_r as

    max_(law mu on binary gain vectors) { E_mu v_(r-1)(x+g) − max_i E_mu g_i }.

This max can be restricted to balanced laws (all coordinate means equal). If a=max_i E g_i, monotonically raise the lower-mean coordinates by flipping zeros independently with the required probability (a−E g_i)/(1−E g_i) when E g_i<1. The new means all equal a, each binary vector only increases, so the objective cannot decrease. Under balanced laws the displayed objective is linear in mu, since the common mean is linear. An optimum is attained at one of the finitely many extreme points of that fixed balanced probability polytope, independent of r,x. Choosing such an optimum depending only on cumulative scores and time realizes the dual value. In particular for every learner this adversary has expected regret exactly V_n(T)=v_T(0).

For any balanced adaptive binary adversary write a_t for the conditional common mean and M_i(t)=sum_(s≤t)(g_s,i−a_s). For every bounded gain-dependent stopping time tau, expected regret equals E max_i M_i(tau), by bounded optional summation of the centered learner gains. This also follows directly by summing the conditional mean-zero terms multiplied by 1[tau≥s] measurable before round s.

Each scalar coordinate M_i has conditionally mean-zero increments bounded by one and conditional variance a_t(1−a_t)≤1/4. We need the following asymptotic convex-call inequality, uniformly over such adapted increment laws for fixed b:

    limsup_(T→∞) E[(M_i(T)/sqrt(T)-b)_+]
                           ≤ E[(Z/2-b)_+],               (7)

where Z is a standard normal scalar in an ordinary analytic limit, not a process coupling. Here is a purely discrete proof. Smooth the convex hinge f by convolving with a fixed symmetric nonnegative smooth probability density supported in [-eta,eta]; the smooth convex f_eta dominates f and is at most f+eta, with bounded third derivative. For j=0,...,T let F_j(x) be E f_eta(x+sum of T-j fresh independent signs divided by 2sqrt(T)). These are convex with uniformly bounded third derivative, and F_(j-1)(x) is the fair average of F_j at x±1/(2sqrt(T)). Taylor expansion with bounded third derivative and the actual conditional variance bound gives

    E[F_j(x+(g_j,i-a_j)/sqrt(T)) | history]
                          ≤ F_(j-1)(x)+O_eta(T^-3/2).

The centered linear terms vanish; convexity makes the second-derivative comparison valid. Sum conditional increments to get the upper bound F_0(0)+O_eta(T^-1/2). The simple fair-sign central limit theorem and uniform bounded second moments give convergence of its hinge expectations. Let eta→0 after T→∞, giving (7). No covariance comparison across experts or Gaussian coupling is invoked.

Since max_i M_i/√T≤b+sum_i(M_i/√T-b)_+, (7) applied to the optimum balanced adversary gives c_n≤b+n E[(Z/2-b)_+]. For n sufficiently large take z_n>0 with n barPhi(z_n)=1, and b=z_n/2. Here phi,barPhi denote standard normal density and upper tail. Integration gives upper bound c_n≤n phi(z_n)/2. Conversely independent fair binary gains for every expert and round are balanced, and their standardized sign sums converge independently to scalar standard normal limits. Uniform integrability follows from the second moments at fixed n. Thus liminf_T V_n(T)/sqrt T≥(1/2)E max of n independent standard normal variables.

The elementary Mills estimates phi(z)z/(z²+1)≤barPhi(z)≤phi(z)/z for z>0 (integration by parts) imply z_n²=2 log n−log log n+O(1) and n phi(z_n)≤z_n+1/z_n. For the lower expectation, let Zmax have the independent-max distribution. For 0≤s≤z_n/2, the hazard phi(t)/barPhi(t)≥t implies barPhi(z_n-s)/barPhi(z_n)≥exp(z_n s/2). Hence Pr(Zmax≤z_n-s)≤exp(-exp(z_n s/2)), whose integral over this interval is O(1/z_n). For z_n/2≤s≤z_n use the probability bound at z_n/2; for s≥z_n use Pr(Zmax≤−x)=barPhi(x)^n≤2^(-(n-1))barPhi(x), x=s-z_n. The remaining integrals are negligible. Therefore E Zmax≥z_n−O(1/z_n). These prove the fixed-horizon second-order formula stated in the theorem, with the same expansion for liminf and limsup.

## 5. Many-expert anytime lower via an elementary discrete multi-time test

Let L=log n and, for large n, take

    u² = 2L+log L−4 log log L,     M=floor(u²).

Use only independent fair binary gains, one independent sign per expert per round. Let S_i(t) be the cumulative signs (so centered M_i(t)=S_i(t)/2). For each fixed n take T large. Consider the M+1 integer times t_j=T+floor(j T/M), j=0,...,M; these lie in [T,2T]. For one walk S define X_j=S(t_j)/sqrt(t_j) and crossing count Ncross=sum_j 1[X_j≥u]. We show

    Pr(Ncross>0) ≥ c (M+1) barPhi(u)                     (8)

for all sufficiently large T at fixed n, with an absolute c>0.

Here are just scalar central-limit estimates for independent sign sums; no process coupling. At every grid point, Pr(X_j≥u) tends to barPhi(u). For i<j, if both exceed u then X_i+X_j≥2u. The sum is a weighted sum of independent literal signs, with maximal coefficient O(T^-1/2), and variance tending to 2(1+rho), where rho=sqrt((1+i/M)/(1+j/M)). Its scalar standardized normal limit follows directly by expanding the characteristic function product of cosines (maximal coefficient tends to zero, total squared coefficients has the stated limit), or by the scalar triangular-array CLT. Thus the limsup joint-crossing probability is at most barPhi(u sqrt(2/(1+rho))). Since 1-rho≥(j-i)/(4M), we have

    u²(2/(1+rho)−1) ≥ (j-i)/8.
    barPhi(u sqrt(2/(1+rho)))/barPhi(u) ≤ 2 exp(-(j-i)/16),

using Mills bounds and u≥1. Summing this geometric bound over pairs shows limsup E Ncross²≤C(M+1)barPhi(u), while E Ncross tends to (M+1)barPhi(u). The second moment inequality gives (8) after T is sufficiently large, with universal c.

Independence of the n literal sign walks implies probability of no crossing on the whole grid at most exp(-c n(M+1)barPhi(u)). Mills estimates and the choice of u yield n(M+1)barPhi(u)≥c' (log L)². Thus the failure probability eta_n≤exp(-c''(log L)²), smaller than any fixed power of 1/L for sufficiently large n.

Stop at the earliest grid time where any walk crosses, or at 2T if none does. This is a bounded stopping time determined only by gains. On crossing, max_i M_i(tau)≥u sqrt(tau)/2. On failure it is at least S_1(2T)/2; its possibly negative contribution is bounded below by minus sqrt(2T eta_n)/2 by Cauchy–Schwarz. Also sqrt T≤sqrt(tau)≤sqrt(2T). Therefore for every learner, the ratio of expected regret at tau to E sqrt(tau) is at least

    u/2 − O(u eta_n+sqrt(eta_n)) = u/2 − o(1/sqrt L).

If a learner's normalized regret at every grid prefix on every deterministic sequence were less than this expression, conditioning on the realized stopped sequence and averaging would contradict it. Thus this is a lower bound for the actual anytime guarantee, even for an algorithm knowing the cap 2T. The same argument for arbitrarily large T gives the lower after any fixed warm-up. Combine with §§3–4 to get the full sharp **order** of the large-n anytime surplus; the exact subleading coefficient stays between the specified bounds.

## 6. Strict price for EVERY fixed finite n

The large-n second-order result does not by itself prove a strict gap for each small n. For this we use the exact finite extreme-law dual from §4 and a uniform small-ball lemma for its adaptive score process. This part is independent of §5.

### 6.1 Uniform small-ball lemma for finitely many centered finite laws

For any finite collection of finite-support iid centered vector laws in fixed dimension n, and any epsilon>0, suppose an adaptive process at each round chooses a law from the collection based on its past and takes one fresh sample. There exists eta>0 and T0 such that for every T≥T0 and every such policy, the probability of the sum at T having all coordinates in [-epsilon sqrt T,epsilon sqrt T] is at least eta.

To see this, implement choices by independently pre-generating length-T iid tapes, one for each law, and consuming the next unused increment from the selected tape. This is exactly the original conditional law, even with adaptive choices. For L0 tapes it suffices that every prefix of every tape has coordinate magnitudes at most a sqrt T for a=epsilon/L0. Then any adaptive interleaving's sum is in the required cube. Independence reduces the task to showing positive (uniform in sufficiently large T) probability of a path remaining in an a sqrt T box for one fixed iid finite law. Here is an elementary proof avoiding any stochastic-process coupling.

Partition the tape into a large but fixed number K of consecutive blocks of lengths floor(T/K) or ceil(T/K). For one block of length l, require its endpoint in the cube of radius a sqrt T/(4K) and its maximal excursion from its start at most a sqrt T/2. Since the law has finitely many support points v_j (bounded) with probabilities pi_j>0 and sum pi_j v_j=0, there is a polynomial-in-K probability lower bound for the endpoint condition, uniformly as T→∞ with K fixed. Specifically, choose every type count except the last in a small interval around l pi_j of width proportional to a sqrt T/K, so the last determined count also differs by at most a fixed multiple of this width. Choose the constant small enough (depending only on the finite support size and magnitudes) to give endpoint radius a sqrt T/(4K). For fixed K and sufficiently large l, these intervals contain Omega((a sqrt(l/K))^(r-1)) distinct integer types (r the support size), all nonnegative. By the elementary factorial Stirling bounds, each type within O(a sqrt(l/K)) of its mean has multinomial probability at least c l^(-(r-1)/2), uniformly for K large enough (constants can depend on the law and a). This follows by cancellation of the linear log terms at the mean and second-order O(1/K) relative-entropy exponent. Thus the total endpoint probability is at least c_a K^(-(r-1)/2). If r=1 the centered law is zero and the claim is immediate.

The probability that the maximal excursion of one block exceeds a sqrt T/2 in any coordinate is at most 2n exp(-c_a' K): use elementary bounded-increment exponential martingale/Hoeffding maximal inequality for each coordinate, then a union bound, since l≤2T/K. Choose fixed K sufficiently large to make this exponential smaller than half the polynomial endpoint probability. Each block then satisfies both conditions with positive probability independent of sufficiently large T. All K block events are independent, and together ensure the whole tape remains inside radius a sqrt T (the sum of previous endpoints is bounded by a sqrt T/4, and the current excursion by a sqrt T/2). This proves the claimed positive probability for one tape; multiplying for finitely many independently generated tapes proves the lemma.

### 6.2 Turn a near-tied optimal endpoint into higher normalized regret

For each T use a fixed-horizon optimal balanced adversary from §4, choosing extreme laws based only on score histories. The centered increments g-a are mean-zero finite laws, finitely many (extreme balanced polytope) for this fixed n. By the small-ball lemma, for any fixed epsilon>0 the event B={all |M_i(T)|≤epsilon sqrt T} has probability p_T≥eta(n,epsilon)>0 for all sufficiently large T. Unconditionally E max M(T)=V_n(T).

On B only, extend by h=floor(delta T) rounds using independent fair complementary binary gain vectors e_1 and 1-e_1 (the vector with all ones except expert 1). Stop at T outside B, and at T+h on B. In the extension the first-minus-second difference increases by an independent simple sign sum S_h; each centered score increment has expectation zero. On B, conditional expected maximum of these two final scores is at least their initial average plus E|S_h|/2, since S_h is symmetric and the expectation of the absolute value cannot be decreased by a deterministic shift from symmetry. Subtracting the current maximum gives conditional expected improvement at least E|S_h|/2−2epsilon sqrt T. The elementary moment calculation E S_h²=h and E S_h⁴=3h²−2h, with Hölder, gives E|S_h|≥sqrt(h/3).

Write B_n=sqrt(log n/2), a uniform bound on V_n(T)/sqrt T (classical fixed-time exponential weights, or the balanced martingale mgf and log-sum-exp). Choose delta in (0,1) sufficiently small depending only on n so that sqrt(delta/6)/4>B_n delta/2; then choose epsilon>0 so small that epsilon≤sqrt(delta/6)/8. For T large, h≥delta T/2 and conditional expected improvement is at least beta sqrt T with beta=sqrt(delta/6)/4. Now expected regret at the chosen prefix tau equals E max M(tau), by bounded optional summation as in §4. Consequently

    E R_tau / E sqrt(tau)
       ≥ [V_n(T)/sqrt T+p_T beta] /
           [1+p_T(sqrt(1+h/T)−1)]
       ≥ V_n(T)/sqrt T + eta(n,epsilon)
                        [beta−B_n delta/2]/sqrt(1+delta).

The added quantity is strictly positive and independent of large T or the learner. A uniform bound at every deterministic prefix necessarily bounds this ratio, by the conditioning argument in §1. Taking the limsup of V_n(T)/sqrt T proves strict price for every fixed n. The lower applies to the two possible large prefix horizons T,T+h even when a learner is told their common maximum; it does not claim a single infinite adversarial path simultaneously realizes the limsup.

## 7. Exact reproduction and limitations

Companion standard-library Python controls certify scalar exponential/integral series and root brackets with rational intervals; actual clipped envelope, Bernoulli chord, two scalar decisions, simplex and one-step inequalities on literal discrete gain histories; finite balanced-polytope recursion and centering, exact binomial grid crossing first/second moments, and actual finite-tape sum and stopped-prefix identities. Interval inequalities with stated explicit tolerance are finite evidence, not the proof; the exact real inequalities are established analytically above. No normal-process simulation, Gaussian coupling, numerical training, or measured hardware claim. The proof's asymptotic constants and order statements are not inferred from any finite test. See SHA256SUMS and replay.sh.
