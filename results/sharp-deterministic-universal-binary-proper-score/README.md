# Sharp deterministic price of not knowing a binary proper score

30 December 2026. Standalone mathematical result. No stochastic forecasting implementation, empirical benchmark, or claim about the randomized minimax price.

The player announces one scalar probability before each binary outcome. The scoring rule is not supplied to the player. Compare worst-case regret under each score with the optimal regret of a player who knows that same score. Both players are deterministic.

**The price is Theta(sqrt(T)), even if the unknown score is bounded, continuous, and strictly proper.** The upper bound holds for every finite continuous convex negative Bayes risk, allowing arbitrary interior supporting slopes and even unbounded outcome losses near the endpoints. A single horizon-free rule attains the upper bound. The lower bound has a stronger quantifier: for every family of deterministic loss-independent policies and every nondecreasing function g(T) tending to infinity, one fixed bounded continuous strictly proper binary score forces competitive ratio at least c sqrt(T)/g(T) at every sufficiently large horizon. Its negative Bayes risk is C^1 and smooth off one interior point.

## 1. Game and prior art

Let F:[0,1] -> R be continuous and convex. At interior p choose any supporting slope s(p) in the subdifferential of F. The proper loss for outcome y in {0,1} is

    ell_F(p,y) = -F(p) + s(p)(p-y).

At the endpoints we require the corresponding proper-score convention, with finite Bayes risk -F and possibly infinite mismatched-outcome loss. Our upper-bound player reports only interior probabilities. Equivalently, one can take the infimum over interior constant reports for the comparator; continuity yields the same value. On a length-T outcome word, its empirical average q has optimal constant loss -T F(q). This follows from the supporting-line inequality. Define

    R_F(A,T) = sup_word [sum_t ell_F(p_t,y_t) + T F(q)],
    V_F(T)   = inf_{A knowing F and its score} R_F(A,T),

where the infimum is over deterministic policies. The ratio guarantee is written as an inequality R_F(A,T) <= r V_F(T), including affine F of zero value. A deterministic policy may depend on the horizon but not on F. An adversarially generated word for a specified deterministic policy is also a fixed word once that policy is fixed. Adding an affine function to F changes both player and comparator losses by the same outcome-dependent constants, leaving regret unchanged.

The question of a common loss-independent strategy attaining each proper loss's own minimax rate is explicit in Frongillo, Luo, Mehta and Schneider, *Near-Optimal Regret in U-Calibration for Every Proper Loss*, arXiv:2612.25866v1 (16 Dec), Theorems 1.1, 1.2 and 1.8 and the discussion immediately following Theorem 1.9. Their randomized Laplace-Dirichlet strategy has ratio O(K log T), permitting arbitrary continuous convex F; Appendix E.6 gives a real logarithmic gap between fixed-iid and minimax risk. Dewasurendra, *The Price of Forecasting Without Knowing the Loss*, 22 Dec 2026, Corollary 2 gives randomized O(1+log(1+log T)) for every bounded binary proper score and exhibits one fixed score with a log-log separation for the particular Laplace-Dirichlet strategy. Those results allow randomized reports. The latter paper's Section 6 uses a curvature-measure representation and local Bernstein-gap bounds; this standard representation and the fixed-iid lower are also used here. The new result is the sharp price with both policies deterministic, the relative-motion bound for the deterministic smoothed empirical mean across all convex F, and the fixed-score lower valid for arbitrary loss-independent deterministic policies at every sufficiently large horizon. It does not improve the prior randomized upper bounds or settle their open constant-competitiveness question.

Direct sources checked on 30 Dec 2026:
- https://arxiv.org/html/2612.25866v1 (Frongillo et al., §§1,2,E.6).
- https://mltheory.dev/p/the-price-of-forecasting-without-knowing-the-loss.pdf (Dewasurendra, 22 Dec, §§2,6 and Corollary 2; https://doi.org/10.5281/zenodo.25622422).
- https://arxiv.org/abs/2608.06656 (Dewasurendra, Dirichlet follow-the-leader).
- https://proceedings.neurips.cc/paper_files/paper/2024/hash/0e4d695de4c606494ba9b0f3dac3b57a-Abstract-Conference.html (Luo et al., worst-family additive regret and Lipschitz subclasses).
- https://learningtheory.org/colt2023/abstracts.html (Kleinberg et al., U-calibration). These study a different additive or randomized guarantee. The deterministic threshold obstruction alone is elementary and closely related to classical impossibility arguments; the claims here concern the complete *multiplicative* frontier and one fixed C^1 strictly proper score. No equal-scope deterministic theorem was found in the direct December sources or targeted arXiv/GitHub searches.

## 2. Bernstein gap and local curvature

Write

    B_T F(x) = E F(J/T), J ~ Bin(T,x),
    L = L_F(T) = T sup_x (B_T F(x)-F(x)).

As in Frongillo et al. Theorem 1.8, V_F(T) >= L. Indeed the expected loss of each report conditional on its history is at least -F(x) when the outcome has independent mean x. The expected comparator loss is -T B_T F(x). Averaging implies existence of a word with the asserted regret. This is a finite binomial mathematical lower bound, not a sampling procedure.

Subtract a supporting affine function at 1/2 so that F(1/2)=0 and F>=0. Let mu be the nonnegative distributional second derivative of F on (0,1). It is locally finite. The convex hinge H_a(z)=(z-a)_+ has Bernstein kernel

    K_T(x,a) = E H_a(J/T)-H_a(x) >= 0.

The representation of a convex function as an affine function plus integrated hinges gives

    B_T F(x)-F(x) = integral K_T(x,a) mu(da).                   (1)

This holds also when total curvature is infinite. For completeness, subtract from each hinge its supporting affine function at 1/2, using at a=1/2 the split slope that agrees with the chosen normalizing slope. The resulting hinges are nonnegative. Integration gives F at every interior argument, then at 0 and 1 by the finite continuous endpoint limits (monotone convergence on each side). Since these integrals are finite, subtracting the two finite integrals in the Jensen gap gives (1). The arbitrary slope split cancels from each kernel.

For T>=2 and x in [1/(T+2),1-1/(T+2)], put v=x(1-x), sigma=sqrt(v/T). Then Tv >= 3/8. The binomial centered fourth moment for Z=J/T-x is at most 3 sigma^4 + sigma^2/T^2, hence at most 6 sigma^4. Interpolation between the first, second and fourth absolute moments gives

    E|Z| >= (E Z^2)^(3/2)/(E Z^4)^(1/2) >= sigma/3.

At a=x the kernel is E|Z|/2. For a>=x it is E(J/T-a)_+, and for a<=x it is E(a-J/T)_+. Both formulas show that moving a away from x by distance h decreases the kernel by at most h. Consequently

    |a-x| <= sigma/12  implies  K_T(x,a) >= sigma/12,
    mu([x-sigma/12,x+sigma/12] intersect (0,1))
           <= 12 L/(T sigma).                                  (2)

Closed intervals matter if mu has atoms.

## 3. Horizon-free deterministic upper bound

Before outcome t+1, t=0,...,T-1, let k_t count previous ones. Report

    p_t=(k_t+1)/(t+2).

Let p'=p_{t+1}, w=|p'-p_t|=|y-p_t|/(t+3), and sigma=sqrt(p_t(1-p_t)/T). The two endpoints have distance at least 1/(T+2) from the boundary. On the closed interval I between them, z(1-z) >= p_t(1-p_t)/2: a success increases p_t by a factor at most two and reduces 1-p_t by a factor at least 2/3, and a failure gives the reflected relation. Divide I into at most 1+24 w/sigma closed pieces of length at most sigma/24. For a center x in each piece, sigma(x)>=sigma/2, so (2) covers the whole piece. Therefore

    mu(I) <= (24 L/(T sigma))(1+24 w/sigma).                    (3)

For any selected supporting slope s(p_t), the one-step Bregman remainder

    D_F(p',p_t)=F(p')-F(p_t)-s(p_t)(p'-p_t)

lies between 0 and w mu(I). One proves this by integrating the monotone derivative along I, with the possible atomic slope jump at p_t included in the closed interval. No differentiability is required.

The exact count potential telescopes:

    (t+3)F(p')-(t+2)F(p_t)
      = -ell_F(p_t,y)+(t+3)D_F(p',p_t).

Since F(1/2)=0 and q=k_T/T, regret is

    T F(q)-(T+2)F(p_T) + sum_t (t+3)D_F(p_{t+1},p_t).          (4)

By (3), writing p=p_t inside the sums, the second term is at most

    24 L/sqrt(T) sum_t |y-p|/sqrt(p(1-p))
    + 576 L sum_t (y-p)^2/((t+3)p(1-p)).                       (5)

The first sum is O(T) on *every* word. On a success, its summand is sqrt((t-k_t+1)/(k_t+1)) <= sqrt((T+1)/(k_t+1)); successive successes use successive k_t. If there are m successes, these terms sum to at most 2 sqrt((T+1)m). The failures have the reflected bound. The second sum is at most H_m+H_(T-m), because on a success its summand is (t-k_t+1)/((t+3)(k_t+1)) <= 1/(k_t+1), with the reflected inequality on failures. Thus (5) is O(L(sqrt(T)+log(2T))).

It remains to bound the endpoint penalty in (4). For q>=1/2, p_T=(Tq+1)/(T+2) is between 1/2 and q, and q-p_T<=1/T. Dropping the nonpositive -2F(p_T), then integrating normalized hinges gives the upper bound

    T (F(q)-F(p_T))
      <= integral_[1/2,1) min(1,T(1-a)) mu(da).                (6)

The normalized half-atom at 1/2 is no greater than the full atom in (6). The case q<=1/2 is its reflection.

For a>=1-1/T, use x=1-1/T in (1). Its kernel is at least Pr(J=T)(1-a) >= (1-a)/4, because (1-1/T)^T >=1/4 for integers T>=2. Thus the boundary integral in (6) is at most 4L. For the interior portion use shells 1-a in [u,min(2u,1/2)], u=2^j/T>=1/T. Each shell has length <=u and x(1-x)>=u/2 at its centers. Cover it by pieces of length <=sqrt(u/T)/24, at most 1+24 sqrt(Tu) pieces. Equation (2) bounds each piece's mass by 24 L/sqrt(Tu). Because Tu>=1, each shell has mass <=600 L. There are O(log(2T)) shells. Hence (6) is O(L log(2T)). Including (5), using log(2T)=O(sqrt(T)), and treating T=1 by L >= (F(0)+F(1))/2, we obtain the universal estimate

    R_F(A,T) <= C sqrt(T) L_F(T) <= C sqrt(T) V_F(T).           (7)

This proof has no hidden dependence on the loss, horizon or choice of subgradient. Affine F yields zero. The same deterministic probability rule works at every horizon.

## 4. A bounded continuous strictly proper score for every policy

First record a useful monotonicity fact. For a differentiable convex potential, ell_F(p,0) is nondecreasing in p and ell_F(p,1) is nonincreasing. It follows directly from convexity and monotonicity of the derivative, or by integrating a single hinge. If an outcome word is generated by the rule y=1 for p<a and y=0 for p>a, each round's loss under *any* differentiable convex potential is at least that of the constant report a. Thus every such potential has nonnegative regret on this word. This statement remains true for any outcomes chosen at equality.

### 4.1. Known-score deterministic comparator

If F is convex C^1 on [0,1] with finite derivative spread D=F'(1)-F'(0), then V_F(T)<=D sqrt(2T log 2). Here is a purely scalar decision-game proof. Let h=F'(p); the derivative range is the interval [F'(0),F'(1)]. For each h a corresponding p exists. The outcome loss is F^*(h)-yh, where F^* is the convex conjugate restricted to [0,1]. At h, p is a supporting slope of F^*. For any comparator h*,

    F^*(h)-yh - (F^*(h*)-yh*) <= (p-y)(h-h*).

Track the two endpoints of the slope interval by the standard exponential two-weight potential on these linear losses, announcing their weighted mean h deterministically. More explicitly write h=l+D u, 0<=u<=1. Maintain weights on u=0,1 with multiplicative factors exp(-eta u(p-y)) and choose their normalized weighted mean. The elementary bounded-increment log-sum-exp inequality gives regret <= log(2)/eta + eta T/8 against either endpoint for the scaled linear losses of range <=1; by linearity also against every u*. Taking eta=sqrt(8 log(2)/T) gives the displayed looser bound after multiplying by D. This is a proof of the comparator's existence in the abstract game. There is no random action or sampling. In particular a bounded derivative spread gives a dimension-free O(sqrt(T)) denominator.

### 4.2. One smoothed kink

Let H_a(p)=(p-a)_+ for 1/3<a<2/3. Choose an even smooth nonnegative bump of total integral one supported in [-delta,delta], with delta<min(a,1-a), and let F_{a,delta} be the convolution of H_a with that bump. It is smooth, convex, agrees exactly with H_a and its derivative outside the transition interval, has derivative in [0,1], and F_{a,delta}>=H_a. The last statement follows from symmetry and Jensen's inequality.

For a deterministic policy at any finite set of horizons there are only finitely many possible reports over all binary histories. Pick a outside that finite report set and delta less than its distance to the set. Run the opposite-threshold word described above. If it contains m ones, the loss from this smoothed kink is exactly a(T-m). The comparator has loss at most -max(m-aT,0). Consequently

    Reg_{F_{a,delta}} >= max(a(T-m),(1-a)m) >= a(1-a)T
                        >= 2T/9.                              (8)

This alone yields a finite-horizon lower of order sqrt(T) on the competitive price: add any fixed positive quadratic to make F strictly convex. It has nonnegative regret on the word by the monotonicity fact. The resulting score has bounded derivative spread and (8) versus Section 4.1 proves the lower half of (7), already within bounded smooth strictly proper losses. Positive scaling and outcome-only constants put the score in [0,1].

### 4.3. A fixed-score obstruction at every sufficiently large horizon

The finite-horizon choice need not vary the score with each horizon. Fix an arbitrary family of deterministic loss-independent policies (including a horizon-free one) and any nondecreasing g(T) tending to infinity. Choose a strictly increasing unbounded sequence of positive integer cutoffs N_j such that g(T)>=2^j for T>=N_j. In each finite band N_j<=T<N_{j+1}, collect all possible prediction values of these policies across all histories and horizons in that band. This collection is finite, regardless of computation or representation.

Choose mutually disjoint open threshold intervals I_j contained in (1/3,2/3), with only accumulation point 1/2; for example I_j=(1/2+2^(-j-3),1/2+2^(-j-2)). Pick a_j in I_j outside the finite report collection of band j. Choose delta_j>0 with closed transition interval strictly within I_j and avoiding that whole report collection. Define a *single* potential

    F(p)=p^2/2 + sum_(j>=1) 2^(-j) F_{a_j,delta_j}(p).

Each smoothed hinge and its first derivative is bounded by one on [0,1]. Uniform convergence of the series and derivative gives F in C^1([0,1]), derivative spread <=2. The quadratic makes it strictly convex. On any neighborhood away from 1/2 all but finitely many hinge pieces are affine, so F is smooth there. Its proper score is bounded and continuous; shift by outcome-only constants and rescale into [0,1] if desired, without changing ratios.

For each horizon T in band j, run the opposite-threshold word for a_j. Every component has nonnegative regret on this word by the monotonicity fact, even though its forecasts may lie in other transitions. Regret is linear in F and its first derivative, including the term T F(q). Therefore (8) gives

    R_F(A,T) >= (2/9) 2^(-j) T >= (2/9) T/g(T).

Section 4.1 gives V_F(T)<=2 sqrt(2T log 2); strict convexity also gives V_F(T)>=L_F(T)>0. Hence for all T>=N_1,

    R_F(A,T)/V_F(T) >= c sqrt(T)/g(T).                           (9)

The lower score depends on the family of policies and on the chosen rate g, but once selected it is the same score at all horizons. Its construction is nonuniform and information-theoretic, not an actual forecast or data manipulation. Arbitrarily slowly diverging g is allowed. Together (7) and (9) identify the exact worst-case deterministic exponent, with a much stronger fixed-score obstruction than a different finite-horizon kink for each T.

## 5. Exact controls and limits

The accompanying verifier uses only finite rational arithmetic on mathematical binary words, hinge and piecewise-quadratic hinge fixtures, and exact binomial sums. It checks the kernel and fourth-moment estimates, the relative-motion and telescoping identities on every enumerated word, the closed-interval atom accounting, the opposite-threshold nonnegative-component property, and finite bands avoiding all prediction-tree nodes. The piecewise-quadratic fixture is C^1 and has the same exterior equality and convexity properties as the smooth bumps used in the proof. Finite checks are controls, not a substitute for Sections 2-4.

No new statement about randomized strategies, high-dimensional calibration, actual LLM probabilities, numerical estimation, or hardware is included. The point is that one deterministic probability report cannot be simultaneously competitive for arbitrary proper scores, and the optimal multiplicative loss of universality is exactly a square-root factor rather than a logarithmic overhead.
