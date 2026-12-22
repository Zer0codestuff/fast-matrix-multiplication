# A covariance kernel for almost-identical RNE trees, and low-overhead antithetic averaging

Use actual products of two independent uniform positive stored full-binade mantissas as in faaf817d…. For dyadic w and H=2^(p−1), take the strictly supercritical window

    H << w << H²,      H→∞,      Δ=2w/H.

Omitting periodic sparse sets of O(w/H) lanes shifts the exact sum by one or a few root ulps. The physical rounding noises in two such nested-mask balanced trees can be **negatively correlated**, despite sharing every unaffected product and nearly all addition nodes. The variance of either normalized rounding noise is the usual t=(√2−1)/2=.20710678…. With expected shift difference 1 ulp, their limiting covariance is −.05608034…. The exact kernel below describes all shifts 0≤ρ≤2. As a numerical consequence, a fixed finite collection of these sparse variants followed by an ordinary-precision **two-word** average can reduce leading per-entry variance to arbitrarily near .03263729…, at exactly w product gates and w+o(w) additions. A two-branch version has variance .07551322…. No fixed one-word output claim or speed measurement is made.

## 1. Physical shared high digits: the count contrast is not independent noise

Take nested periodic removal masks. One construction (used below) chooses dyadic C≈√(w/H), K=CH=o(w), and q_max≈16C/9 positions spread evenly within each K-period, taking prefixes of these positions for any phase request. Endpoints of the original labels specify which terms are omitted: no phase inspection of the operands. Every interval of length b has O(b/H+1) holes. For shifted template σ take q_σ=nearest integer to 8C σ/9, with max slot catalogue sized to cover σ≤2, so the exact removed mean in units Δ tends to σ. Two templates are nested and their raw exact-sum difference normalized by Δ tends to their shift difference ρ in every fixed L^r, since variance O((w/H) H²/w²)=O(H/w) and bounded independent terms give the analogous moment estimate. All dyadic blocks of size≫K have the same layouts.

Let X,Y be actual stored counts in their shared regular root grid, X the one with fewer omissions. They obey X≥Y by physical positivity and monotonicity. One may project remote off-binade words onto the integer count lattice by the same nondecreasing nearest method, an event of negligible mass; this preserves the order. The marginal supercritical proof faaf817d… plus the bounds in a4fad2f7… §1 applies to each variant (holes per interval O(b/H+1)), so each error against its exact own active sum is centered o(1), with moments bounded, variance→t. Therefore d=X−Y≥0 has E d→ρ and uniformly bounded fourth moment in the physical families. Our coupled high-digit lemma is stronger than two separate marginal comparisons.

At a broad starting block of m slots (a fixed dyadic fraction of w) use a descendant anchor B≍m/a with a=min(√m,H/√m), freezing all lanes outside the anchor of **both** trees. The reference raw anchor, with fewer omissions, dephases on period SΔ_m as in faaf817d… §1 (at least B/2 iid active raw products). The *difference* of the two raw anchors, after subtracting its deterministic mean, has variance in those same units

    O((B/H+1) H²/m²)=O(HB/m²+H²/m²)=o(1),

since H≪m. Each individually rounded anchor minus its exact raw version and its deterministic mean error has L² norm O(B/H), thus O(B/m) in root count units. Replace both by the same unrounded anchor variable, shifted by their separate deterministic means/removal mass as appropriate. For fixed period there are O(S) discontinuity intervals in the joint pair of frozen staircases: each root integer map is monotone and increases by exactly S on the period, so total jumps are bounded even when the contrast is not bounded. Arc smoothing plus a buffer for the two vanishing perturbations allows the exact joint evaluation to be replaced in total variation of the observable below by one **common** uniform circular anchor phase. Off-binade paths have o(1) probability by a union over dyadic anchor-path sizes, and their treatment only requires the averaged probability, not conditional estimates on arbitrary outside words.

Both frozen maps commute with the same +2 translation of the upper count. The pair observable at the root of this starting block is (β,d, high digits of Y), where β=Y mod 2. Thus for a common uniform anchor the high digits are uniform **conditional on the entire pair state (β,d)**, and the two counts share those high digits up to their known integer displacement. By replacing the state marginal by the actual state marginal at most twice the TV bound is needed. Different starting blocks (a fixed number) are independent. This is a joint replacement for a *single* common phase, not fresh independent phases for the two tapes. It is the key physical reason previously available iid-entry noise laws do not apply.

In subsequent finitely many levels consume one shared bit at each step. Conditional on the two child states, the low bit of each high-digit block is fresh and uniform; changing a child common count by 4 changes both parent counts by +2 and leaves the parent contrast and parity fixed. Hence as long as one keeps enough finite initial bits, the resulting common high digits remain independent uniform conditional on the updated pair state. Dyadic roots after any fixed number of doublings satisfy the regular grid with probability→1. Conditional difference formulae below therefore apply to the physical joint law in the successive washout →∞ limit.

## 2. Uniform attraction of the pair state

In the exact common-bit recursion, child differences d₁,d₂ are nonnegative integers. Write δ=d₁+d₂. If C is the sum of the two Y counts, then d' = RN_even((C+δ)/2)−RN_even(C/2). Its conditional mean is δ/2. If δ is odd, d' is either floor(δ/2) or ceil(δ/2) equiprobably. For δ even it is δ/2 unless C is odd and δ≡2 mod4, in which case it is δ/2±1 equiprobably. In particular any conditional interval spanning two counts has an **odd** middle, and cannot strictly straddle 2. The exact conditional identity

    E[(d'−2)_+ |states] = ((d₁+d₂)/2−2)_+

follows, as does conditional variance≤1. This keeps the mean ρ fixed and gives variance≤(old variance)/2+1. If ρ<2, P(d≤1)≥1−ρ/2; if ρ=2, P(d≤1)≥M/2 where M=E(d−2)_+ by equality of the two mean deviations about 2. In the convex-averaging step, one d≤1 and the other d≥3 saves at least .5 from Jensen. A uniform second moment bounds M≤C√P(d≥3). Consequently M falls below any fixed positive target in a bounded number of steps uniformly over bounded-second-moment starts at fixed ρ∈[0,2] (at ρ<2 subtract c M² per step; at ρ=2 subtract c M³). In particular all mass tends to the states d=0,1,2. Endpoint ρ=0 is trivial, endpoint ρ=2 then collapses to d=2. This proof includes starting masks with nontrivial high tail and is not an implicit stationary-support assumption.

The marginal odd probability of either tape approaches p_*=1−1/√2 by the exact independent-high-bit parity update, uniformly over starting parities (the product map for even-minus-odd signs). At any limit within the six states, put

    b=P(d=0,β=1),  f=P(d=2,β=1),  m=b+f, u=b−f,
    t=1/2−p_*=(√2−1)/2, h=ρ−1,  A=t+m/2.

Equal marginal parities imply the d=1 masses at β=0 and 1 are equal. Their common value is p_*−m. Since E d=ρ, the total masses at d=0 and 2 are respectively t+m−h/2 and t+m+h/2. Thus the β=0 endpoint masses are A−(h+u)/2 and A+(h+u)/2. Direct RNE casework: b' is half the sum of squares of the two d=0 masses (only d₁=d₂=0 with matching child Y parities can give β'=1,d'=0); likewise f' uses the two d=2 masses. This yields exactly

    m' = A² + [ (h+u)² + m² + u² ]/4,
    u' = −h A − t u.                                     (1)

These identities can also be replayed by enumerating the six-by-six states and both common high-bit choices. In the interior finite-iteration system, any tail contributes only O(P(d≥3)) to endpoint *probabilities* and E d 1_{d≥3}=o(1) to the above mean accounting. A marginal parity error likewise only introduces o(1) here.

The feasible polygon for (1) is convex, with 0≤m≤p_*, |u|≤m, |h+u|≤2t+m. It is invariant by the exact six-state recursion. On it, derivative magnitudes in the first row (m,u coordinates) are ≤.5,.5, and in the second row ≤.5,t. Use norm max(|m|,|u|/.8): its exact Lipschitz bound is ≤.9. Small feasibility errors in the actual finite-state approximations do not change the contraction: the derivative bounds on an o(1) neighborhood are .5+o(1), etc., and the segment to the true fixed point lies in that convex-neighborhood bound. Thus there is a unique fixed point (m_h,u_h) and all trajectories converge uniformly with tails/initial moments and marginal discrepancy controlled as above.

For the physical transfer, for each fixed washout depth D take the initial block at m=w/2^D. The real pair replacement of §1 has o(1) error there, and all 2^D blocks are identical aligned patterns with the same limiting contrast mean and uniformly bounded moments. A subsequential initial limit has mean exactly ρ by uniform integrability. After D abstract steps take D→∞ and use the uniform attraction. This identifies the physical contrast limit, not just a synthetic map. Physical fourth-moment bounds allow its second moment to pass to the limit irrespective of large d on rare inputs.

## 3. Exact covariance and its optimum

Since E d=ρ, and the probability of d=1 in its limiting law is 2(p_*−m_h),

    Var d = 2t+2m_h−h².

The difference of the two physical rounding errors equals d minus their exact raw shift, which tends to d−ρ in L². Each marginal variance equals t. Therefore the exact limiting covariance function is

    K(ρ) = h²/2−m_h,     h=ρ−1,     0≤ρ≤2.              (2)

The fixed point is unchanged in m when h↦−h (u just reverses). Endpoints K(0)=K(2)=t, so extend periodically to period 2. At ρ=1 set u=0, m=2b; then b is the smaller root of b²+(t−1)b+t²/2=0, giving K(1)=−2b≈−.05608034. This is maximally negative in this family. To see it without a numerical scan, put η=h² and B=(t+m/2)/(1+t). At stationarity u=−h B and

    m = (t+m/2)² + m²/4 + η[(1−B)²+B²]/4.

Equivalently, writing v=1+t and using A=t+m/2, the stationary quadratic in A has sum of roots v. The admissible branch is

    m_h = 1−t−(1+t) sqrt[(5−2sqrt(2)−h²)/(3+2sqrt(2)+h²)].

This follows by completing the square in (2+h²/(2v²))(A²−vA)+(v²−1+h²/4)=0; the other root violates the probability bounds.

Here 0<B<1/2. Implicit differentiation gives 0<∂m/∂η<1/2: the numerator [(1−B)²+B²]/4<1/4, while the denominator is ≥1−t−m≥1/2, since the η-term's partial derivative in m is nonpositive. Contraction justifies differentiability in the interior, continuity covers endpoints. Thus K increases strictly in η.

For any finite collection of phase requests in [0,2], use nested masks in the same period. The covariance of each pair tends to (2) evaluated at their distance, and the full covariance matrix is positive semidefinite because it is a limit of physical covariance matrices. No many-phase **independence** or higher mixed moment assumption. Since K is continuous and periodic symmetric, this gives a positive semidefinite translation-invariant covariance kernel on the circle. Uniform weighting on [0,2] is optimal among all fixed profiles of weights summing to one in this family: subtract the uniform measure, whose interaction with every point is the same constant; the residual signed-measure variance is nonnegative by the finite positive semidefinite identity and approximation. The optimum is

    (1/2) ∫₀² K(ρ) dρ = ∫₀¹ [h²/2−m_h] dh ≈ .03263729.

The displayed decimal is a numerical evaluation of the explicit integral. Arbitrarily fine fixed dyadic uniform grids approach it by continuity; no assertion here of a single growth rate of grid size preserving the physical limit. With two antipodal shifts (0,1), the variance is already (t+K(1))/2≈.07551322 versus t≈.20710678. The corresponding limiting RMS ratios are approximately .60383 (two branches) and .39697 (infimum over the finitely approximated uniform grid).

## 4. Realizing the average without accidental one-word requantization

All shift branches share w originally rounded products and unchanged balanced subtrees. For a fixed number J of shifts, extra main work is O_J((w/H)log H) by the ancestor accounting in f529ffdf… §1. Restore each omitted subset by its own small positive side reduction before taking the final real **two-word** average (no input drops in exact arithmetic). The side's own rounding error divided by Δ is O(log H/H) deterministically in this window: total side mass O(w/H) and depth O(log w)=O(log H), so the usual positive forward bound gives it. This is why the pairwise covariance of own-active errors is unchanged by restoring the omitted subset. Side corrections need not be independent of any main.

For a fixed power-of-two J, run a standard same-format TwoSum for each of the 2J main/side addends into a high word, retaining that exact local residual in a low word by ordinary additions. Each local residual is O_J(w/H)=O_J(Δ), so with 2J fixed the low-word accumulation error is O_J(Δ/H); divide the two output words by J exactly. With exact arithmetic the tape is the original dot, and all additions/products are ordinary precision-p RNE. The output value means the exact real sum of the reported high/low words (no higher-precision hardware used). A mandatory final one-word cast may add order-one error in Δ units, and does not inherit these variance constants. Frobenius expected square per entry inherits the same coefficient for a dense array by linearity only, not a spectral or cross-entry independence statement.

For comparison, classical [subtractively/non-subtractively dithered quantizers](https://aes.org/publications/elibrary-page/?id=6316) change a scalar quantizer input/offset with a known dither law; it does not produce (1) for a tree of deterministic RNE gates fed by almost identical arrays. [Hallman–Ipsen §3](https://arxiv.org/abs/2107.01604) analyze centering every summand with modeled mean-independent roundoffs, and [CADNA](https://www-pequan.lip6.fr/~jezequel/ARTICLES/CADNA_pres.pdf) reruns using randomized rounding; neither derives this actual shared-tree offset covariance or its sublinear extra arithmetic tape. Known same-format error-free addition (e.g. [Zhang–Aiken verification context](https://theory.stanford.edu/~aiken/publications/papers/cav25.pdf)) is used only at the fixed-size **output** combiner. No global novelty claim is made for dither, averaging or compensated output by themselves.


Replay verify_pure_pairwise_supercritical_shift_covariance.py (49c57d8a…) checks 2,500 exact conditional difference/hinge cases, 150 exact six-state rational laws, and 31,457,280 physical shared-tape products. At H=4096,w=262144 the finite shift≈1 covariance was −.0556272 versus model −.0560138 for that exact layout, and four-phase two-word MSE .03893 vs .22124 for plain on the same samples. The quadrature diagnostic brackets the integral by endpoint sums .0326293/.0326453 (floating eval, monotone ordering checked) and midpoint .032637287. The numeric checks are not a substitute for the common-high-digit or limiting state proof.

**Matched algorithm control.** The comparison with a plain single full-width balanced tree is exact but is not a best-available numerical baseline. SUPERCRITICAL-ANTITHETIC-MATCHED-BLOCKED-BASELINE.md proves that a fixed number B of independent balanced blocks with the same TwoSum combiner attains variance t/B, beating the antithetic infimum at B≥8 with only O(B) extra sums. The kernel and its optimum among *shift mixtures* do not imply an optimal overall dot algorithm.
