# The late tie-only correction has a sharp golden-ratio scheduling threshold

Use the original positive uniform stored operands, separately rounded nearest-even products, and ordinary nearest-even additions through an activation width m_a=64H²·2^j with j→∞. Above that activation width switch only exact addition midpoints to odd; nonties remain nearest. Let L=w/m_a be the number of activation blocks and let A=A_even be the sharp ordinary excursion rate of 6e7632b6…. For any fixed δ>0, in the joint growing-precision regime:

    log L < (A−δ) φ^j   ⇒   output stays on the wrong even word with P→1;
    log L > (A+δ) φ^j   ⇒   switch restores the correct odd word with P→1.

Here φ=(1+√5)/2 and logs natural. The window exactly at the rate level is not resolved. This is a threshold for **late tie-only repair**, distinct from the earlier constant-width constructive intervention a4ec507d… that always works for H/√w→0 and has no need to test L. The second implication uses a new rigorous sign gap: in ordinary arithmetic essentially all rare defects sufficiently far inside the basin are **one step in the correct direction** at their leading exponential scale. 6e7632b6… alone does not determine the sign of those defects.

## 1. Certify the sign gap at ratio λ=1 and propagate it

At width H² write the ordinary critical integer count K relative to N_H=9H/8. At this scale its true exact macro has mean −3/4 and standard deviation s0=√55/24. Use the same validated variance-compensated replay as in 1732a566…, read at stage 26 (λ=1) and stage 21 (λ=2^(5/2)). The stage-26 scalar W1 radius is about .000008105. Its finite count lower bounds give asymptotic P(K=−1)>.27, P(K=−2)>.13, and P(K=0)>1/2 there and for each of the next six doublings. After the six steps the ordinary basin gives P(0)>.9 uniformly. Since a=-log P(-1), b=-log P(-2) satisfy the same-sign Fibonacci upper recurrence with both additive constants nonpositive while P(0)≥1/2, a≤1.35 φ^r and b≤1.35 φ^(r+1) after r doublings from H², uniformly for large H. Thus A≤1.35 φ^6 when normalized from 64H².

For positive words at width H² we certify a stronger envelope. Take θ=1.7, κ=2−φ, and let ψ(k)=k for k≤1, ψ(k)=k−κ for k≥2. Put

    c_0=1, c_1=.2, c_2=.05, c_k=.005 for k≥3.

For each positive integer k the critical P(K=k) is **strictly below** c_k exp(−θ ψ(k)); the same bound holds for all positive k of the actual width-H² law at every sufficiently large H. Here are the two ingredients.

* At k=1,2,3,4, the exact replay with its W1 radius gives upper probabilities .00006,.000009,.000009,.000009, respectively. All four beat the envelope with margin (for k=4 the target is just over .0000105). Test singleton masses on integer counts; rare non-flat upper levels vanish under the critical projection, and a positive word is in the correct fixed mean binade otherwise.
* For k≥5, peel the five highest levels, whose total signed count error is ≤5/2 deterministically. The centered error of all lower levels has sub-Gaussian norm at most
    
        .5·2^(-5/2)/(1−2^(-1/2)),

  in the convention E exp(tX)≤exp(t²s²/2). At each level this follows from independence across disjoint nodes and the absolute half-grid-error envelope, then sum by Hölder (no cross-level independence). The mean error of the lower part at the critical limit is of absolute value <.02, by the stage-21 replay at λ=2^(5/2); an average of the corresponding frontier stored counts gives exactly this lower-level mean. The exact centered macro limit is Gaussian with sd √55/24. The sum of the two centered quantities has the summed variance-proxy square-root bound, <.612, by Hölder even with their dependence. This statement concerns the critical limit: for each fixed t the exact macro moment generating function converges by the bounded-lane expansion, so one can combine it with the lower-level uniform bound before taking limits. Consequently
    
        P(K≥k) ≤ exp(−(k−1.77)²/(2·.612²)),    k≥5,

  including the five deterministic top levels and mean −.75. This is less than .005 exp(−1.7(k−κ)) at k=5 and subsequently its logarithm decays faster. To extend to finite H **uniformly** over k, first use the strict margins and critical convergence on any fixed finite range of positive integer words. Above a sufficiently large fixed range, the crude uniform sub-Gaussian envelope of the whole physical count at width H² implies the same exponential bound, since it is quadratic in k and all constants are H-independent. This avoids applying an asymptotic CLT to unbounded k.

Now clip the width-H² initial law at zero from below, leaving positive point masses unchanged. It stochastically dominates the actual ordinary law after any further averaging by monotonicity. On the nonnegative count range the chart is flat throughout (averages stay below the physical outer endpoint 4), so use the exact integer T. The initial envelope above propagates with α_r=θ φ^r:

    P(clipped-start count at r equals k) ≤ c_k exp(−α_r ψ(k)),  k≥1.           (1)

Proof: the positive output k can be made from x+y=2k only for k odd, and from sums 2k−1,2k,2k+1 for k even. Normalize by c_k exp(−φ α_r ψ(k)). The resulting upper ratio sums c_x c_y/c_k times exp(−α_r[ψ(x)+ψ(y)−φψ(k)]), with nonnegative deficits by (1) of 7961b66d…. Hence it suffices to check α=θ. For k=1,2,3,4 the finite ratios are <.605,.670,.249,.867, respectively (see replay; loose strict decimal upper bounds). For each parity this upper ratio decreases at k→k+2 once k≥3: for a sum s≥6, split out x=0,1 and their symmetric terms, yielding coefficient .012 at energy s−κ, and the remaining coefficient .0005+.000025(s−5) at energy s−2κ. Increasing k by two multiplies the exponential factors by exp(−θ(4−2φ))<.28 while increasing the linear coefficient by at most 1.2. This gives (1) on the entire nonnegative lattice. The exact probability at zero being at most one is sufficient.

Sum (1) to obtain the uniform positive-sign excursion bound exp(−(1.7 φ^6−o(1))φ^j) at activation width 64H²·2^j. At the same time the total one-entry excursion rate is A≤1.35 φ^6. The negative excursions with |K|≥2 have leading rate at least φ A from the weighted-minimum convergence proved in 6e7632b6… §3 and the fact ψ(−2)=φ; summing their exponential envelopes is harmless. Hence the probability of **any** unwanted excursion (different from 0 and −1) is at most exp(−(A+g)φ^j) for some g>0 uniform at large H,j. The right-direction excursion K=−1 alone has rate A.

## 2. Convert rare correct blocks to exact midpoint decisions

The late-start failure proof is the one in a4ec507d…: if L p_j→0, all L frontier words are the same wrong even word with probability→1, so no upper addition is a midpoint.

If log L>(A+δ)φ^j, choose a dyadic number L_1≤L with log L_1 between (A+η)φ^j and (A+2η)φ^j for a fixed sufficiently small η<min(δ/3,g/3). Within one such grouping of L_1 independent activation words, with probability tending to one:
    
    (i) every word is either the usual wrong word K=0 or the correct neighbor K=−1;
    (ii) at least one word is the correct neighbor.

The first follows from the unwanted-tail gap and a union bound, the second from the matched rate A and independence. Translate by the correct odd word so these two values are 1 and 0, respectively. In this physical interior binade, odd midpoint preference acts on {0,1} as exactly the Boolean AND rule (any zero child produces zero). All subsequent tree operations in this group remain in that pair of words, so its root is the correct word with probability→1. This deals with the transition window without requiring rare-error simulation of the entire final tree. For much larger L, use these same groups as frontier: the across-level centered L^r norms of their translated counts remain uniformly bounded by the geometric local-error estimate, even though their mean a priori need not be uniformly small. The starting activation counts already have uniformly centered sub-Gaussian norm; average them independently and add the centered dyadic errors. Since the group output equals 0 with probability→1, its mean and mean-square tend to zero (write E X=(E X)P(X≠0)+E[(X−E X)1_(X≠0)], then use bounded centered second and fourth moments). Thus it enters the same strict odd word basin, uniformly over any remaining higher levels. In this superior schedule regime the actual coherent dense constant with odd above activation is still −1/4 ulp for every shared matrix entry, by one-entry L² and normalized Frobenius concentration. No claim at the exact transition constant or for an odd-confused initial operand law.

Reproduction: certify_pairwise_subcritical_positive_tail_gap.py reads the audited positive Gaussian seed, checks the early exact count radii and four elementary envelope ratios, and checks the first Gaussian-tail-vs-energy comparison. The proof of propagation is the finite preimage sum above, not numerical extrapolation of rare independence.
