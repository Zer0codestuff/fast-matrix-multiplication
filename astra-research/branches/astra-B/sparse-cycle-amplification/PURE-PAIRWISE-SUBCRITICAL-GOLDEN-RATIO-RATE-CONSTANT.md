# The golden-ratio defect law has a limiting rate constant, not just matching exponents

In the setting and normalized count charts of 7961b66d…, take H→∞ and j=log₂(w/(64H²))→∞, with no restriction on their relative speeds. For either ordinary addition ties-even or the odd-only variant let p_(H,j) be the chance of any excursion from its selected attractor. Then there exists a positive finite policy-dependent constant A_* such that

    −log p_(H,j) / φ^j → A_*,         φ=(1+√5)/2.               (1)

The same normalized log has a limit A_H for every sufficiently large fixed H, and A_H→A_* as H→∞. Natural logarithms are used. This identifies the leading logarithmic tail constant by a positive-time critical law and its exact integer recurrence; it does not yet give its closed form or a high-precision numeric value. Do not equate A_* for the two policies. A_odd≥A_even, as noted below; strictness is not proved.

## 1. Renormalized defect-energy minima converge

For the exactly seeded **flat** critical limit word K_0 at ratio 1/8 (3af968fa… and odd-shift counterpart) let P_j be its count distribution after j exact lattice averages. Alternatively fix H large and use its physical translated kink process P_(H,j). Both obey the same basin bounds and sharp weighted energy upper envelope of 7961b66d…; those uniform estimates pass to the flat critical limit at every fixed j. Write a_j(k)=−log P_j(k), allowing +∞, and define

    M_j = min_(k≠0) a_j(k)/ψ(k),

with the energy ψ of 7961b66d…. The minimum exists: at any fixed j the Gaussian uniform tail bound makes the ratio diverge with |k|, and the certified matching doublet gives finite defect costs. For fixed H positivity of those atoms also follows from the same critical-seed certificate and local transitions for all H≥H0.

The deterministic energy inequality gives M_(j+1)≥φ M_j−C_0 for all sufficiently large j, with absolute C_0. Indeed split an amount of exponential weight 8/φ before applying the energy to the remainder; the summable half-grid envelope gives the bound even over infinite support, exactly as in 7961b66d…. Consequently M_j/φ^j−C_0 φ^−j/(φ−1) is nondecreasing. By the sharp two-sided exponential law its normalized limit A is in (0,∞): positivity follows from the pointwise upper envelope exp(−c φ^j ψ(k)), boundedness from the explicit lower probability of one of the two seeded atoms. This works for each fixed H as well as the critical flat P_j.

## 2. Equality cases force the actual unweighted defect rate

There are exactly three types of nonzero equality in the energy inequality, up to swapping children and changing both signs:

    (0,2)→1,     (0,3)→2,     (1,2)→2.                     (2)

Moreover all other transitions giving z≠0 have ψ(x)+ψ(y)≥(φ+δ)ψ(z) with some **absolute** δ>0, uniformly in the physical kink charts. To verify the uniformity, for t=|x|+|y|≥6 and both magnitudes≥2 the affine energy margin from the base proof is increasing at rate 1−φ/2 and at t=6 is at least 1−φ/2; relative to ψ(z)≤(t+1)/2 it is uniformly positive. When one magnitude is 0 or 1 and t≥4 the analogous margin is positive at t=4 and increases linearly. All remaining arguments are small integers in the flat chart, hence the finite cases adjacent to the three displayed transitions suffice (or verify via the exact risk table in replay). Opposite signs never add a new equality. Distant half-integer lattice points lie in the large-t estimates.

It follows for every output |k|≥3 that a_(j+1)(k)≥(φ+δ)M_j ψ(k)−C_1 ψ(k). One may use the same summable split of exponent, now with φ+δ or slightly smaller δ. Hence for large j the minimizing states in M_j occur in {±1,±2}; the larger-state normalized rates have a uniform strict gap above A. Any sum of contributions from transitions in the strict class has an exponentially negligible weight **on the φ^j scale** relative to an output whose normalized weighted rate tends to A. This again uses the summable point lattice, not a count of arbitrarily many rare preimages.

If a subsequence minimizing state is k=σ·2, σ=±1, the leading term for its production from the previous step must be the same-sign (σ,2σ) type. Its other equality, (0,3σ), is strictly subleading because the 3σ state already has the high-state gap just proved one step earlier. The formula P_j(2σ)=2P_(j−1)(σ)P_(j−1)(2σ)+negligible then implies that at the previous step **both** normalized weighted rates of σ,2σ approach A along this subsequence; neither can compensate the other's excess because each is at least M_(j−1). In particular production of σ from (0,2σ) gives a_j(σ)/φ^j≤A+o(1), since P(0) is uniformly bounded below in the basin. If the minimizing state at step j is instead itself σ, this last inequality is immediate. Therefore at all sufficiently large steps some sign has unweighted log rate a_j(σ)/φ^j→A, while summing exp(−M_j ψ(k)) over all defects gives −log p_j≥M_j−O(1). Thus −log p_j/φ^j→A, giving A_* for the limiting flat law and A_H for each fixed H.

One extra observation needed below is a **finite matched pair approximating the rate from above**. For arbitrarily large J there is a sign for which both a_J(σ)/φ^J and a_J(2σ)/φ^(J+1) are as close to A as desired. If a sequence of minimizing states ±2 is unbounded, take the previous steps by the argument above. Otherwise at arbitrarily large j a minimizing state is σ. Its only leading production class is (0,2σ), by (2), so the 2σ state at the previous step lies near the minimum **even if it does not realize it exactly**. Apply the same two-channel argument for its own production one more step earlier; it uses only a near-minimum rate for 2σ, not exact equality with M. This gives the matched predecessor pair. All uses of “negligible” compare positive rate separation δ A>0 after taking j→∞; A's strict positivity was established in §1.

## 3. Uniform joint H,j limit

For every fixed J the actual H-model after J extra steps converges to the corresponding flat critical law by 3af968fa… and the identical interior odd chart. This includes all fixed atom probabilities and hence the finite logs at nonzero limiting atoms. It also implies convergence M_(H,J)→M_J: only a uniform finite set need be considered, since the uniform sub-Gaussian tail makes the weighted log rates arbitrarily large outside a sufficiently large interval; the rare half-grid words lie outside it for large H. Within the set, atoms tending to zero give +∞ rates and cannot produce an artificial minimum.

For the lower bound in (1), fix J large with M_J/φ^J≈A_*, use its convergence, and iterate the uniform lower energy recurrence from step J forward. Summing its normalized constant loss costs O(φ^−J), uniformly in H and j≥J. The bound −log p≥M−O(1) finishes the uniform lower limit.

For the upper bound choose a **fixed** large matched-pair step J, sign σ, in the limiting critical model as in §2. Both finite logs from that pair carry to finite H with their strict margin by critical convergence. Starting at J, use the exact Fibonacci recurrences from 7961b66d…,

    a_(j+1)(σ)≤a_j(2σ)+C,        a_(j+1)(2σ)≤a_j(σ)+a_j(2σ)+C,

with C uniform because P(0) is uniformly bounded below. The vector (φ^j,φ^(j+1)) is an exact eigenprofile, so an upper bound A_*+η on the two normalized initial rates propagates with only O(φ^−J) normalized additional loss from the constants. Since the total defect probability is at least the σ atom, this establishes the uniform upper limit. Let J→∞ and η→0. This proves (1), in particular it does not require the number of post-entry levels to grow more slowly than precision. The same inequalities imply A_H→A_*.

## 4. Ordering the policies without assuming strictness

In the integer critical comparator of 3af968fa…, the distribution is nondecreasing in its Gaussian mean phase under stochastic order: couple the Gaussian increments and selected starting parity, then every rounding and averaging update is monotone. Negating the mean phase negates the law because both parity lattices and nearest-even averaging are centrally symmetric. These properties pass through the critical limit and the subsequent flat recurrence. Ordinary and odd charts start at mean phases −3/4 and +1/4. Reflect the ordinary chart to +3/4 without changing its defect probability. For the chart with mean phase +1/4, the negative defect probability is at most its positive defect probability by domination of its reflection (phase −1/4), and that positive probability is at most the positive defect probability of the +3/4 chart. Hence p_odd(j)≤2 p_even(j) in the critical limiting distribution at each j, implying A_odd≥A_even. The argument does not give a strict comparison on the sharp logarithmic scale.

## 5. Operational meaning and scope

For dense output the all-entry union bound is asymptotically effective when log(n_A n_B)<(A_*−ε) φ^j, while the independent disjoint-output matching already exhibits a defect with high probability if log min(n_A,n_B)>(A_*+ε)φ^j. The intermediate regime, and the extreme-value law when the expected defect count is finite, would require controlling rare shared-input dependence beyond the one-entry rates. Neither is asserted. The phase/model is the actual positive uniform-mantissa family, not a general graph process or a rate for stochastic rounding or FMA.

Replay verify_pure_pairwise_subcritical_golden_ratio_rate_constant.py checks all three exact equality types on an explicit integer window and follows synthetic three-atom log probabilities whose tiny values underflow ordinary PMF iteration. Those synthetic initial states use resolvable certified earlier weights only and are **not** numerical estimates for A_* of the full critical law. In particular starting from the clipped final odd PMF would delete the second seed atom and produce a spurious base 2.
