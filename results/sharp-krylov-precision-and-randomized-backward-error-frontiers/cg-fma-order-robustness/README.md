# The actual n-step CG precision lower survives FMA, summation order and exact dot accumulation

26 December 2026. **Execution-order/FMA robustness strengthening of the actual RN proof [3d5effb0…a7a4](../cg-actual-rne-lower/README.md).** Use the SAME exact dyadic tridiagonal SPD system and right hand side constructed in that proof for every n≥4, p≥C n log(2n), and target ε=δ². All its n-update failures persist for the standard HS short recurrence under ANY summation order/reassociation using ordinary rounded products/additions or fused multiply-add, and also correctly rounded complete dot/row accumulations. Each row or dot uses each summand exactly once (or exact accumulator), all arithmetic uses the same p-bit RN ties-even, unbounded exponent range, and α,β are stored at this precision. Each AXPY may be nonfused or a fused operation at each coordinate, even with choices depending on intermediate data. This includes the all-FMA implementation which avoids the older two-dimensional zero-denominator construction in Sinha. The SAME input works simultaneously for the conventional implementations in this class; the ghost initial coefficient is bounded away from zero under either residual update. This is not a result for modified recurrence (residual refresh, restarting, reorthogonalization, differently computed/scaled norm ratios, extended precision stored coefficients). We also obtain κ comparable to n²/δ (both sides) exactly. Thus the actual-RN dimension/condition necessity is robust to the usual fused/nonfused execution distinction, while the actual upper 41fc2c5f uses kernel bounds equally valid here. No hardware throughput claim. No claim for methods outside this specified kernel class.

Primary gate: workshop 2602.05394v3 Problem2.17, Sinha arXiv:2609.08066v1 Prop5/Cor3 explicitly confines its Ω(logκ) obstruction to nonfused accumulation; its FMA computes a positive quantity and avoids that breakdown (lines742–754). Recent direct literature checked in source 3d5; this new actual lower is not relying on that zero denominator. No equal-scope summation/FMA-uniform lower found by repeated searches of actual RN CG precision and ghost eigenvalue examples; no claim that absence of hits proves novelty.

## 1. Same exact input and initial ghost even if the residual is fused

Recall a=3/2, u=2^-p, b0=1−3u for even p and 1−2u for odd p; δ is chosen exactly as in source from z=(a^(n−2)u)^(1/(n−1)), with h0=a^(n−2)u/δ^(n−1)∈[31/32,1]. Input A,b unchanged. Each initial dot and row has only one nonzero product; any permitted fusion/accumulation computes the same rounded number. In particular initial q_0 high, ρ,θ,α are EXACTLY as source §1, for all implementations in this class. For NONFUSED residual update, r_(1,1)=u exactly.

If the high residual update uses one FMA, instead the exact quantity before final rounding is
- EVEN p: b0−α(q_0)_1 = (2/3)u−(8/3)u²;
- ODD p: b0−α(q_0)_1 = (7/6)u−(4/3)u².

These follow by multiplying the explicit stored α and q from source §1 with exact arithmetic, not interval guessing. For u≤2^-10 both lie in [0.6u,1.2u]; rounding gives a positive actual stored w=r_(1,1) with

    u/2≤w≤2u.                                                     (1)

Thus every implementation has a nonzero controlled high ghost. As before all low residual entries except the second are zero and r_(1,2)=δ+O(uδ). β1=δ²+O(uδ²) uses only two nonzero squared entries, under any sum/fusion; because w²≤4u² and u≤δ³, this error is still O(uδ²). Also p_(1,1)=δ²+w+O(uδ²) and p_(1,2)=δ+O(uδ), whether direction AXPY is fused or not. Constants absolute. This uses exactly the SAME b0 and matrix as nonfused original, no phase tuning after learning an implementation's rounding.

## 2. Transfer the uniform tracking quantitatively

Let E_i=w(a/δ)^(i−1), s_i=(−1)^(i−1)E_i, and h=w a^(n−2)/δ^(n−1). By (1), h0≥31/32,

    31/64≤h≤2, E_(n−1)=hδ,
    E_i≤2δ² for i≤n−2, E_i≤2δ³ for i≤n−3, u≤2E_i.              (2)

The proof of source §§2–5 carries with these constant-factor guards. For clarity all changed inequalities and kernel assumptions are here, rather than a heuristic assertion of order independence.

Each row has at most three nonzero products; rounded multiplication/add with ANY order or reassociation has error bound γ_5 Σ|A_ij p_j|, possibly fewer factors when FMA. Row zeros and exact accumulator followed by one rounding obey the same bound. Dot of length n with arbitrary order/reassociation and ordinary rounded products/add/FMA has error γ_(2n) Σ|v_j w_j|, or less under exact accumulation. This follows by viewing each product as multiplied by at most 2n local (1+e) factors on its path to output, with no division by a small partial sum. Zeros impose no extra actual error. AXPY fused error ≤u(|v|+|α||w|), nonfused ≤3u(|v|+|α||w|); quotient single stored division unchanged. These are precisely the absolute kernel guards used in original, valid uniform even if execution selects conventional order/fusion adaptively.

Inductively assume original (4), now with E_i,w and θ_i=Θ iδ. Base from §1 and u≤2w. With θ_i≤1/4 and Lδ≤1/100, all p_high entries ≤4δ² and all ordinary low p/r entries ≤2δ. The energy quadratic bound on deviations remains C E_i²: high v_1≤(5/4)E_i and low deviations LδE_i, original LDL representation, nL²δ³ small. Numerator and denominator relative discrepancies and actual qhat bounds are as in original yielding

    |α_i δ−1|≤C_1(L E_i+E_i²/δ³+n²u)≤C_2 δ;

because (2) gives E_i²/δ³≤4δ and u≤δ³, nδ≤1. For the low residual error the prior coefficient contribution term E_i²/δ²≤2E_i and n²δ u≤2E_i under n²δ≤1, so same bound C_r E_i with new absolute C_r. The high q perturbation is ≤a E_i(θ_i+C Lδ²) since u≤2E_i, and high relative amplification error is ≤θ_i+C δ under αδ. For i≤n−3, the β term E_i²/δ⁴≤2 E_i/δ (rather than E_i/δ); the other norm-square terms controlled as before by nC_r²δ²≤small, and dot errors by nu ≤2E_i/δ when nδ≤1. Hence |β−1|≤Cβ E_i/δ, and direction low/high error propagation as in source. The constants C_r,Cβ remain absolute under Lδ small, independent L; choose L sufficiently large *after* them, then δ≤c/n² sufficiently small. This establishes exactly (4) with w, not just asymptotic transfer.

Penultimate high residual magnitude ≥3hδ/4 with h≥31/64, p_high≥hδ/2, and all low components bounded Cδ; final exact denominator ≥a(p_1−δ p_2)²≥c δ² and actual rounded one still positive because absolute dot error O(n² uδ²). α_final bounded by absolute constant and final low coordinate at least δ/2. All prior low residual coordinates similarly near δ. True residual gap summation kernel errors unchanged and ≤C n²u, <<δ. Every actual iterate fails original bound c δ/n^(3/2)>δ² for all specified implementations. This proof includes deterministic RN, not an adversarial rounding model: the ONLY first-step detail needed was (1), explicitly actual fused or nonfused, and all subsequent actual rounding errors are bounded uniformly by the standard model. The same A,b realize the lower regardless of later order.

## 3. Exact condition and scope

Beyond previous λ_min≥δ/n² and ||A||≤4a, choose low components v_j=n−j+1 for j=2,…,n and v_1=δ(n−1), so first LDL energy term a(v_1−δ v_2)² exactly zero. Then v^T A v=(n−1)δ and ||v||²≥Σ_(j=1..n−1) j² ≥(n−1)^3/3. Hence λ_min≤3δ/(n−1)², while ||A||≥a. This proves κ=Θ(n²/δ) with absolute constants. Thus log κ=p/(n−1)+2log n+O(1) from exact δ tuning, and target log1/ε=2p/(n−1)+O(1). Uniform precision necessity p=Ω(n logκ) on this regime p≥C n logn, including polynomial condition, follows outright for both fused and nonfused. Matching actual upper O(n log(2κ)+log(n/ε)) covers the same evaluation classes from its kernel bounds.

The ordinary RN obstruction is not just the error-model obstruction from earlier sources, and FMA does not repair it. However a different algorithm may refresh the true residual, alter the recurrence or use larger precision in selected operations; this lower does not analyze those. No general complexity lower for solving systems or claim that all condition/accuracy regimes need n logκ. All outputs are p-bit RN at every elementary operation except the explicitly allowed exact accumulator, whose rounded result is p-bit. No empirical claim of physical speed.

## Exact controls

Use literal Fraction arithmetic to implement all p-significand RN operations. On SAME inputs compare nonfused forward order, ALL-FMA forward order, ALL-FMA reverse order, correctly rounded exact row/dot accumulators with FMA updates, and deterministic mixed-order/fusion. Verify actual first residual w lower/upper rather than assuming it equals u, propagate exact signed scale, all true residual backward failures and final low coordinate. This is a fixed collection of actual operation modes; the proof covers all permitted choices. Include a higher precision conventional replay on the same input through n steps to rule out a target problem that was not solvable numerically in principle. Exact replay accompanies the proof; finite tests do not replace the argument.

