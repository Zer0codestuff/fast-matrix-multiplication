# D828 — Whole-output stochastic error confidence without dimension-dependent repetition

The same exact public DPS48 arithmetic, independently sampled node signed-permutation wrapper (RandABC), sequential conditional centering and variance-only rounding model as in D825 are used. **Unlike D827, no fourth moments, rounding magnitude cap or independent child streams are assumed inside a run.** Inputs are fixed arbitrary matrices and S=‖A‖F‖B‖F. Set Q=56 and Q₀=17 for u≤2⁻⁸, or Q=64 and Q₀=18 for u≤1/16. Normal-range qualifications and exact dyadic shifts/signs are inherited, and padding is allowed.

Let v=(E|Ĉ_ij−(AB)_ij|²) over all output coordinates of **one run**. Then

    ‖v‖₂ ≤ Q² u² S²;    ‖v‖∞ ≤ Q₀² u² S² (the latter from D825).

These are norms of the deterministic *variance profile*, not fourth moments of the random error itself. Nevertheless, for the coordinatewise median C̃ of **three independent runs**, with identical arithmetic model, one obtains

    P[ ‖C̃−AB‖max > t ] ≤ 3(Q u S/t)^4,    t>0.

More strongly, for any odd m≥5 independent, identically distributed runs their coordinatewise median at the **same threshold 2Q₀ u S as D826** satisfies

    P[ ‖C̃−AB‖max > 2Q₀ u S ] ≤ (Q/Q₀)^4 · (3/4)^((m−4)/2).

Thus **O(log(1/δ))** runs are sufficient with no log N factor, and both the max-error threshold and number of runs are independent of N for fixed δ. The cost is m·48^k scalar products at N=4^k plus exact sign/permutation and median costs; no single-run max-entry claim or actual timing/FP8 hardware claim. No independence over matrix coordinates is used. If u=0 or S=0 then all errors are zero almost surely.

## Proof of variance-profile contraction

Work conditional on inputs and arbitrary valid prior history. The D823 identity for each scalar intra-block position gives a nonnegative vector upper bound for the variance profile in each original block (p,q): after undoing the randomizations, each of its components is bounded by the conditional child variances multiplied by `W_t[x]^2+(L_x)_{tt}` at the corresponding local output block x, plus forcing contributions from left/right input rounding and output-rounding applied to exact child products. After conditioning on orientation and computed input maps, the child induction bound holds for every preceding child history. Minkowski in ℓ₂ of intra-block positions allows moving the expected sum of those errors outside the profile norm. Specifically the normalized propagation coefficient for the (p,q) profile is bounded by the expectation of the sum of those nonnegative weights times squared products of child input Frobenius norms divided by S². The coefficients in this operator are exactly D825's, not a rowwise separate maximum followed by squaring.

The D825 coefficients split into f_00,f_01,f_10,f_11, according to whether the original input A row class matches p and whether the original input B column class matches q. The twirl kills all cross terms between distinct outer row/column pair coordinates. Its residual eigenvalue cap on each inner block, applied to the two input Grams, is tested against that block's trace. The trace is the product of those two row/column squared energies. Set α_i=‖A_{i,:}‖F²/‖A‖F² and β_j=‖B_{:,j}‖F²/‖B‖F² on block rows and columns. For a profile block (p,q) the corresponding bound is

    f_00(1−α_p)(1−β_q)+f_01(1−α_p)β_q
    +f_10 α_p(1−β_q)+f_11 α_pβ_q.

All f are nonnegative. The ℓ₂ norm of this 16-vector is separately convex in the two simplex variables. Decomposing each separately into a convex combination of vertices bounds it by the largest vertex-pair value. All vertex-pairs give the same four class multiplicities (9,3,3,1), hence the amplification is

    F=(9 f_00²+3 f_01²+3 f_10²+f_11²)^(1/2).

The forcing is treated in the same way using the class forcing caps h_rc. In detail the output-gate variance for each intra-block child-output vector is first bounded by λmax(L_x) times the squared norm of the exact products, and can be **summed over all intra-block positions** to give λmax(L_x) times the sum of their squared Frobenius norms. The left/right perturbation forcing similarly sums to an upper bound using the exact reconstruction row squared norm times the sum of each perturbation product's squared Frobenius norm. Those are exactly the two terms in D825's upper-bound operator, so h_rc bounds the ℓ₁ sum of that variance forcing inside each output block, hence also its ℓ₂ norm. An entrywise h multiplied by the number of positions would not suffice; no such multiplication is made here. As above set H=(9h_00²+3h_01²+3h_10²+h_11²)^(1/2). At endpoints both dominate the actual conditional recursions, with H(u)/u² monotonic bound from the PSD coefficients as in D825.

Combining the 16 output blocks using triangle inequality gives `V_k≤F V_{k−1}+H`, for V_k=‖v‖₂/S². Since `V_0≤u²`, the endpoint verifies `V_k≤max(u²,H/(1−F))` uniformly in depth. Unlike the sum of variances (Frobenius RMS squared), this profile norm has a strict contraction: at u=0, F²=197/288, at 2⁻⁸ F<.828, at 1/16 F<.863. Rational checks prove the stated Q constants. See `verify_D828_DPS48_variance_profile.py` and its result JSON; it uses exact PSD certificates for the four class operators, then rational endpoint arithmetic only.

## Proof of dimension-independent repetition

For one fixed entry put its single-run failure probability p_i at threshold t>0. Chebyshev gives `p_i≤v_i/t²`, and `Σ_i p_i²≤‖v‖₂²/t⁴`. The union bound over the three possible pairs of failed repetitions and then over coordinates yields the displayed median-of-three bound. At threshold `t=2Q₀uS` the D825 pointwise bound also gives p_i≤1/4. The binomial Chernoff bound for majority failure is `[2√(p_i(1−p_i))]^m`, with zero-probability cases interpreted by continuity. Its first four powers are at most `16 p_i²` and its remaining powers at most `(√3/2)^(m−4)`. Sum over i and substitute the ℓ₂ profile bound. This proof uses standard median and Chernoff steps, but globally controls the sum of failure probabilities without inserting a factor N².

The wrapper is prior [Malik–Becker RandABC](https://arxiv.org/abs/1905.07439), and iteration of positive conditional variance envelopes is standard. The result is a scoped, exact profile-contraction analysis of the pinned DPS48 scheme and its consequence for global max-entry confidence under this error model. It is not a new low-rank decomposition or a claim that arbitrary randomized fast algorithms have this property.
