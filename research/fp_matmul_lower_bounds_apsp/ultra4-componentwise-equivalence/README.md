# Componentwise floating-point matrix multiplication and exact max-plus
     
Fix 0<ε≤1/2. For ordinary signed matrix multiplication, require an algorithm to return a floating matrix Ĉ with
     
    |Ĉ_ik − (AB)_ik| ≤ ε (|A||B|)_ik      for every output.
     
Store each nonzero input by its sign, binary significand, and a **compressed signed integer exponent**. Exponent extrema may be far apart; operations on their bit representations are charged. Use unbounded exponents in the mathematics, or a software format wide enough for all represented exponents. The result is not about ordinary IEEE binary16/32/64, where the exponent range is a fixed machine constant.
     
Under these conditions, at any fixed positive tolerance, ordinary componentwise matrix multiplication and exact integer max-plus matrix multiplication are **randomized fine-grained equivalent up to logarithmic overhead**. The first direction needs only one call on nonnegative floating matrices of binary significand one. The converse uses O(ε^−2 log(mp/ρ)) exact integer max-plus calls and succeeds simultaneously for all outputs with probability at least 1−ρ. It handles arbitrary signed inputs and exact structural zeros. No fixed arithmetic circuit, restriction on using scaling, or independent rounding-error assumption is involved.
     
For polynomially bounded integer exponents, the weight words remain O(log N) bits when N bounds the dimensions and 1/ρ is polynomial in N. Consequently, obtaining a truly subcubic algorithm for this ordinary componentwise task would give one for integer-weighted all-pairs shortest paths, with the same deterministic/randomized distinction in this direction. Conversely a truly subcubic max-plus algorithm gives a randomized truly subcubic componentwise algorithm at fixed tolerance. This is a reduction, not a subcubic algorithm for either open complexity task. The ε^−2 overhead matters when the requested tolerance decreases with dimension.

See the [prior-art screen](PRIOR-ART.md) for the limits of the contribution: the forward exponential encoding and the scalar perturbation estimator are both known; only the full matrix batching/word-model formulation is a candidate contribution.

## 1. One nonnegative ordinary product recovers exact max-plus

Let X and Y contain arbitrary signed integers or −∞. Set M_ik=max_j(X_ij+Y_jk). Choose K such that 2^K>3n, where n is the inner dimension. Encode X_ij as A_ij=2^{K X_ij}, with −∞ encoded by zero; similarly encode Y as B. The entries are represented by a one-bit significand and an integer exponent, not by explicitly expanding enormous integers.

If M is finite, then

    2^{K M} ≤ (AB)_ik ≤ n 2^{K M}.

A componentwise relative ε≤1/2 estimate satisfies

    2^{K M} ≤ 2 Ĉ_ik ≤ 3n 2^{K M} < 2^{K(M+1)}.

Read the binary exponent of 2 Ĉ_ik, divide by K, and floor (including for negative exponents). The result is the exact integer M. When M=−∞ the componentwise guarantee forces Ĉ=0, which decodes to −∞. This works even if the approximation algorithm uses arbitrary data-dependent exponent operations, adaptive branches, or an exact routine internally. A constant-factor estimate with known two-sided factor similarly suffices after a larger K and a known exponent offset.

For APSP, negate finite weights to switch from max-plus to min-plus, allow zero-weight self-loops, and repeatedly square the edge matrix in min-plus. After ⌈log₂(N−1)⌉ products it gives distances on graphs with no negative cycles, because every shortest finite distance is attained by a path with at most N−1 edges. Weights remain polynomially bounded if the original weights were. For a randomized product with a simultaneous bounded-error guarantee, per-call repetition and majority of the decoded exact integer matrices gives the desired confidence before composing the calls. None of these reductions asserts the corresponding lower bound unconditionally.

## 2. Max-stability makes the reverse reduction possible

For one output of a nonnegative product, let w_j=A_ij B_jk and S=Σ_j w_j. Write

    G = −log₂(−ln U),            U uniform on (0,1).
    F_G(g) = exp(−2^(−g)),       g0 = −log₂(ln 2).

Let G_j be independent copies for each inner position, and drop indices with w_j=0. When S>0,

    Pr[max_j(log₂ w_j+G_j) ≤ z]
      = Π_j exp(−2^(log₂ w_j−z))
      = exp(−S 2^(−z))
      = F_G(z−log₂ S).

The location of a maximum sample is therefore exactly log₂ S, shifted by a common noise distribution of median g0. For a fixed draw, add G_j to row j of the logarithmic B matrix and take a single max-plus product with logarithmic A. The same noise vector serves **every** output; only independence across j within one draw and across draws is required. Different outputs can be arbitrarily correlated. At S=0, all samples are −∞ exactly.

Take medians across draws per output, then subtract g0. This estimates the log-sum, not its largest term. Terms arbitrarily far below the largest do not need to be materialized or iterated by exponent level.

## 3. Finite random bits, integer oracles, and a uniform error bound

Let Q be a power of two ≥128/ε. For a positive floating value a=2^e v with 1≤v<2, encode its logarithm as

    L(a) = Q e + rounded_grid(Q log₂ v),     L(0) = −∞,

with |L(a)/Q−log₂ a|≤1/Q. The integer exponent is used directly. Only the bounded mantissa needs a numerical logarithm. This avoids computing e·ln 2 to precision that depends on the exponent's **value**.

For the noises, draw U uniformly from the 2^B dyadic midpoint values (d+1/2)2^−B, using B random bits, with B=⌈log₂(64n/ε)⌉. Its CDF has discrepancy at most 2^−B from continuous uniform. Since G is increasing in U, the same discrepancy holds for each noise. The probability of a maximum below any z is a product of at most n CDF values. Telescoping the product on [0,1] bounds its CDF discrepancy from the ideal maximum by n 2^−B≤ε/64. This argument includes rare endpoints of the discrete distribution; no infinite-precision random sampling or tail conditioning is needed.

Round each discrete noise to the same grid with error at most 1/Q. Each integer max-plus output divided by Q differs from the corresponding unquantized discrete-noise maximum by at most 3/Q (two input log encodings, one noise). Medians preserve this deterministic max-norm bound. Compute g0 to another 1/Q.

For |g−g0|≤1/2, put x=2^−g. Then x∈[2/5,1] and F'_G(g)=ln(2) x exp(−x)>1/8. Indeed x exp(−x) is increasing on [0,1], ln 2>2/3, and exp(−2/5)>3/5. Put h=ε/4. The continuous CDF has a gap ≥ε/32 above and below its median at ±h. The finite noise CDF still has gap ≥ε/64. Thus with T independent draws (T odd),

    Pr[|median − (log₂ S+g0)|>h] ≤ 2 exp(−T ε²/2048).

This follows directly by applying the Bernoulli Hoeffding bound to each tail count. Choose T≥2048 ε^−2 ln(8mp/ρ), round up to odd, and take a union bound over all entries of the four signed blocks described below. With probability ≥1−ρ both tails are controlled simultaneously, and the final logarithm error is ≤ε/4+4/Q≤9ε/32. The relative error of exponentiating this number is at most 9ε/32, since |2^z−1|≤|z| for |z|≤1/4 (here ε≤1/2). No independence among output entries is used.

To recover an ordinary floating value, split the log estimate into its integer and fractional parts, exponentiate only the fractional part, then store a significand with unit roundoff at most ε/64. It is enough to evaluate the bounded exponential to relative ε/64 before this rounding. The resulting positive estimates have relative error <ε/2. Computing logarithms and the bounded exponential to a stated number of bits takes time polynomial in the relevant bit lengths and target precision bits, using normalized Taylor series or certified rational bounds. For the discrete noises, 2^(−B−1)≤U≤1−2^(−B−1) implies −log₂((B+1)ln 2)≤G≤B+1, so only O(log Q+log(B+1)) additional bits are needed to express a noise grid word.

If an integer max-plus routine does not accept −∞, let D bound the magnitudes of its finite integer inputs on that call and substitute −(4D+1). Every valid sum is ≥−2D; any sum using the sentinel is <−2D. Detect and return −∞ on that side of the threshold. Neither conversion expands a number according to its exponent's magnitude.

## 4. Signed matrices and compressed final summation

Write A=A⁺−A⁻ and B=B⁺−B⁻, with both pieces nonnegative. One oracle per sample suffices for all four pairs: stack A⁺ over A⁻ and concatenate B⁺ with B⁻. Blocks have dimensions 2m×n times n×2p. At each output combine the four estimates with signs +,−,−,+. Their exact magnitudes sum to (|A||B|)_ik. Independent of cancellation in AB itself, each positive estimate's relative error <ε/2 contributes total signed error <ε(|A||B|)_ik/2. If the denominator is zero, every block is exactly zero and no statistical step changes that.

Combining four compressed numbers need not align an enormous exponent gap. Drop terms smaller than (ε/64) times the largest estimate; the total dropped magnitude is ≤(ε/16) times that largest, at most (ε/16)(1+ε/2)(|A||B|)_ik. Align the rest at the largest exponent: their exponent spans are O(log(1/ε)), so bounded-length integer addition suffices. Round the signed sum once to unit roundoff ≤ε/64; this adds at most (ε/64)(1+ε/2)(|A||B|)_ik. Together with the positive-block error the result satisfies the stated componentwise tolerance. This final rounding need not have small *relative-to-AB* error when the exact AB entry nearly cancels; that is not the accuracy criterion.

Thus a bound T_MP(N,b) on exact integer max-plus for word length b gives a componentwise randomized bound of O(ε^−2 log(mp/ρ)) max-plus calls on essentially the same exponent-word size, plus near-quadratic work per draw for fixed tolerance and word size O(log N). The sample bound is deliberately conservative; the saved fixtures are correctness and scope demonstrations, not empirical proof of the probability bound or a speed comparison.

## Local reproducibility

Run `sh replay_all.sh`. The standard-library replays exercise both directions with exact integer operations and explicitly bounded transcendental approximations. The hard-side replay covers 45,325 finite and 1,331 zero support cases exhaustively, then 502 more around integer exponents of magnitude 10^100 without constructing the corresponding powers. Endpoint checks cover the entire admissible approximation interval, not just one floating output. The signed converse uses three matrices with exponent magnitudes on the order of 10^48, including balanced large exponents, unbalanced terms, and dense tied magnitudes. At tolerance 1/16, the three exact interval certificates give worst componentwise errors respectively <0.02354, <0.02880 and <0.02110, preserving ten required structural zeros. These are seeded tests with 4,097 draws, not estimates of a universal reliability threshold. The analytic probability result above does not rely on these seeds or on native floating-point transcendental functions.

Every sampled log and recovered significand is enclosed by directed integer fixed-point intervals; 266 independent high-precision decimal probes cross-check the interval pipeline. Verification of signed reference values aligns only bounded exponent differences and encloses all omitted tails in an exact rational interval. The replays also check 96 fixtures for the separate [optimal diagonal scaling limit](DIAGONAL-CEILING.md).
