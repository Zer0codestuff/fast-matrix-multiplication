# A sharp golden-ratio exponent for rare wrong-word excursions

Use the physical input model and the certified two attractors of 1732a566…. Fix H sufficiently large, put m0=64H², and take w=m0·2^j. Use either ordinary nearest-even additions or the same addition tree with exact addition midpoint preference odd, with both multiplying in ordinary nearest-even precision. Translate the normalized computed output to count K_j relative to its certified attractor (wrong even word for ordinary, correct adjacent word for odd); units are the upper ulp Δ=2w/H. Let p_j=P(K_j≠0). There exist absolute positive c,C and H0 such that, uniformly for H≥H0 and all sufficiently large j,

    exp(−C φ^j) ≤ p_j ≤ exp(−c φ^j),      φ=(1+√5)/2.

Equivalently the exponent in −log p_j versus w/H² is exactly log₂φ ≈ 0.69424, not merely the previous rare-defect bound with stretched double-exponential in √j. Moreover E K_j² satisfies the same upper type bound. This is a rare-excursion statement within the subcritical basin in the ideal exponent model; it does not claim that every individual draw rounds correctly, nor that φ is a universal parameter for other input distributions/rounding modes.

## 1. Optimal deterministic defect-energy inequality

In either translated lattice define ψ(0)=0, ψ(±1)=1 and ψ(k)=|k|−κ for |k|≥2, κ=2−φ. All other representables with half-integer coordinates are far from zero once H≥128, so these exhaust the required cases. Let F(x,y) denote the exact normalized nearest-even-in-the-translated-local-chart operation. Even for the odd physical policy this local chart is even around zero, and no global parity conjugation across the remote kink is needed. The absolute real deviation from (x+y)/2 is ≤1/2 for all valid x,y there. We claim

    ψ(x)+ψ(y) ≥ φ ψ(F(x,y)).                              (1)

For t=|x|+|y|≥6 and both inputs of magnitude at least 2, the difference is bounded below (when output magnitude≥2) by

    t(1−φ/2) + κ(φ−2)−φ/2 ≥ 1−φ/2 >0.

The bound uses |F|≤(t+1)/2, holds for all larger t by monotonicity of the affine lower bound, and outputs 0 or ±1 are easier than this case. If exactly one input has magnitude ≥2 and the other has magnitude 1, use t−κ for input energy; the lower bound is t(1−φ/2)+κ(φ−1)−φ/2≥0 already at t=3. If one input is zero and the other has magnitude≥4 the same lower bound applies; the other magnitudes 1,2,3 go respectively to 0,1,2 and check ψ directly. If both nonzero inputs have magnitude 1, their average rounds to a count at most 1 in magnitude. The cases both magnitudes≥2 with t<6 are the integer pairs 2,2 and 2,3, for which rounding gives magnitude≤2. All small-argument conclusions use the exactly flat chart around zero, so binade changes do not enter. This proves (1).

The chain F(2,0)=1 and F(2,1)=2 shows the constant φ cannot be increased by any energy of this form, or indeed any nonnegative defect energy with positive weights at 1 and 2: if its contraction rate were γ then ψ(2)≥γψ(1) and ψ(1)≥(γ−1)ψ(2), forcing γ(γ−1)≤1. This obstruction also appears in the actual probability lower bound, not only in the proof technique.

## 2. Upper bound without prefactor accumulation

The previous argument 7337aae0… gives p_j≤exp[−exp(c√j)] and uniform centered sub-Gaussian tails in the subcritical basin. This permits an entry into an arbitrarily sharp pointwise exponential envelope, as follows. Fix a very large **constant** j0. For 0<|k|≤j0, the existing rare-defect bound makes P(K_j0=k)≤exp(−30 ψ(k)) after enlarging j0, uniformly in H. For |k|>j0, note the output count K_j0 differs from the exact real average of its 2^j0 starting count words K_0 by at most j0/2 deterministically: each level of averaging has average direct error at most a half upper ulp. Those starting words are iid, uniformly centered sub-Gaussian and have bounded mean. If |K_j0|>j0, the starting average lies at least |K_j0|/3 from its mean for sufficiently large j0. The independent-seed exponential bound therefore gives P(K_j0=k)≤2 exp(−c 2^j0 k²)≤exp(−30 ψ(k)) after enlarging j0 again. This works even though the distant binade cutoff grows with H, since the argument uses exact positive normalized averaging and a universal error envelope. For zero use P≤1=exp(−30 ψ(0)).

Suppose P(K_j=k)≤exp(−A_j ψ(k)) for every k. Take A_(j+1)=φ A_j−8. For output z≠0, we can sum the exact independent-child probabilities and split their exponent:

    Σ_(F(x,y)=z) exp(−A_j(ψ(x)+ψ(y)))
      ≤ exp(−(φ A_j−8)ψ(z))
           · Σ_((x,y)≠(0,0)) exp(−(8/φ)(ψ(x)+ψ(y))).

Here apply (1) only to the factor A_j−8/φ, positive throughout. The final sum is <1 uniformly on all physical count lattices: bound by the full half-integer grid, assigning energy 1 to the fictitious magnitudes 1/2 and 3/2 if needed, and geometric summation shows Σ_{k≠0} exp(−(8/φ)ψ(k))<.045, hence the pair sum ≤(1+.045)²−1<1. Thus the pointwise envelope persists. Starting from A_j0=30>8/(φ−1), solve the affine recurrence; A_j≥c φ^j with a fixed constant. Summing the pointwise bound on L, with or without k² weight, proves the upper claims. Introducing the additive −8 in the exponent rather than losing a fixed multiplicative rate preserves the sharp φ base.

## 3. Positive Fibonacci atoms and the lower bound

The Gaussian-compensated positive-count certificate of 1732a566… is extended by a read at stage D−6, not by a different fitted model. The same starting D=32 comparator and same high-stage W1 continuation enclosure are propagated only to the ratio scale λ=1 (the root scale six physical doublings before λ0=1/8). For both physical policies, the certified limiting mass at count 0 exceeds 1/2, and the masses at a matched pair of counts exceed 1/1000: use negative counts −1,−2 for ordinary and positive counts 1,2 for odd in the corresponding translated charts. The certificate uses the point-mass indicator, 1-Lipschitz on the **flat integer** count (outer-binade probability→0 at this critical scale). It does not derive small positive probabilities by subtracting near-zero CDFs in floating point. Actual physical probabilities have these positive limiting lower margins by unwrapped critical convergence.

At all sufficiently large H the three exact physical two-input transitions are valid in the chosen local chart:

    (0,0)→0,      (0,2sign)→sign,      (sign,2sign)→2sign.

Consequently over the six physical doublings to λ0 the three relevant masses remain uniformly bounded below by some fixed positive constants (repeatedly multiply two lower bounds and take both input orders where distinct). At λ0 and all later j the basin ensures P(K_j=0)≥1−1/11. Let a_j,b_j be minus logs of the respective two defect masses. The same literal transitions give

    a_(j+1) ≤ b_j −log(2 P(K_j=0)),
    b_(j+1) ≤ a_j+b_j−log 2.

In particular the vector is dominated by the nonnegative Fibonacci recursion (or by that recursion with any fixed nonnegative additive constants). Its spectral radius is φ; both entries grow at most C φ^j, with C uniform in H from the seeded lower bounds. Thus p_j≥exp(−C φ^j), matching the upper exponent. This proof deliberately seeds before the defect probabilities become too tiny for the final critical W1 radius to resolve them.

## 4. Dense consequence and scope

Since each entry shares the same bound, a union over all n_A n_B entries gives that the entire computed output is the constant attractor word with probability at least 1−n_A n_B exp(−c (w/H²)^(log₂φ)). The sufficient condition log(n_A n_B)=o((w/H²)^(log₂φ)) requires only polylog separation for a polynomial number of outputs. No independence of different entries is asserted for this union. Conversely the min(n_A,n_B) disjoint matching of output positions is **exactly independent**, because they use disjoint operand rows and columns. If log min(n_A,n_B)≫(w/H²)^(log₂φ), this matching contains a defect with probability→1 by the lower bound. Between these sufficient regimes the exact extreme-value threshold (including the constants and shared-endpoint rare dependence) is open. The two singular scales of 7337aae0… follow with the sharper exponentially small computed deviation estimate from this law.

Reproduction: certify finite Q(φ) energy cases and seeded exact point-count lower bounds with verify_pure_pairwise_subcritical_golden_ratio_defects.py. It reuses the already independently Arb/FLINT-audited positive fixpoint protocol for the initial Gaussian comparator, but reads its earlier state before the mass is too small; analytic attenuation never counts on an unresolved microscopic leaf phase.
