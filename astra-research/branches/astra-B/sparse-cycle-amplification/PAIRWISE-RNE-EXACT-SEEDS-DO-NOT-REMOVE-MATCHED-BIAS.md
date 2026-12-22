# Exact base blocks do not remove the pairwise bias: a matched seed-ratio lower bound

Let r be the dyadic block size in a dense dot implementation that accumulates each block of r products **exactly**, rounds the block once, then combines block results by ordinary balanced nearest addition. There are **fully iid identical nondegenerate positive one-binade operands**, for both matrices, on which the error is Ω(log(w/r)) root ulps at widths w/r=2^(12+261j), j→∞, with p≈2 log₂ w. This matches the upper tree's O(log(w/r)) deterministic depth order, even after charging only one rounding per ideal exact block. The same input law breaks both global tie parities simultaneously. The dense error has leading coherent norm n μ_j in root ulps (up to 1+o_P(1), μ_j=Ω(log(w/r))). The bound holds even when r grows with w subject to this size relation; the distribution and precision are selected for the experiment.

The proof also covers r=2 when each two-product block is formed by one ordinary rounded product and one correctly fused multiply-add, for either fixed product order. It does **not** cover sequential FMA, an exact final accumulator, or arbitrary hybrid internal algorithms: the lower bound is for ideal exact seeding or the specified leaf-pair FMA followed by the remaining ordinary nearest tree.

## 1. Uniform initial traps for every seed size

Use the positive integer offsets and exact products of ecb11c9d…. A factor with offset X is stored as 1+X/H. Leaf product in H-units is exactly H+X+Y+XY/H. Assume factor offsets ≤D/2 and H≥2D², so each cross term is in [0,1/8] H-units. For a block of r, the rounded average counter minus H is
 
    RN_parity((Σ (X_i+Y_i) + Σ X_iY_i/H)/r),

with either global tie target in effect. Physical rounding a block sum and dividing by its dyadic size gives the same one-binade average quantizer (sum exponent scales by r). For the proof all arrows considered are ordinary normal, and one may use dyadic scaling to interpret the averaged output; no requirement that an enormous unnormalized hardware sum be representable.

Initialize the one-factor offset law as Bernoulli(1/4) on {0,1}. Then S=Σ(X_i+Y_i) is Binomial(2r,1/4), mean r/2 and variance 3r/8. The baseline cross contribution to the average is ≤1/H<1/r, since H≫r for the sizes we use. For even r, if S<r/2 the rounded counter is 0, if S>r/2 it is nonzero, and counter 2 can occur only if S≥3r/2. For r≥4, both tail sides about the mean have probability at least 3/52. In fact for the centered T=S−r/2 with variance σ², Hölder gives E|T|≥σ³/(E T⁴)^(1/2), E T_+=E|T|/2, and Cauchy–Schwarz yields P(T>0)≥1/[4(3+1/σ²)]≥3/52, using the elementary fourth moment E T⁴≤3σ⁴+σ² for independent Bernoulli sums. The same holds for the negative side. Hoeffding gives P(S≥3r/2)≤exp(−r)<1/50. Hence each seed law is supported on {0,1,2}, with P(0)≥1/20, P(0)≤49/52, P(2)≤1/50.

For r=1 the cross term cannot change the rounded integer count, so (P0,P1,P2)=(9,6,1)/16. For r=2, seed 0 occurs at least on S=0, seed 2 only on S≥3, so P0≥81/256, P0≤189/256, P2≤13/256. These inequalities also hold when the first two products are fused as specified: only one of the two small cross terms is retained and neither the S=0 nor the strict grid comparisons can change.

With ties-even, the law is stochastically bounded above by (1/20,93/100,1/50) when r≥4 and (3/10,63/100,7/100) when r=1,2. The exact nearest-average law map is monotone under stochastic dominance. In twelve upper levels both these envelope distributions have second moment about q=0 below 1/16 (exact three-state recurrence certificate in the replay), so every baseline does too. With ties-odd, the two nonpreferred endpoint masses simply square, so the second moment about q=1 after twelve levels is ≤2(49/52)^(4096)<1/16. Thus for **D₀=1024r** we have both initial traps at width 4D₀=4096r, uniformly in r and in the compatible precision.

## 2. A seed-aware influence lemma and the same amplification

The rare-tail bridge of ecb11c9d… changes operand flags independently, with D=2^261 D₀, B=4 D₀·2^256, S_upper=32 (number of B-blocks at width N=4D), and replacement η=1/(64D) per operand. Use the same exact-seeding rule r in the baseline and changed tapes, with r dividing B. A single flag changes the exact product in H-units by at most D/2+1/8. In a seed of r products a change Δ to one raw term moves the rounded average by at most Δ/r+1 (two rounding residuals bounded by 1/2). Propagating through the rest of the B block by nearest pairwise averages costs a total influence at most

    (Δ/r+1)·r/B + 2(1−r/B) = Δ/B + 2−r/B ≤ D/(2B)+2.
 
This holds also for the specified FMA pairs: if the changed factor belongs to the separate rounded product, its rounded count changes by at most D/2 exactly (the cross term was below half an ulp); if it belongs to the fused raw product, the bound is D/2+1/8. A second flag on the same pair or product is handled successively. Hence the coefficient 19/16 and the single-defect disappearance estimate of ecb11c9d… remain valid. The baseline occupancy count is still independent of flags. The two traps at q=0 and q=1 remain below second moment 1/16 at the new 4D. The exact main linear expectation μ=2 E X rises by at least 1/128 per scale; the residual cross term remains bounded by 1/8 and nonnegative. No estimate of the early exact-based rounding errors beyond local seed influence is taken from the ordinary-product case.

Iterate j bridges with D_j=1024r·2^(261j), H≥2D_j² fixed for that whole construction, and w=4D_j. Then μ_j≥j/128, and either global tie choice yields final expected counter within 1/4 of its low preferred q in the stated width. The true stored sample average correction is bounded by 1/8 above the average of X+Y. Variance of the latter is ≤μ_j/4 as before, so with probability ≥7/8−1/μ_j **both** outputs on the same operands differ from the correctly rounded sample average by at least μ_j/2−3/2 ulps. Its bias against the exact sample average has magnitude ≥μ_j−5/4. The phase no-cross special case needed for ordinary multiplication is not needed inside an exact seed; the bounded true cross is explicitly retained.

## 3. Dense consequence and scope

As in ecb11c9d… §3, each entry error E_ij in root ulps satisfies E[(E_ij+μ_j)^2]≤C(μ_j+1). The bound on variance of exact counts uses independent lanes for a fixed entry, not independence of the different outputs. Frobenius control shows ||E+μ_j J_n||₂/(nμ_j)→0 in probability, for both global policies simultaneously. Thus the leading coherent error is the same phenomenon after exact base accumulation and even after the specified paired FMA. An exact whole dot (r=w) has no remaining ordinary upper stages and falls outside the lower family.

No claim for generic random inputs, cancellation, all masks, exact rank or timing. The construction permits r→∞ but the law explicitly changes with r,w,p; no precision-independent counterexample across formats is implicit.

## 4. Replay

Run python3 verify_pairwise_rne_exact_seeds_do_not_remove_matched_bias.py. The replay verifies exact stochastic-envelope moments after twelve levels, baseline seed CDF bounds on finite dyadic cases, literal seed and fused-pair perturbation inequalities, and symbolic scale ratios. It does not enumerate the enormous theoretical w values. The proof of the rare-tail bridge uses the earlier exact moment constants, not the numerical seed diagnostics.
