# Tie-to-even is variance-optimal on an exactly seeded balanced binary tree

For the positive stored-data procedure in BLOCK-SEEDED-PAIRWISE-RNE-PARITY-LIMIT.md (source SHA 2362c35f…), replace the upper tree's tie targets with arbitrary local parity choices: at each node use nearest with either ties-to-even or ties-to-odd, and choose that target using its own children's already revealed low-bit transcripts, before their next fair sum bit. Disjoint subtrees cannot share data or randomness (a fixed common random seed may be conditioned on before all operations). The all-even tree minimizes the **finite-height mean squared error and variance** among all such policies in the ideal seeded residue model. The same holds for any choice of one target per level, including all odd. For the actual stored procedure the gap to the optimal policy in this class is o(1) root ulps squared under the stated seed coupling, uniformly over policies. The limiting optimal variance is (√2−1)/2. This is not a claim for error-dependent directed tie signs, globally communicating policies, or unseeded pairwise summation.

## 1. Complete local state; a potential independent of alignment

For each subtree let V be its total normalized error variance in its own root ulps, including or excluding the base-leaf residual consistently; let x=2|Pr(output odd)−1/2|. Changing the policy's root target to its opposite on every tie flips the sign of that deviation without changing its own V or x. At height zero the identical seed law supplies fixed initial parity sign and a common V.

The higher bits of each counter are uniform conditional on its parity and all errors below, by the exact low-digit argument in 2362c35f… §2, where the transcript includes the local target choices and any independent random inputs to those choices. A target fixed conditional on this transcript is still just a choice of one of two mutually opposite lookups of the next fair sum bit. After revealing that bit/rounding residual the unused higher output bits are still uniform; no extra digits are exposed by the policy. On nonties output parity is fair. Consequently the direct error is centered conditional on the child transcripts, with conditional variance 1/4 at a tie. Children are independent. If their parity deviations are aligned, put ε=1; if oppositely signed put ε=−1 (the sign is immaterial if one is zero). The exact update for all the local policies is

    T = Pr(tie) = (1−ε x1 x2)/2,
    x' ≤ T,
    V' = (V1+V2+T)/4.

The x' bound follows from fair parity on nonties; it is attained by choosing a single target on every tie. A tie policy that sees the next fair bit but uses fresh independent coins and has conditionally fair error sign gives no further cases: the joint law of that bit and the sign has fair marginals and is a mixture of the two opposite deterministic lookups, with mixing weight depending only on the already revealed transcript. This version still may not consume additional higher digits.

Introduce F=V−x²/4. For a saturated target x'=T (we justify the reduction in §2), the update has the sign-independent form

    F' = (F1+F2)/4 + 1/16 + (x1²+x2²−x1²x2²)/16.

Cancellation in x'−(x')² uses ε²=1. The identities also hold when an identical base residual is included in V: conditional high-bit uniformity can include that residual, and disjoint seed leaves are independent.

## 2. A closed class of terminal objectives

Let the terminal objective be F+φ(x²), where φ is twice continuously differentiable on [0,1] with 0≤φ'≤1/4 and φ''≤0. We prove by height induction that using the same tie target throughout each level is optimal for every such objective. The exact variance objective is the endpoint φ(z)=z/4.

For fixed children x and F, the parent terminal objective is V'−(x')²/4+φ((x')²), nonincreasing in (x')². Thus replacing any local policy at that parent by a constant parity target, giving x'=T, never increases the objective. Having made that replacement, aligning their parity deviations minimizes the parent's x' without changing F'. Alignment can be forced by changing the target at just one child root, with no change to that child's x or F. If the children are the fixed base leaves, their deviations are already aligned. All feasible child magnitudes and potentials otherwise come from identical copies of the same height and seed law.

In the aligned parent objective all nonseparable dependence on the two magnitudes is through t=x1x2 and

    G(t) = −t²/16 + φ((1−t)²/4).

For 0≤t≤1, G' = −t/8−(1−t)φ'/2≤0 and G'' = −1/8+φ'/2+(1−t)²φ''/4≤0, with φ derivatives evaluated at (1−t)²/4. The arithmetic-geometric mean inequality followed by concavity gives

    G(x1x2) ≥ G((x1²+x2²)/2) ≥ [G(x1²)+G(x2²)]/2.

All other terms are sums of single-child functions. Thus the aligned mixed pair has objective no smaller than the average of the aligned duplicates of its two children. Those duplicate choices are both feasible, so an optimum exists among duplicated children. Put z=x_child². The objective for that pair equals a constant plus one half of F_child+φ̃(z), where

    φ̃(z) = (2z−z²)/8 + 2φ((1−z)²/4).
    φ̃'(z) = (1−z)(1/4−φ'((1−z)²/4)).
    φ̃''(z) = −(1/4−φ') + (1−z)² φ''/2.

Therefore φ̃ stays in the same class. Apply induction to the child to get a same-per-level policy and duplicate it. Conversely every same-per-level policy has the aligned magnitude recurrence and the same V and x at each height; at the top the choice of parity target has no effect on objective. This proves all-even optimal without claiming uniqueness, and without assuming mixed-child descendants achieving the same V have the same x.

## 3. Physical transfer and scope

The event keeping the physical tree in its predicted binades, and the total variation bound on the disjoint seed residues, are independent of which fixed tie-to-nearest target is selected. On the good event the same dyadic residues reproduce every operation. On failure, generic positivity and unit roundoff bound the normalized error by O(L+1), uniformly over admissible policies. The superpolynomial failure probabilities from 2362c35f… therefore give a uniform o(1) difference in first and second moments, so minimization transfers without interchanging an uncontrolled infimum and limit. The strict qualification is finite-height equality in the ideal model, asymptotic optimality in the actual seeded model; rare physical binade anomalies can break exact finite-height equality.

No claim for an arbitrary tie rule whose signed bias depends on the lower transcript or whose target is allowed to see unresolved higher digits, data-dependent cross-subtree choices, unequal child ulps, directed rounding, or minimum tail probability. The primary numerical-summation references already compared in 2362c35f… analyze general computation trees, but no optimum claim for this two-action parity feedback objective is needed from them.

## 4. Replay

Run python3 verify_pairwise_rne_even_tie_variance_optimality.py. Exact rational DP compares every reachable (x,V) state through height five against the all-even state, for three different seed biases. The same check tests a quadratically concave terminal potential in addition to the variance objective. A separate exact DP allows both parent parity choices to depend on the pair of child parities, already a strictly more expressive adaptive subclass, and tests three seed biases through height four. Exact half-step recursions are checked separately over residue counters; no measured performance claim.
