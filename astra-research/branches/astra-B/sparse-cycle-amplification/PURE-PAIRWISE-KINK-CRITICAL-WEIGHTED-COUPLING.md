# A monotone weighted transport that cancels mixed-binade critical drift

This is a new foundational lemma toward the full unwrapped **mean-binade boundary** critical law. It does not follow from the flat-lattice critical result 3af968fa…, and no mixed-boundary uniqueness claim is made in this note. The defect of the naive W1 method is real: with one fixed lower half-integer input and an upper mate of biased parity, the expected local error need not vanish even if the mate's high digits are uniform. The following exact correction removes that defect and gives a stable high-spread coupling, without paying for differences between the two mate laws' upper parity biases.

Work in normalized upper ulps around the dyadic boundary count zero. The lattice is

    L = ((1/2)Z ∩ (−∞,0)) ∪ (Z ∩ [0,∞)),

and the autonomous tree operation F(x,y)=RN_L((x+y)/2) uses pre-round sign to select the fine (negative) or coarse (nonnegative) binade, nearest-even in that grid. Ignore outer binade failures when applying to the physical law; their marginal probabilities are exponentially small at fixed retained critical depths since the exact mean tends to 2 with positive distance from 1,4. The purely local lemma below needs no assumed global pairwise mean.

## 1. Phase correction of a fixed word against a broad physical mate

Set t(x)=sin(πx) for x<0 and t(x)=0 otherwise. Its nonzero values are alternating ±1 on the negative odd half-integers. For a law P put

    B(P)=E[(-1)^Y 1_{Y≥0}],     κ_b(x)=x−(b/2)t(x).

For |b|≤1 the coordinate κ_b is nondecreasing. If |b|≤.7, it is uniformly bi-Lipschitz on L: consecutive negative half-grid words differ by at least .15 after the transform, and positive integer neighbors are unchanged.

Suppose Y is a physical wide-count mate distribution from the boundary setting of a4062b9c… at size m. Write its count coordinate relative to the boundary as (S_m−2m)/(2m/H) and use chosen half/full grid counts when projected off the two root binades. Its exact macro Z=(Z_m−2m)/(2m/H) has standard deviation s≍H/√m, assume s≫1 and bounded or o(s) mean count, and the uniform discrepancy (2) of a4062b9c… is available. Concretely, the mate modulo eight in its stored grid can be replaced by a count with uniform high digits conditional on its arbitrary parity and its exact macro, in joint macro interval tests, at cost O(m^−1/20+s^−1/10) uniform over those tests. The true macroscopic interval signs may replace their bias-shifted versions at cost O(s^−c+m^−1/2) from the centered errors and anti-concentration. Fix any b'∈[-1,1]. Uniformly in the **fixed** x∈L, after using the physical discrepancy and anti-concentration,

    E κ_(b')(F(x,Y)) = [κ_(B(P))(x)+E Y]/2 + O(ε_s),
    ε_s = C(m^−1/20+s^−1/10).                            (1)

Here the linear term in Y itself is never phase-replaced. To prove (1), first replace only the binade decisions (the sign of Y and x+Y) by those determined by Z and x+Z. The centered error of the mate is O(1) in count units, and its mean error is uniformly O(1) by a4062b9c… §3. Buffer the two thresholds 0 and −x at width s^(1/2); the probability of crossing is O(s^−1/2+m^−1/2) by Chebyshev and Berry–Esseen, uniformly in x. All correction terms under consideration are bounded, so the resulting error is of that size. The phase calculations after freezing the two signs are piecewise constant in finitely many exact-macro intervals and mate low residues; apply the joint rectangle estimate. The phase reference is allowed to have any macro-dependent parity.

If the mate is lower, the expected local rounding error is zero conditional on x and the reference macro/parity: in the lower output chart half ties switch sign by advancing the mate one word of its *fixed-parity* half-grid (increment one upper unit); in the upper output chart the same facts are exactly the mixed-U quarter-grid transitions. If the mate is upper and x is an integer, the mean is likewise zero (lower result exact, upper tie sign balanced by the mate's next bit). The sole remaining case is x an odd lower half-integer and Y an upper integer. Write x=k/2, k odd. The pre-round value is (k+2Y)/4. On either result binade the local error is **the same literal residual**

    −(1/4) sin(πx) (-1)^Y.

At a quarter fraction the upper nontie result and lower half-tie result round in the same direction. This exact agreement across the result sign is what removes the mixed-binade problem. Averaging gives the correction −B(P)t(x)/4, with O(ε_s) error even on restoring the actual upper parity factor by the same joint interval test.

Finally E t(F(x,Y))=O(ε_s): in the lower output chart shift the mate by two upper units (even multiple of either mate grid, preserving its conditional parity); output moves by one upper unit, namely an even multiple of the lower output grid, flipping its t if nonzero. On the fixed lower-sign branch the low-residue program is exactly anti-periodic under this shift. The reference high digits conditional on parity are uniform modulo eight, enough for that finite test. The upper branch has t=0. This verifies (1) for any target metric coefficient b', independently of which b' is used at the next level.

## 2. Symmetrize replacement order to cancel differing upper parity biases

Let (X,X') be any coupling of two broad actual laws P,Q and (Y,Y') an independent copy. Use the same leaf coupling throughout subsequent recurrences. Denote by b̄=(B(P)+B(Q))/2 and let b' be any chosen coefficient in [-.7,.7] for the output law. Then

    E|κ_(b')(F(X',Y'))−κ_(b')(F(X,Y))|
       ≤ [1+C(ε_P+ε_Q)] E|κ_(b̄)(X')−κ_(b̄)(X)|.      (2)

To prove this couple through each of the two replacement orders, bound by their triangle sums, then **average the bounds**. Each coordinate comparison is averaged once against a P mate and once against a Q mate. With a fixed mate law and fixed x,x', monotonicity makes the expected absolute difference a signed difference of the expectations in (1). When x=x' it is literally zero, so the additive phase approximation costs only O(ε) times the probability of a disagreement. Since the charts are monotone and linear in b, averaging the two leading absolute displacements is exactly the displacement in the b̄ chart; the signs of both differences are determined by x'−x. This cancels any direct |B(P)−B(Q)| cost. The minimum lattice spacing and bi-Lipschitz coefficient of κ_(b̄) bound the disagreement probability by a fixed constant times the incoming weighted displacement. Combine the two coordinates and the factor 1/2 to get (2). The absolute convention for x=x' is necessary; using additive phase error at every subtree would give no stable coupling.

In a fixed critical window with m=w/2^D and s≍λ·2^(D/2), the product of the factors in (2) over **wide** levels is bounded at fixed λ, uniformly as the number of wide levels grows: s^−1/10 is summable geometrically and the m error disappears in the successive limits. The remaining levels have bounded count at each λ, and ordinary nearest averaging on L has finite Lipschitz factor (consecutive word spacings at least 1/2). At broad spreads B(P),B(Q) are ≤.7 in absolute value via Gaussian macro approximation and the exact boundary tuning, so all weighted and unweighted W1 norms are uniformly equivalent. Thus an absolute W1 **entrance** law for broad critical-boundary counts, if proved, will transfer exactly as in the flat theorem, with the original coupling retaining the average of frontier words as a proxy for the exact macro. This lemma alone does not provide that entrance law, a limiting signed bias at finite λ, or a full spectral transfer.
