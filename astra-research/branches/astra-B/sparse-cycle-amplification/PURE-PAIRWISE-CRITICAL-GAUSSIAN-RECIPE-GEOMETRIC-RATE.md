# The critical Gaussian-start critical law has a geometric depth certificate

This is a numerical-certification supplement to the critical **interior** flat-lattice limit in 3af968fa…, not evidence for the analogous mixed-binade critical law. For mean count μ and root spread s_0=λσ/2>0, take Q_s to be N(μ,s²) rounded to independent odd parity with probability q_*=(2−√2)/2, otherwise even; rounding on a chosen parity means nearest in that parity class. Put s_D=s_0·2^(D/2). The joint comparator of 3af968fa… (D levels of exact integer nearest-even averaging from Q_(s_D), together with the average of those starting integer words) approaches its limit in W1 at rate O_(s_0)(2^−D/2). This supplies a reproducible rapidly converging description of the unwrapped critical law; the constant is upper-bound, not an optimal convergence-rate claim for the **physical** p/w sequence.

## 1. One-scale approximate Gaussian/parity closure with absolute count error O(1/s)

For s≥1 let G1,G2 be independent N(μ,2s²) and let β1,β2 be independent parity selections with law q_*. Condition first on the two parity selections. Let A=Q_(β1)(G1) and write `e(x)=Q_(β1)(x)−x`, a bounded mean-zero period-two function. Then

    A+Q_(β2)(G2) = Q_γ(A+G2),   γ=β1+β2 mod 2.

This identity uses integer translation including parity relabeling, and holds outside null Gaussian ties. The law of this sum is within C/s in W1 of Q_γ(G1+G2). To see it, compare their real CDFs before rounding on the single common parity via the shifted Gaussian:

    P(A+G2≤t) − P(G1+G2≤t)
       = −∫ e(x) f_1(x) f_2(t−x) dx + a Taylor remainder.

Here f_i are the two Gaussian densities. Summing the absolute remainder over the one-parity CDF thresholds costs ≤C/s since |e|≤1 and `∑_{k} |f_2'(2k+v)|≤C/s` uniformly in the translate v (use total integral and variation). For the main term integrate e by parts using a bounded primitive thanks to its exact zero period mean. At a fixed t this gives an absolute bound by a constant times

    ∫ (|f'_1(x)| f_2(t−x) + f_1(x)|f'_2(t−x)|) dx.

Summing at the same thresholds gives O(1/s) by `∑ f_2(2k+v)≤C`, `∑ |f'_2(2k+v)|≤C/s`, and `||f'_1||_1≤C/s`. Multiply by the step size 2 in the discrete W1 CDF formula. This compare is valid after conditioning on either parity; it does not approximate the sum by treating the individual leaf errors as independent of G1,G2.

Apply k↦RN_even(k/2) to this coupled integer sum: the map is 1-Lipschitz on the integer lattice because adjacent lattice inputs map to equal or neighboring integer outputs (monotone). For γ=1, Q_γ(G1+G2)/2 is rounding G=(G1+G2)/2 onto the half-integers 1/2+Z. Nearest-even of that is **exactly** nearest-even-parity rounding Q_0(G) outside null boundaries (the two half-integer cells adjacent to each even output merge into its parity cell). For γ=0, Q_0(G1+G2)/2 is the unit-step nearest integer rounding of G. By the plateau CDF cancellation in 3af968fa… §2.1, the latter is within C/s of Q_β(G) with *fair* independent β (equal plateaus q0=q1=1/2 and b=0). Since γ=0 has probability q_*²+(1−q_*)², the net odd weight `[q_*²+(1−q_*)²]/2` is exactly q_*. Therefore

    W1(T Q_(√2s), Q_s) ≤ C/s, uniformly for s≥1 and real μ.     (1)

This is an absolute one-step shell-to-shell estimate, not the unphysical claim that the two distributions are exactly equal.

## 2. Iterating adjacent depths

Compare D versus D+1 reference depths by first averaging the 2^(D+1) starts of the deeper model in pairs; adjacent reference starting laws for the remaining D levels are then Q_(s_D) versus T Q_(s_(D+1)). Couple each pair of blocks by W1 at the cost in (1). Extend across all D remaining levels using the identical leaf coupling, not levelwise reoptimization; all quarter-phase bounds from 3af968fa… §1 apply to both comparator trees (one simply has one extra initial step). Thus the root integer difference in expected absolute value is ≤C_(s_0)/s_D.

For the comparison of the two macro coordinates, first compare the average of the 2^D paired words to the shallower model's average, which costs ≤C/s_D by the same coupling. Relate the deeper model's paired-word average to its **original** starting-word average: the difference is the mean of 2^D independent bounded half-tie errors. Its centered L² norm is O(2^−D/2), and its mean is at most `|φ_(Q_(s_(D+1)))(1/4)|²/2` by the exact modulo-four mean identity. At the initial broad scale the quarter mode is exponentially small, not merely the coarse s^−1/3 bound: a Gaussian modulo 4 is exponentially close to uniform and rounding to either parity commutes with the 4-unit shift; both parity-specific quarter-mode means are zero under continuous uniform phase. Consequently the comparator **pair** differs between adjacent depths by O_(s_0)(2^−D/2). Geometric summation proves the certificate.

This argument offers a path to finite confidence intervals for chosen functionals by numerical Gaussian quadrature and bounded tail enclosures after fixing D. A practical explicit optimized cutoff is not claimed. The forward critical uniqueness theorem still requires the separate physical W1 entrance lemma; the geometric comparator rate cannot replace it by an assumption of normal rounded leaves.
