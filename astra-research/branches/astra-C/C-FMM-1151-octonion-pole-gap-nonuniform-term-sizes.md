# C1151. Uniform relative pole gap for nonuniform octonion tapes, and a real-sequence consequence

For each η>0 there is a uniform (not evaluated) δ(η)>0 such that any hypothetical primitive real 17-term octonion Laurent tape with error order m and pole spread

    max_i P_i − min_i P_i ≥ ηm

has max_i P_i≥(2+δ(η))m. This is valid for **all** head ranks, unlike the separated-Smith gap of C1145. Equivalently a truly inverse-square-optimal sequence of real rank-17 tapes must have every one of its simple summands diverging with essentially the same inverse-square exponent. This does not exclude equal-pole approximations or establish border rank 18.

## 1. Formal compactness preserving the marked slow term

Otherwise take real Laurent arcs whose P/m→2, using the lower P≥2m of C1133. Choose a minimum-pole label fixed along an infinite subsequence and hence along the chosen ultrafilter. Apply the normalized coarsening of C1141. The error order is 1 and maximal pole is exactly 2, while the marked term has pole at most 2−η (for a non-rational η use any smaller positive rational threshold; an unboundedly small marked coefficient causes no problem). All original normalized factors remain primitive. The full exact threshold after coarsening contradicts C1150, because that proved all 17 poles must equal 2 even over that ordered residue field. This establishes some uniform gap, with no numerical δ inferred.

The same applies when the marked term merely satisfies P_i≤(2−η)m, since P≥2m makes the spread at least ηm.

## 2. Transfer to actual real near-formulas

For each fixed η>0 choose a positive rational η₀≤η, and a rational q with 2<q<2+δ(η₀). For all sufficiently small Frobenius errors Δ>0, every real length-17 unit-factor tape within Δ satisfying

    some term amplitude |η_i| ≤ M Δ^η,      M=max_i |η_i|

has M≥Δ^{-q}. This gives a uniform stricter-than-inverse-square rate on that relative size-separated chart, beyond the explicit unconditional exponent-two bound C1147.

If false, choose a sequence Δ→0 with M<Δ^{-q}. Work with bounded coordinates v=1/M, t_i=η_i/M, and the 51 unit vectors. Mark a fixed slow label after a subsequence. The conditions |t_i|≤1, max |t_i|=1, v>Δ^q, |t_slow|≤Δ^{η₀}, and

    ||Σ_i t_i a_i⊗b_i⊗c_i − v O||_F² = v² Δ²

are semialgebraic (clear rational powers on nonnegative scalars). By C1147, v→0 when Δ→0, and a compact subsequence gives a common closure point in the remaining coordinates. Use semialgebraic curve selection and the one-variable Puiseux representation (e.g. [Basu–Roy, Quantitative Curve Selection Lemma](https://arxiv.org/abs/1803.00505) and the analytic statement in [Real Algebraic Sets, Thm. 1.15](https://indico.ictp.it/event/a04204/session/10/contribution/7/material/0/0.pdf)) to get an arc with these same relations. Its primitive term weights are t_i/v. The coefficient norm equation implies true Laurent error order exactly m=ν(Δ) by positivity of the real sum of squares. Also P=ν(v) because at least one t_i is of unit size; the inequality v>Δ^q gives P≤q m and the marked small t_i gives spread≥η₀m. The marked t_i may not vanish identically: that would be a ≤16-term tape, impossible by C1078/C1147. The formal gap then contradicts q<2+δ(η₀).

In particular, on any real sequence with log M/log(1/Δ)→2, every term has log |η_i|/log(1/Δ)→2. Indeed if a fixed positive exponent separation occurred for a subsequence, it would meet the displayed small-term condition for some η>0 and force the preceding stronger lower exponent. This states only an exponent collapse; the terms need not be comparable by multiplicative constants.
