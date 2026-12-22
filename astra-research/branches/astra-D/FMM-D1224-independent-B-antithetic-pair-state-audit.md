# D1224 — independent audit of B's antithetic RNE pair-state convergence

Audited §§2–3 only of latest pin
f68b39d2541e33c54b94d33230085531c503cb98097bbbfead4cce84108e1626.
**Pass, conditional on §1's physical shared-high-digit transfer and
moment inputs.** No new physical replay and no audit of §4's combiner.

1. With Y-child total C and δ=sum of the two integer contrasts,
   the common bit makes C/2 parity-equidistributed conditional on
   its required integer/half-integer grid. Odd δ gives the two
   consecutive outcomes equally. Even δ moves exactly by δ/2
   except on the half grid with odd δ/2, where the outcomes
   are δ/2±1. Thus the hinge (d'−2)₊ has the exact stated
   conditional expectation: consecutive outcomes cannot strictly
   straddle 2, and the width-two cases have an odd midpoint.
   The text's “spanning two counts” is best read as width two,
   not merely two possible adjacent outcomes.
2. With mean ρ, the bounded-variance recursion and Jensen gap
   are valid. For the two crossing events d₁≤1,d₂≥3 or swapped,
   the convexity gap is at least 1/2. At ρ<2 the small side
   probability is at least 1−ρ/2; at ρ=2 it is at least M/2
   because downward and upward deviations about 2 balance.
   By Cauchy–Schwarz, P(d≥3)≥M²/E d². Hence the stated c M²
   or c M³ decrease follows uniformly, including the endpoint
   2 after passing to a limit with exact mean. L²/physical
   moment bounds suffice for the tail bookkeeping described.
3. In the exact six-state law, conditional Y parity odd at
   an endpoint is only obtained when the two children are
   both at that endpoint and Y parities agree; the remaining
   fresh bit has probability 1/2. This gives
   b' = ((A−(h+u)/2)²+b²)/2 and
   f' = ((A+(h+u)/2)²+f²)/2.
   Their difference is −hA−tu and sum is (1).
   The derivative bounds use m≤p*, |u|≤m,
   |h+u|≤2t+m, so |h+2u|/2≤t+m≤1/2.
   In the weighted max norm the first row is ≤.9 and second
   row is ≤.625+t<.9; the invariant convex polygon and
   limiting washout/perturbation argument are sound.
4. E d² = 2ρ−P(d=1) gives Var d = 2t+2m−h² and hence
   K = h²/2−m. At stationarity u=−h A/(1+t); expanding
   m=2(A−t) yields the promised completed-square quadratic.
   The admissible derivative of m in h² is positive and
   less than 1/2 by the monotone η term in the denominator
   and t+m≤1/2. The endpoint symmetry and strict minimum
   at ρ=1 follow. The finite covariance matrices being PSD,
   continuity gives a PSD periodic kernel on the circle;
   subtracting Haar measure with total remaining mass zero
   removes the cross interaction, so Haar minimizes the
   energy even relative to finite signed weights of total one.
   The integral decimal is a numerical evaluation, not a
   separately certified exact interval here.

No conclusion about the uneven-mask joint physical coupling itself,
one-word output, or finite-p hardware measurements.
