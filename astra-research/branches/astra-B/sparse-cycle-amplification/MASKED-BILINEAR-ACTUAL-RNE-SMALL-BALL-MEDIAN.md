# Actual RNE: the rank/precision lower bounds hold at the median

B local delta to the audited actual-RNE entropy argument. Same precision-first model. Replaces Shannon risk with a direct small-ball test, strengthening interpretation beyond a rare-large-error RMS effect.

Fix macroscopic inputs, independent coarse symbols and encoder residues in one of the good charts of the entropy proof. Include actual high-precision revealed coordinates when using the mixed-precision count delta. The projected scaled output error in m physical-output directions is Y+a(M), Y=F V, V independent unit-centered cube, M a finite dependent quantized label with at most K possible values. The effective coefficient map F has minimum singular σ_m at least the previous projected tail floor. The positive-measure labels of the fixed-span arrangement proof suffice, since null labels can be discarded. No independence of M and V is needed.

Choose m columns of F with absolute determinant at least σ_m^m / sqrt(binomial(d_*,m)), where d_* is the number of hidden independent coordinates. The contribution from those m coordinates is uniform on the corresponding parallelotope and has bounded density by det^−1. Convolution with the independent contribution of the other coordinates preserves this upper density bound. Thus for any finite lookup a(M), including the exact actual rounded decoder,
```
 P(||Y+a(M)||₂ ≤ R) ≤ K · Vol(B_m(R)) · sqrt(binomial(d_*,m))/σ_m^m .
```
Indeed the event lies in the union of K Euclidean balls of radius R with centers −a(m); no entropy or conditional covariance assumption is needed. The unit ball estimate Vol(B_m(R))≤(2πe R²/m)^(m/2) follows by integrating exp(−λ||y||²) over all space, with λ=m/(2R²). Take
```
 R=(1/4) sqrt(m/(2πe)) σ_m / [binomial(d_*,m)^(1/(2m)) K^(1/m)] .
```
The small-ball probability is at most 4^(−m)≤1/4, uniformly in the macro-conditioned lookup. The good macro event has probability ≥3/4 by the Gaussian poor-count estimates, so with probability ≥9/16 the limiting error exceeds the matched uniform lower threshold (quarter of the earlier RMS lower from good charts, modulo the harmless square-root good-event factor). This yields a relative **median** lower of the same order as in each entropy proof: the unrestricted logarithmic product overhead, the fixed-span power overhead, and the requirement of at least (1−o(1))E genuinely high-precision products when count is linear. RMS is a consequence as well. If a desired failure probability is prescribed, shrink the Gaussian poor threshold to make the macro failure arbitrarily small and decrease the multiplicative constant in R so the conditional failure is arbitrarily small; uniform w/r exponents stay as indicated for a fixed prescribed failure probability.

Pass to finite-p liminf probability on the strict >event by local joint phase convergence and the open-set portmanteau inequality, choosing a single uniform lower threshold from the good-chart bound. Macroscopic and conditional label partitions have the a.e. continuity already checked in the main entropy proof; output norms are continuous. Exhaust macro boxes. The probability is over rounded Gaussian storage in the precision-first limit of each fixed circuit, not input-independent deterministic worst-case or an absolute bound at double/single precision.
