# Exact rational off-reciprocal middle conic for the DPS48 seed

Fix four outer D948 palette labels at −1 and fix the first middle label x at −1. The 32 marked exteriors keep their trace-one normalization. For indeterminate y the corresponding residual admits a 16-summand completion over
\[
  \mathbb{Q}(y,\sqrt{(1-y)/2},\sqrt{y(y-1)/2}).
\]
Every core factor has physical 4×4 rank two generically. The tape is a rational function in y and the two indicated square roots. The original source is Dumas–Pernet–Sedoglavic’s exact 48-term formula; this is a parameter extension of its marked palette, not a rank reduction or an exponent claim.

For a rational coefficient family, take y=−t² on the rational conic \(2s²-t²=1\), and set the two radicals to s and st. A rational parametrization through the base \(s=t=1\) is
\[
 t=1+(4k-2)/(1-2k²),\qquad s=1+k(t-1).
\]
Use any parameter where the certified denominators are nonzero and the D948 coordinates remain legal. This gives infinitely many rational off-reciprocal points; specifically \(k=4\) gives \(y=-289/961\), for which F490 independently verified all 4096 original tensor coefficients and all 768 physical rank minors. The family holds no claimed integral improvement. F481 predicts that every opposite core factor must move away from the reference when both choices occur near the base, and the explicit F490 point confirms all 16 such movements.

## Certificate

`f472-replay/verify_F497_middle_line_symbolic.py` interpolates discovery samples over the two-square-root algebra with basis \(1,u,v,uv\), defined by \(u²=(1-y)/2\) and \(v²=y(y-1)/2\). The computed rational coefficients have numerator degree at most 2 and denominator degree at most 3. **No interpolation inference is needed for correctness**: the script recomputes the 32 normalized D948 projectors and replays all 512 concise Brent identities in that exact algebra, independently certifies all 4,096 full native Tucker coefficients, and checks all 192 pivot-Schur minors symbolically in the physical modes. The original pivot minors are nonzero at the seed, which suffices for generic rank two. Artifact `f472-replay/verify_F497_middle_line_symbolic.json` SHA-256 8a6f14966f343066df5cf3dd9392ec526f1bdfbd66a1bc92ec28c1bb78be032b. Use the project venv with arguments `7 28`.

This certifies a new slice with x fixed, not a six-parameter rational scheme. F490 separately verifies a second isolated rational point with both middle variables moving, \(x=-15,\ y=-289/240\), without claiming the intervening surface.
