# D824 — D823 depends only on conditional variances; ideal normal-range E4M3 is covered

Replace the a.s. relative magnitude assumption in D823 by the weaker conditional moment assumptions
\[
  \mathbb E(e\mid\mathcal F)=0,\qquad
  \mathbb E(e^2\mid\mathcal F)\le u^2 |z|^2
\]
for each local exact pre-round scalar value z and innovation e. Every use of u in D823 is solely this conditional second-moment envelope (including the scalar base case). Its linear DAG recurrence, conditional macro decomposition, exact rational certificates, and finite RMS rates are therefore unchanged.

Under ideal adjacent-neighbor stochastic rounding for a real normal value z between representable neighbors a<b, the conditional variance is exactly \((z-a)(b-z)\) by the distance probabilities. This is at most \((b-a)^2/4\). For p significant bits in a binary binade, the step at any interior normal pre-round value satisfies \(b-a\le 2^{1-p}|z|\), so u=2^−p is valid **as a conditional standard-deviation parameter**, even though the almost-sure relative error can be up to twice this parameter. Exactly representable results have zero variance, as does zero. The statement excludes saturations, flushing, denormal underflow, overflow, inexact dyadic shifts and non-ideal randomness.

In particular normal [E4M3](https://arxiv.org/abs/2209.05433) has p=4 significant bits (three explicit and one implicit), so the u=1/16 row in D823 applies to an ideal execution with every primitive rounded in this format using adjacent-neighbor stochastic rounding. On N=4^k it certifies RMS Frobenius error at most \(33u (2.633)^{2k}\|A\|_F\|B\|_F\), and RMS of **each single output entry** at most \(51u (1.941)^{2k}\|A\|_F\|B\|_F\). This is an upper bound under ideal and range-conditional arithmetic assumptions, not an actual NVIDIA/Intel hardware implementation claim, not an FP8 round-to-nearest result, and not a comparison to a mixed-precision block-scaled FP8 benchmark. Under high-precision accumulators one should analyze that different arithmetic program explicitly rather than describe it as these uniform E4M3 primitives.

Stochastic adjacent-neighbor probabilities are standard; see [Higham–Mary](https://epubs.siam.org/doi/10.1137/20M1334796). The new content inherited from D823 is the explicit RMS envelope for the published recursive 48-product DPS program, with finite-u certification in this ideal model.
