# D1147 — independent audit of B's growing-precision certificate §4

**PASS**, scoped to exact initial Gaussian masses, the two positive
count convolutions, support/threshold routing, and the reported
finite radius computation (not the entrance theorem or the
physical asymptotic in §§1–3,5).

Pinned B note SHA256 `1732a56658f392631cbc9c13cb2479b2c093c99d2634d18268ef66e716bdae6e`.
The even/odd receipts are pinned in the result. The independent
verifier uses Arb at 420 bits to solve the two-dimensional affine
variance fixed point directly and uses its rigorously enclosed erf,
rather than the B Machin/Taylor evaluation. Every initial floor is
uniquely certified: 40,513 per model. The two probability-array
digests match exactly. Since each tail begins outside eight sigma,
its absolute first moment plus the at-most-one shift from snapping
is at most (2 sigma + 2(1+|mu|)/8) phi(8), under 10^(-9).
The total moment of the discretization loss is bounded by the
sum of all absolute support indices times 2^(-80), per model.
The initial 10^(-8) radius is conservative.

Convolving with FLINT integer polynomials, independently from
B's packed implementation, reproduces every one of the 64
phase-count comparisons and both terminal histograms. B's 168-bit
packing is safe: every nonnegative exact convolution coefficient
is bounded by the total mass 2^160 (strictly below 2^168).
Defining k=2a+r by Euclidean division handles negative as well
as positive k: a+r·(a mod 2) is nearest-even averaging. The count
range remains in its old interval, and floor losses are transported
to zero; multiplying their magnitudes by distance |k| gives the
stated W1 charge. Strict upper bounds from the independently rounded
100-digit rational recurrence are <0.000727274 and <0.000761230.
The high-to-finite index is checked from Arb s/2^(k/2) above 256
and its halved-width successor below 256. In adding the high tail
radius the explicit use of the lower 2500 for s_D is conservative.

Replay: `../../../.local/env/bin/python -B verify_D1147_B_subcritical_independent_arb.py`.
Receipt SHA256 `1d096b3a8ad86ed649ab52401a4c8ec45b6d500f81ebe56d21cb33126f5f0ec0`.
