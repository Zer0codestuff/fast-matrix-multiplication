# The deterministic slope test is sharp at two binary precisions

The main rank barrier assumed one precision for every product.
For binary round-to-nearest, ties-to-even (RNE), the barrier also holds
if scalar products use any fixed choice of **at most two precisions**,
provided structural zeros are required on **all real inputs**, not just
on radix-adic inputs. The direction-separation lemma needed for this
claim fails for three precisions. Neither example below constructs a
subclassical matrix multiplication that preserves zeros.

All results in this note use the ideal unbounded-exponent rounding
format.

## Two precisions: use both sides of midpoint ties

Fix a left input and one projective right-factor group. The isolation of
its right hyperplanes in the main proof applies also at a threshold if
the complete output is required to be zero for **all** real inputs.
At each isolated threshold the value-to-left-limit and the
right-limit-to-value differences vanish separately.

For a positive threshold M·2^k of p-bit RNE, the two adjacent numbers
have normalized integer mantissas (M−1)/2 and (M+1)/2 in the scale
appropriate to that binade. If M≡3 mod 4 the upper mantissa is even,
so the threshold's jump occurs from the left limit to the threshold
value; if M≡1 mod 4 the lower mantissa is even and the jump occurs from
the threshold value to the right limit. Here p≥2 and

    M odd, 2^p<M<2^(p+1).

The normalized jump height (difference divided by the input at the
threshold) of R_p(c t) is 2c/M. Take c signed using RNE's oddness.
For each fixed c, summing over positive t in one octave [1,2) counts
one threshold from each M class, irrespective of c's scale. Hence the
two vanishing tie-side sums yield

    Σ_p U_p s_p = Σ_p L_p s_p = 0,

where s_p is the unrounded slope contributed by that precision and

    U_p=Σ_(M≡3 mod 4) 2/M,       L_p=Σ_(M≡1 mod 4) 2/M.

Pair the lower-side mantissa M with the upper-side mantissa M+2.
Then U_p/L_p is a positively weighted average of M/(M+2) over
2^p+1≤M≤2^(p+1)−3. These intervals strictly increase and are disjoint
from the intervals at larger p. Thus two distinct precisions give an
invertible system. Both slopes vanish separately. This establishes
the slope extraction needed in the main block-diagonal regrouping.

If zero preservation were required only on radix-adic points, the
individual midpoint values would not necessarily be constrained: many
threshold hyperplanes do not meet that set. Thus the theorem deliberately
does not extend the main single-precision guarantee of radix-adic
witnesses to the mixed case.

## Three precisions: an exact zero function with nonzero formal slope

Use the group ring of positive rational scales modulo powers of two.
Let C_p^+ and C_p^- be the finite midpoint polynomials with coefficients
2/M and monomials [M], split by upper and lower ties. For example, at
precision two these are (2/7)[7] and (2/5)[5], respectively.
For p=2,3,4 take the cross product of the vectors of upper and lower
polynomials. Its component at precision i is

    A_i = C_j^+ C_k^- − C_k^+ C_j^-    (i,j,k cyclic).

Both convolutions Σ_i A_i C_i^+ and Σ_i A_i C_i^- vanish identically.
For each signed coefficient α at [g] in A_i choose a source scale
c=D/g, where D is a common multiple of the finitely many odd integer
representatives g. Give the corresponding term R_i(c t) exact decoder
coefficient αg/4. These coefficients are integers, because each
product of midpoint coefficients has numerator 4 and denominator g.
With this realization the two normalized tie-side jump families are
zero at every point. The rounded function is identically zero by
continuity across thresholds, piecewise constancy away from zero, and
dyadic homogeneity. The integer source scalings do not require
fractional encoder weights in this particular example.

Concrete replay:

- 28 rounded terms using precisions 2, 3 and 4.
- The coefficient-sum map *before rounding* is exactly
  **−15,565,007,288 · t**, a nonzero integer linear form.
- At each of the 48 open intervals of the normalized binade, and at
  every exact threshold in that binade, the rounded combination is zero.
- Dyadic homogeneity and oddness complete the identity for all real t.

Thus a mixed three-precision right group can vanish after rounding
even though its exact slope does not. This falsifies an attempted
three-precision extension of the **proof ingredient**, not necessarily
the full matrix-rank theorem.

## Two precisions on dyadic inputs: why ties really matter

A separate six-term example uses precisions two and three. Take

    Δ(t) = Σ_{M∈{9,11,13,15}} R₂(101t/M)
           − Σ_{M∈{5,7}} R₃(101t/M).

The full jump polynomials cancel by commutativity, so Δ vanishes
on every open binade interval. Four exact normalized ties are
nonzero. Every threshold in this example is an odd product of
mantissa integers times a power of two divided by 101; the divisor
101 cannot cancel. Therefore none of its thresholds is dyadic, and
the function is zero at **every dyadic input**, even though its
unrounded slope is **12524/45045 ≠ 0**. This demonstrates why
real-domain and dyadic-domain claims in the mixed-precision argument
cannot be conflated.

    python3 -B mixed.py --verify

The verifier performs exact rational convolution checks and enumerates
every interval and exact tie using the fixed finite threshold sets.
The low bit precisions in the examples are mathematical witnesses,
not proposed hardware kernels or performance benchmarks.
