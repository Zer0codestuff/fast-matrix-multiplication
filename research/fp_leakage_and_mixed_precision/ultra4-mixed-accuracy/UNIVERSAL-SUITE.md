# Fixed finite binary16-range regression tests for all mixed leaf assignments

For both local ternary 313 decompositions (A255 and the base factors used
by the phase controller), this suite certifies structural-zero failures
on **every output in both missing-side modes**, for **every** per-leaf
assignment of precisions 2 through 11. Thus the same finite suite covers
all 10^313 assignments without testing them one by one.

- Inputs are finite binary32-exact dyadics (common denominator 2^20,
  entries of magnitude <2). The missing side has exactly one unit
  entry outside the selected output row or column.
- Products are correctly rounded to the chosen significand precision
  with binary16's normal exponent window. Every nonzero exact product
  reaching the **selected** output in the checks is in that normal
  window. No exponent-edge behavior was used.
- Encode and decode linearly and exactly. Ordinary binary64 additions
  suffice if each linear form is evaluated directly: all summands and
  partial sums in these witnesses are small integer multiples of 2^-20.
  Fused or nonexact lower-precision decoder variants are not claimed.
- The other side is chosen from a finite predetermined suite. Witness
  selection does not require estimating or reconstructing the unknown
  individual rounding errors.

## Why one pair isolates one precision

For a fixed selected output g and wrong-row basis coordinate z, group
all contributing leaves by their ternary right vector modulo a sign,
normalizing the first nonzero coordinate to +1. Choose one group b
with nonzero algebraic output coefficient a when A=E_z. Such a group
was found directly at each output; the transposed calculation uses the
left groups for missing-column probes.

For each p in {2,…,11}, construct a dyadic test midpoint B₀ where
b·B₀ is a normal binary p-bit rounding midpoint. The group is tested
by changing a single coordinate by ±2^-20, giving B⁺ and B⁻.
Check, for **every contributing leaf** and every candidate precision:

1. All other projective groups have identical rounded products on
   B⁺ and B⁻ at every tested precision.
2. The group b has identical rounded products across the pair at every
   precision other than p.
3. At p, its common normalized rounded product jumps by the exact
   adjacent-normal spacing δ_p. A leaf's original sign is retained.

Consequently the difference of the two decoded selected outputs is
δ_p a_p, where a_p is the sum of signed integer decoder weights for
members of this group assigned precision p. The known integer a equals
Σ_p a_p and is nonzero. Whatever precision choices are made, at least
one of the ten pairs has |a_p|≥1. Its decoded outputs differ by at least
δ_p, so one is a spurious nonzero of magnitude at least δ_p/2. This
logic also gives a precomputed bound independent of the assignment:
take the smallest δ_p/(2 max(||B⁺||_max,||B⁻||_max)) over ten pairs.
For the transposed mode exchange A and B in this reasoning.

## Coverage and rigorous floors

The packet contains 2×63×2×10 = **2,520 fixed pairs**. The floors below
are rounded toward zero; every tested scheme and missing-side mode
covers all 63 selected positions.

| Exact factors | Missing A row: min over 63 outputs | Missing B column: min over 63 outputs |
|---|---:|---:|
| A255 ternary 313 | 0.0009757640 | 0.0019505690 |
| Phase-controller ternary 313 factors | 0.0019502718 | 0.0024369811 |

These are lower bounds on worst-case normalized spurious response
over this finite suite. They are not typical rounding errors and do
not require the same pair to fail at all outputs. Column coordinate
53 in the phase algorithm uses a second exact right-direction choice
in the transposed computation when the original candidate did not
meet the normal-range conditions on this finite dyadic grid.

Verification:

    python3 -B verify_suite.py
    python3 -B universal_suite.py --verify

The independent first checker recomputes all implicated leaf values
using rational RNE instead of the integer-bit search evaluator.
It verifies the gap signs term by term, definite structural zero,
coordinate placement, exponent range, and local normalized floors.
The generator is optional; the compressed certificate retains all
fixed input vectors and is local-only.
