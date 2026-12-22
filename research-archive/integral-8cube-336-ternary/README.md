# Exact strict-ternary 8×8 matrix multiplication in 336 products

The existing integral D1047 336-product formula can be rebased so that
every coefficient of every left input, right input, and output linear
form is in {−1, 0, +1}. All 336 products are nonzero. This is a
coefficient-alphabet improvement over the archived integral 336, not
a reduction of its product count. The exact ordered bilinear identity
works over arbitrary associative rings, including noncommutative rings,
without division or nonunit fixed scalars. No running-time or
additions-cost claim is made here.

## Physical rebase and independent replay

Write U and V for the left/right input coefficient matrices of an atom,
and W for the transpose of its ordinary output coefficient matrix.
With zero-based matrix units E_ij, take

    G0 = I + E02 + E04 + E06 + E13 + E15 + E17
    G1 = I + E20 + E30 + E42 - E50 - E60 - E71
    G2 = I - E20 - E31 - E40 - E51 - E60 - E71 .

All three matrices are integral triangular units. The off-diagonal
parts square to zero for G0 and G2 and cube to zero for G1, so their
inverses are respectively I−N, I−N+N², and I−N.
Apply (G0 U G1^-1, G1 V G2^-1, G2 W G0^-1) and transpose the
third coefficient back for ordinary output. The three inverse
factors telescope on the independently labelled integer tensor.
The certificate preserves each source term in the same slot.

* `8x8x8-r336-ZT-rebased.json.gz` is the exact witness, SHA-256
  `d4c84e378be91941b439c4a2f03fb1c2e396326188dd8b309da57afb268c9e1a`.
* `baseline-integral-336.json.gz` contains just the pinned baseline
  factor data; the exact original independent D1047 tape's SHA-256
  was `9d885e9297938ebd085839a833f78a6b38bd0c1ec0976edb9d8e0a213ce6be70`.
* `python3 replay.py` requires only the Python standard library. It
  independently checks all 64,512 termwise gauge coefficients and
  all 262,144 ordered Brent coefficients of each formula, including
  a generated strict-ternary Strassen-cubed control. The independent
  dense receipt separately verifies both 336 tapes.
* The source branch's adapted `python3 ring-replay.py` additionally checks
  eight dense examples with entries in the noncommutative ring M₂(Z).
* The rebased tape has 3,628 / 3,416 / 3,448 nonzero coefficients
  across the left, right, and output factor arrays.

## Scope of the public comparison

The best matched strict integer-ternary 8-cube witness found in
the checked public sources was the
[Perminov 343-product tape](https://github.com/dronperminov/FastMatrixMultiplication/blob/8e63d7055ba069f383fd67d16b3e4ac46bfc4828/schemes/results/ZT/8x8x8_m343_ZT.json),
pinned at commit `8e63d7055ba069f383fd67d16b3e4ac46bfc4828` and
replayed on all 262,144 ordered coefficients. The independently
generated Strassen cube has the same 343 cost and coefficient
alphabet. There is a seven-product difference against this scoped
public baseline. Neither absolute priority nor a lower bound is
asserted.

The [Lille 336-entry](https://fmm.univ-lille.fr/8x8x8.html) is
a different, unrestricted-coefficient comparison based on its
rank-48 4×4 tape and a rank-seven leaf. Likewise the modular
329-product composition is not an integer ternary formula. These
rows do not justify presenting the coefficient rebase as a new
unrestricted rank bound.
