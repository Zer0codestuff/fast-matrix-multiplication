# Exact threshold comparator and scope, 21 December 2026 UTC

The claim is on **total arithmetic work at equality** in the ordinary
thin-width threshold, not just the dual exponent, leading border rank,
a subcritical fixed-width theorem, exact constant-prefactor rank,
or a new square matrix multiplication exponent.

Primary sources checked before the work and again after the proof:

1. Przemysław Uznański, [*Thin Matrix Multiplication in O(N²)
   Time*](https://github.com/izulin/thinmatmul), dated December 16,
   2026. In the [primary TeX](https://raw.githubusercontent.com/izulin/thinmatmul/main/main.tex),
   Theorem “Work below the threshold” and “Universal circuit” grant
   the uniform subcritical cost used verbatim in the proof.
   Corollary 1.2 grants the uniform supercritical curve plus
   O((log log N/log N)^(2/5)), which at the threshold gives
   log-work overhead (log N)^(3/5)(log log N)^(2/5).
   Theorem 1.3 is a separate (2+o(1))N² border-rank bound.
   The exact subcritical integer work and quantitative compact-shape
   statements are checked in the theorem and integer appendices.
2. Our verified [earlier quantitative endpoint proof](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/1d28fe548524aa7b4901da30080415234e665fb3/results/square-root-width-exact),
   private coordinated commit 1d28fe548524aa7b4901da30080415234e665fb3,
   gives log-overhead powers 5/9 and 14/9; it is the strongest located
   exact quantitative comparator and the local-selector input here.
   The supercritical `gamma² X` extension is proved in this note,
   not quoted as an already-stated conclusion of that result.
3. Keewoo Lee, [*Optimal Bilinear Complexity for Thin Rectangular
   Matrix Multiplication*](https://arxiv.org/abs/2612.07975), v2, and
   Batu Tunc, [*Optimal bilinear rank and fast circuits for thin
   matrix products*](https://hexagonmath.org/2612.03138v1), Dec. 17,
   give fixed subcritical ranges. Ryan Williams's [December Word-RAM
   note](https://people.csail.mit.edu/rrw/ai-findings/rect-mm.pdf)
   also assumes a fixed exponent strictly less than 1/2; its
   result about the supremum does not cover equality.
4. Ruhollah Majdoddin's [November exact characteristic-2/3
   polylog-overhead construction](https://github.com/Majdoddin/thin-matrix-products-polylog)
   takes narrower widths (1/4 in characteristic 2, about .204 in
   characteristic 3). Its favorable log overhead does not extend
   to equality at 1/2. Zhou/Wang's [rectangular commutative ring
   formalization](https://github.com/troyjlee/sparse-counting) also
   states its theorem for fixed alpha<1/2.
5. Uznański's [October rectangular exponent
   profile](https://arxiv.org/abs/2610.10494v2), [Pass's polynomial
   packings](https://arxiv.org/abs/2610.28627), [Lü's shared-leg
   separator](https://arxiv.org/abs/2610.18914),
   [SECQUOIA's finite extraction and shifted chains](https://github.com/SECQUOIA/finite-extraction-matrix-multiplication),
   [OpenAI's staggered extraction](https://github.com/openai/math/tree/main/preprints/Staggered-extraction-for-exact-matrix-multiplication-over-every-field-September-24-2026),
   and [December k-wise rectangular multiplication](https://arxiv.org/abs/2612.27091)
   have different goals or input hypotheses and do not give the
   present quantitative exact equality bound.

Searches across arXiv, GitHub, Hexagon and indexed 2025–2026 primary
preprints used combinations of “thin matrix multiplication”,
“square root width”, “harmonic threshold”, “exact”, “15/31”,
“subcritical supercritical”, “tensor product”, “mixed shape”,
“Uznański”, and “quantitative”. No matching or better exact
threshold bound was located. This is a scoped comparison, not
priority over unpublished or unindexed work. The exact mixed-shape
Kronecker principle itself is standard; the quantified scales and
the feasible uniform supercritical neighborhood are what give the
improvement.
