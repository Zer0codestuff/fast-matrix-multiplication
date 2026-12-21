# Primary comparator check, 2026-12-21 UTC

The claim concerns exact total ordered arithmetic work at precisely
N×N times N×floor(sqrt(N)), equivalently thin inner dimension
floor(sqrt(N)). It is not a claim about the new dual exponent, threshold
border rank, or a leading constant one at the endpoint. A quantitative
upper bound alone does not establish optimality.

* Przemysław Uznański, *Thin Matrix Multiplication in O(N²) Time*,
  16 Dec 2026, https://github.com/izulin/thinmatmul and
  https://raw.githubusercontent.com/izulin/thinmatmul/main/main.tex .
  Theorem 1.1 is quadratic for each FIXED beta<1/2. Corollary 1.2
  applied at beta=1/2 gives total work at most
  N² exp(O((log N)^(3/5) (log log N)^(2/5))); the universal-circuit
  theorem and integer appendices extend its estimates to biadditive
  operations. Theorem 1.3's stronger-looking (2+o(1))N² is BORDER
  rank, and is not improved here. The subcritical leading-one bound
  is also untouched. Compare gain Lemma “Preserving the first input,”
  “Subdividing the copies,” “Gains on one root,” the area-share/strip
  argument, and the separate harmonic multi-root lemma. We use these
  source interfaces, not another theory of the dual exponent.
* Keewoo Lee, *Optimal Bilinear Complexity for Thin Rectangular
  Matrix Multiplication*, https://arxiv.org/abs/2612.07975
  (v2 rechecked), gives fixed-width subcritical field results and
  does not supply the square-root-width quantitative endpoint bound.
* Batu Tunc, *Optimal bilinear rank and fast circuits for thin
  matrix products*, 17 Dec 2026, https://hexagonmath.org/2612.03138v1 .
  Its fixed log-shape cutoff is delta<1, so at equal sides alpha<1/2.
* Ryan Williams, *A Quasi-Linear Time Algorithm For Rectangular
  Matrix Multiplication*, Dec 2026, https://people.csail.mit.edu/rrw/ai-findings/rect-mm.pdf .
  Read the fixed alpha<1/2 condition. The lower bound on the
  supremum of admissible exponents does not cover equality.
* Zhou/Wang, *Rectangular matrix multiplication over commutative
  rings*, https://github.com/troyjlee/sparse-counting .
  The posted wide theorem has fixed alpha<1/2; this is not an exact
  quantitative endpoint comparator. Navot and Sheshadri address
  distinct coefficient-ring descent/asymptotic problems:
  https://arxiv.org/abs/2612.00999 .
* Uznański's October paper, https://arxiv.org/abs/2610.10494v2 ;
  Pass, https://arxiv.org/abs/2610.28627 ; and OpenAI's 2026
  staggered exact extraction
  https://github.com/openai/math/tree/main/preprints/Staggered-extraction-for-exact-matrix-multiplication-over-every-field-September-24-2026 .
  These were checked for scope; none found to improve the December
  16 exact endpoint quantitative comparator. The December 16
  k-wise rectangular manuscript https://arxiv.org/abs/2612.27091
  takes a thin multiplication result as input rather than making
  this quantitative endpoint improvement.
* Ruhollah Majdoddin, [*Thicker rectangular matrix multiplication with
  polylogarithmic overhead over fields of characteristic 2 and 3*](https://github.com/Majdoddin/thin-matrix-products-polylog),
  November 21 revision, Theorems 1.1 and 1.2. The stated thin exponents
  are at most 1/4 in characteristic two and 0.20439 in characteristic
  three. These polylogarithmic results do not reach the square-root endpoint.
* Repeated arXiv, GitHub and December 2026 preprint searches before
  and after the proof included combinations of “thin”,
  “square-root width”, “endpoint”, “1/2”, “exact”, “rank”,
  “quadratic work”, “Uznański”, and “3/5”. No newer primary
  quantitative equality-endpoint bound was found as of this scan.
  This is a checked comparison to the strongest located result,
  not a claim to have ruled out an unpublished or unindexed proof.

Log overhead comparison: the proposed factor replaces
(log N)^(3/5)(log log N)^(2/5) with
(log N)^(5/9)(log log N)^(14/9), which is asymptotically smaller
since 3/5−5/9=2/45>0. The lower order effect is not a claim of
practical advantage, nor a claim about the narrowest crossover.
