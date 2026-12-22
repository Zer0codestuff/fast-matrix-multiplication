# D829/D830 — A single rank-48 recursive run with dimension-free max-entry confidence

Use the published DPS48 dyadic 4×4 multiplication program and the exact recursive RandABC signed-permutation wrapper of D825. Let S=‖A‖F‖B‖F for arbitrary fixed inputs, N=4^k (or pad deterministically). Conditioned on past computation, primitive rounding is centered and has conditional variance ≤s²|z|² and magnitude ≤2s|z| at local exact pre-round z, with s the relevant precision parameter. Use independent random streams for disjoint recursive children and the two linear input stages. The independently random node orientations, no underflow/overflow and exact dyadic shifts/signs are as in D825. Uniformly in N the arithmetic output satisfies

    (E Σ_ij |Ĉ_ij−(AB)_ij|⁴)^(1/4) ≤ C w S.

In particular the **max over the entire output, in one run**, is ≤C w S·δ^(−1/4) with probability ≥1−δ, and has the same fourth-norm upper bound. This uses `max_i |e_i|⁴≤Σ_i |e_i|⁴`, not an N² union over identical per-entry caps. The constants (conservative, not matching lower bounds) are:

| Scalar multiplication w upper bound | Linear stages v upper bound | C |
|---|---|---:|
| 2⁻¹⁰ | v=w | 8401 |
| 2⁻¹¹ | v=w | 5649 |
| 1/16 | v≤w/64 | 132 |
| 1/16 | v≤w/128 | 45 |
| 1/16 | v≤w/256 | 21 |
| 1/16 | v≤w/512 | 10 |
| 1/16 | v≤w/1024 | 6 |
| 2⁻¹¹ | v≤w/8192 | 4 |
| 2⁻⁸ | v≤w/65536 | 4 |
| 1/16 | exact linear maps | 10/3 |

Mixed precision here means rounding the exact product of its supplied operands to the leaf precision, without an additional conversion of the operands. In particular typical accelerators that first convert two high-precision operands to FP8 are not covered by the final-product model alone. Normal-range independent adjacent-neighbor binary stochastic rounding satisfies the assumed conditional moments; RNE and stochastic min/subnormal exceptions are not covered. Same multiplication count 48^k and same linear SLP (with selected precisions), plus exact random orientations and any padding. No timing, hardware, rank lower bound or new exponent claim. D828 offers a different variance-only result with a much smaller single-precision threshold and repetitions.

## 1. Global quartic SOS of the exact-sign statistical gain

For child t, let M_t=‖A_t‖F‖B_t‖F/S at exact child input maps. Define

    κ = sup_{A,B≠0} E_orientation Σ_{x=1}^{16} Σ_{t=1}^{48} W_t[x]^4 M_t^4.

There is an exact certificate **κ≤43/64**. As in D827, separate convexity in the two input Grams reduces to rank-one PSD trace-one Grams a aᵀ,b bᵀ. Use the quadratic monomial basis on each leg of the pair (a,b), normalizing `a_i a_j` by sqrt(1+1_{i≠j}) and similarly b. Their joint lift has norm one for unit a,b. Exact sign parity and the full physical permutation twirl give a raw block Gram `G/905969664` with 392 parity blocks on 18,496 coordinates. Sum output weights before the twirl because all output block labels are now included. The raw PSD matrix's top eigenvalue is numerically above 6.8 and is not a useful cap; the quadratic representation is not unique on the lifted inputs.

For each quartic monomial in a times a quartic monomial in b, take **all** ordered decompositions into two quadratic joint basis coordinates (at most 36). Because the signs have already been averaged, every surviving ordered split belongs to one of the parity blocks. Each joint basis index i has multiplicity m_i in {1,2,4}. In the raw Gram coordinates (i.e. after pulling out sqrt(m_i m_j)), an entry contributes m_i m_j times that entry to its polynomial coefficient. Compute the exact old coefficient n (common denominator retained) by adding these integer contributions. Assign nonnegative split weights λ_ij from the twelve parity-count classes of the row index; give an ordered split weight zero if either leg uses two **distinct pure squares**. This rule leaves at least one valid split for every monomial (verified), and preserves transpose symmetry exactly. Set

    G'_ij = n λ_ij /( Σ_{(r,s) yielding the same monomial} m_r m_s λ_rs ),

with the old common denominator restored. The sum of contributions is still exactly n, including when coefficients are negative; no termwise positivity of the original polynomial or numerical equivalence is assumed. The exchange is only among square/rectangle factorizations of the same commutative monomial. It does not alter the FMM algorithm or randomization. The resulting block matrix may be indefinite; its certified **upper bound** suffices. For each block prove `(43/64) diag(1/m_i)−G'_block ≻ 0`. Its integer interval approximation floors entries on a 2⁻⁴⁶ grid, and the interval operator error is bounded by the block size in scaled units. Subtracting the proposed fixed-point Cholesky Gram leaves an integer residual with strict diagonal dominance exceeding that interval correction. Intermediate arithmetic overflow is excluded in the verifier. Neither the numerical search for weights nor Cholesky values are trusted bounds. All 392 blocks pass; 77,648 monomial keys, 76,048 nonzero exact coefficients.

## 2. Global recursion with variance-profile cross terms

Condition on a node's actual rounded input maps and randomization. For each output block define e_t to be the independent centered child matrix errors, and consider its signed reconstruction. Expand the fourth power at each intra-block entry: it gives pure fourth terms and pairwise products of two variances, since the first moments vanish. **Global:** after summing over intra-block positions, the variance product between t,s is bounded by the product of their entire variance-profile ℓ₂ norms, by Cauchy–Schwarz. This is precisely where D828 is needed. A pointwise D825 cap instead would produce a dimension factor. In the equal-precision case D828 gives a profile bound of `56² w²` times the squared input norm product; in the mixed case use the profile recurrence of D828 with macro linear precision v and scalar base variance w², hence a plateau of at most `max(w²,56² v²)`. For v≤w/64 that plateau is at most w². Up to 20 child terms per output row and nonnegative Cauchy–Schwarz across those terms give the conservative mixed cross coefficient `z=3·20·c⁴` after normalizing by w⁴, or `(56)^4` times larger in the equal case. Here c⁴ is the precise finite-precision upper bound on the leading total pure coefficient set out next.

Left/right rounded input norm fourth moments differ from exact by the centered Hilbert quartic expansion of D827, with no first-order term. Conditionally independent input-stage arithmetic multiplies the two fourth-moment caps. Add all correction bounds to κ, summing over all x, to obtain c⁴. Then the signed propagated error has global `L⁴(Ω;ℓ⁴)` cap `(c⁴ x⁴+z w⁴)^(1/4) S` when the child fourth prefactor is x. The input-map rounding contribution P is bounded in that same norm using `ℓ⁴≤Frobenius` on each block; combine the 16 separate block caps by fourth powers. Signed child error is centered conditional on the input maps, so no P³ times child error term appears when adding P. The output SLP's rounding term D is bounded similarly by the signed gate innovation recursion of D827, applied in the scalar L⁴ space obtained by including the intra-block coordinate index in the probability space (a fixed normalization cancels). Per-block caps are again combined by fourth powers. Since D is centered conditional on the child outputs and maps, the term of order one in D vanishes. These conditioning steps are separate and do not assume all gate innovations are mutually independent. This is the same quartic-inequality calculation as D827, with only the norm/aggregation and variance-profile cross estimate changed:

    s=(c⁴ C⁴+z)^(1/4),  X=(s⁴+4p s³+6p²s²+p⁴)^(1/4),  Y=a C+d,
    X⁴+6X²Y²+4X Y³+Y⁴ ≤ C⁴.

Here p w S bounds P, `(a x + d w)S` bounds D, and all roots in the finite certificates are rounded outward rationally. The base scalar relative rounding obeys the required cap for each listed C. Endpoint monotonicity follows from the same positivity/scaling argument as D827; for a ratio condition v≤w/r use v₀=w₀/r to certify maxima of the coefficients, dividing the additive bounds at that endpoint by w₀. With exact linear maps, there is no additive forcing (from those stages), `c⁴=43/64` and `z=60(43/64)` give the direct analytic C=10/3.

## Replay and novelty boundary

- `verify_D829_global_quartic_gram.py` and its result JSON: exact Gram, monomial redistribution and strict upper-bound certificate.
- `verify_D829_global_quartic_finite_precision.py` and its JSON: same-precision finite endpoints.
- `verify_D830_mixed_precision_global_fourth.py` and its JSON: separately priced w/v endpoints and exact-linear limiting check.
- D825, D827, D828 supply matching lower-moment/remnant derivations. The wrapping operation is prior [Malik–Becker RandABC](https://arxiv.org/abs/1905.07439); stochastic-rounding variance and SOS/Gram redistributions are standard general methods. The claimed new result is this full max-error stochastic proof for the public fixed DPS48 algorithm, uniform in size and requiring only one run in the stated stronger model. [Ballard et al.](https://epubs.siam.org/doi/10.1137/15M1032168) and [Demmel et al.](https://people.eecs.berkeley.edu/~demmel/Demmel_pubs_07_11_final/J79_Fast_Linear_Algebra_is_Stable.pdf) establish other notions of numerical stability in deterministic schemes; those are not matches for this stochastic error model. Randomized approximate products based on choosing/sketching the mathematical input/inserting a truncation bias solve a different problem. This theorem concerns only computational rounding of an exact bilinear formula.
