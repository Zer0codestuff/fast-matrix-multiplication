# Stochastic row/column quantization saves the square-root-width precision overhead

Local numerical implementation addendum to `SELECTED-DOT-ROWCOLUMN-QUANTIZATION-EXACT-MODULAR.md`. Under its input and exact selected bounded-integer O(E) circuit assumptions, independently round each real dyadic input entry to a neighboring row/column grid point with probability giving exact mean. Use grid steps `δ_A=ρ_i·2^−p`, `δ_B=κ_j·2^−p` for the same power-of-two max envelopes, **without** the extra `ceil(log₂ w /2)` mantissa bits of the deterministic guarantee. Write u=2^−p and `H=||A_i||₂||B_j||₂`. Then each restored selected output is unbiased, has RMS error ≤sqrt(6) u H, and with probability ≥1−ζ has

    |error_e| ≤ C H [u sqrt(log(6/ζ)) + u² log(6/ζ)]

for absolute C. Simultaneous high-probability row-column-norm accuracy across E outputs uses the same fixed-width exact modular algorithm by adding only `O(log log(E/ζ))` precision bits instead of `~(1/2)log₂ w`. In particular p′=p+ceil((1/2)log₂ log(6E/ζ))+O(1) gives O(2^−p H) simultaneously with failure ζ. Grid mantissas and exact accumulator modulus are still word-sized when p′=O(log N); expect O(E) quantization plus exact evaluation, even with arbitrarily disparate dyadic exponent values stored in words. This is a probabilistic **input conversion** guarantee; it assumes no internal rounding at all and is not a deterministic relative/cancellation bound or a new coefficient-growth theorem.

## Variance and confidence, including the product of errors

For real x with grid step δ>0, write |x|/δ=m+f and output `sign(x)δ(m+B)` for Bernoulli(f). Error has mean zero, magnitude ≤δ, and variance `δ² f(1−f)≤min(δ²/4, δ|x|)`. The second estimate holds if |x|<δ by explicit f=|x|/δ, and otherwise by the first. Draw independently over all entries of both factors. Different selected outputs can share input entries; no independence across outputs is assumed.

For one output let a,b be its two physical vectors, e_l,f_l their conversion errors. The exact integer-backed dot error is

    Σ_l (e_l b_l + a_l f_l + e_l f_l).

It has mean zero. Across lanes the terms are independent; within one lane their covariance pairs vanish by independence and zero mean. Therefore its total variance is

    Σ_l [Var(e_l)b_l² + Var(f_l)a_l² + Var(e_l)Var(f_l)]
      ≤ (δ_A²/4)||b||² + (δ_B²/4)||a||² + δ_A δ_B Σ |a_l b_l|
      ≤ 6 u² H².

The `δ |x|` branch is essential: using δ² for the product term would insert an unnecessary w into the RMS. For tails, each of the first two linear sums is Hoeffding subgaussian with parameter O(u H), since the individual conversion errors range in an interval of length δ_A or δ_B. The independent centered quadratic lane terms have variance total ≤4 u²H² and absolute magnitude per lane ≤4 u²H. Bernstein supplies the O(uH√log +u²H log) tail, and union of the three sums proves the display. Union over E is valid despite shared entries. If H=0 the corresponding input vector is exactly zero and the whole output is exactly zero. No relative error when H is large compared to the exact dot is implied; the same tiny-component counterexample remains possible with positive probability.

## Uniform exact sampling and word costs

Bernoulli(f) need not materialize the full dyadic denominator. Draw a uniform binary fraction by independent fair bits, compare lexicographically with the known binary expansion of f, and end at the first differing bit. Each prefix agreement has probability 2^−j, so the expected bit comparisons are at most two, and independent decisions have geometric length tails. The bits of f are zeros at known positions or bits of the O(log N)-bit signed mantissa; the offset may be exponentially large as an integer, but is itself word-sized and only compared, not allocated as a string. For f=0 skip sampling. For the zero-probability indefinitely equal comparison a standard random algorithm's almost-sure termination suffices. One can give high-probability O(input size) sampling by sums of the independent geometric envelopes; in expectation O(input size) is immediate. Inputs with large exponents do not demand a random word of that many bits.

Grid integers have magnitude ≤2^p, so evaluate exactly modulo a power of two greater than `2 w·2^(2p)` using word-sized arithmetic, then restore the two power-of-two scales per requested output, in the same separately stored dyadic representation. Numeric internal work of the fixed signed tape doesn't introduce errors in this model. If replacing exact modular outputs by p-bit floating results after the fact, include the final conversion's own error; the unbiased claim is for the exact restored dyad. No negative output variance/correlation assumption is used.

Matched prior: unbiased stochastic rounding and probabilistic error analysis already exist, e.g. [Connolly–Higham–Mary](https://doi.org/10.1137/20M1334796) and [Ipsen–Zhou inner-product analysis](https://doi.org/10.1137/19M1270434). The contribution here is integration with the existing selected-mask exact integer evaluation and this simple range-independent, word-sized grid/variance accounting; not novelty of stochastic rounding, new dense time bounds, or a claim that finite hardware's actual product roundoff is independent. The previous row/column note records the relevant dense integer-backed scaling prior. Keep this option distinct from the separate lower bounds under adversarial intermediate product perturbations.
