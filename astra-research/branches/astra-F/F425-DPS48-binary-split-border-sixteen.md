# The same DPS48 binary core has split border rank at most 16

Let R be the integral last-sixteen residual of the D1069 computational tape at (-1,-1,-1) and R₂ its reduction modulo 2. F424 gives ordinary rank_F₂(R₂)≥17 and ordinary rank_Q(R)≤16. There is also a **split binary Laurent arc of length sixteen and exact maximal pole two for the identical R₂**. Thus, for the same fixed tensor, ordinary binary rank is strictly greater than binary split border rank. Geometric border rank is at most 16 as well, but no matching lower border rank is claimed. The result concerns the isolated DPS48 residual, not unrestricted 4×4 matrix multiplication.

## Formal specialization

The D1069 identity has 48 slots over the integral ring with the inverted factors t₀,t₀−1,t₁,t₂,t₂−1. For the first 32 slots, no atom denominator involves any t_a−1: only t₀,t₁,t₂ are inverted in those slots. Over the actual base F₂ introduce s and specialize
[
 t_0=1+s,qquad t_1=1,qquad t_2=1+s .
]
The two required differences t₀−1,t₂−1 are both s, so the complete identity holds over F₂((s)); t₁−1 is not needed. The exterior 32 terms are regular and have specialization at s=0 equal to the mod-2 reduction of the original exterior terms at (-1,-1,-1). This follows termwise by commuting integral evaluation and reduction: both triples become (1,1,1), and the exterior denominators are units there. The sum of the 16 core slots is exactly the target minus those exteriors over the Laurent field and hence is regular. Its value at s=0 is exactly R₂. This is a genuine split degeneration over the literal field, not field descent from an algebraic closure, and individual slots need not be regular.

## Exact check including the full ambient tensor

A separate standard-library program reads the pinned D1069 sparse Laurent coefficients, substitutes symbolically in F₂[s], uses nonnegative integers as polynomial bitsets, and clears all slot denominators. For the standard path the common denominator has degree four and valuation two; every one of the last 16 atoms is active and has valuation exactly −2. The replay verifies all 4,096 full cleared Brent coefficients. The summed core numerator is exactly divisible by s², and extracting its next coefficient gives 1,068 nonzero entries. The **entire** 16×16×16 limit agrees with D961 after binary reduction (all 4,096 coordinates), not only the 124 nonzero coefficients in the concise projection. The verification makes no claim that the corresponding full rational gauges agree.

The additional monomial paths t₀=1+s^a, t₂=1+s^c, t₁∈{1,1+s,1+s²,1+s³} for a,c∈{1,2,3} were tried as a falsification check on the arithmetic and a limited search for slot collapse. All 36 give the same binary limit and all 16 slots remain active. This does not exclude other Laurent paths or any ≤15 border upper.

Replay: `python3 f425-replay/verify_F425_binary_Laurent_core.py`. The DPS reference for the rational seed is [Dumas–Pernet–Sedoglavic, arXiv:2603.18699v3](https://arxiv.org/abs/2603.18699v3). The directly used data are the pinned D1069 extension, F421/D961 identification and F424 ordinary-rank obstruction. D994's separate residual degeneration was only in odd characteristic; this one is direct in characteristic two without reducing its forbidden even leading denominators.
