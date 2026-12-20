# A quantitative native-integer finite base bound

For this particular asynchronous Full/Mid compiler, there is an explicit division-free integral **exact** base of side

    exp(O(ε^(−4) log³(2/ε)))

with rank below side^(9/4+ε), for 0<ε<1/4. The construction is valid over any associative unital ring, by ordered bilinear coefficient expansion. The claim is about the finite base size, not about its practical utility, the bit height of its coefficients, or a best possible dependence on ε across all methods. [Shpilka, ECCC TR26-281](https://eccc.weizmann.ac.il/report/2026/281/) already gives the general form exp((1/ε)^{O(1)}) by another explicit pipeline.

Uniform separation suffices here; no extra type-selection power is needed. Let ℓ=log(2/ε), choose c=Θ(ε^(−1/2)) and d=Θ(ε^(−3/2)ℓ) with sufficiently large absolute constants, put u=c^(2d) and use w exact balanced targets. Take width w and L=2w−1 carrier calls. Write g=log(w/u).

The expansion from README makes 3 log λ / log(1+2/c) ≤9/4+ε/8 at those c. The Cauchy–Schwarz bound w≥(c+2)^(2d)/(d+1) gives g=Θ(ε^(−1)ℓ) and log w=O(ε^(−3/2)ℓ²). Thus the steady exponent

    [3 log(L/w) + 6d log λ] / g

is at most 9/4+ε/4: the fixed factor (L/w)^3 is ≤8, and relative loss from log(d+1) in the denominator is O(ε) with arbitrarily small absolute constant by increasing the choice of d.

## Preliminary finite base

Use terminal physical cap 4u. Reverse padding gives initial side v_k at least 2u(w/u)^k and at most 4u(w/u)^k. Source task counts are O(w³ (L/w)^(3k)) from the common-batch rounding argument. The shifted polynomial label recurrence grows at most O(c)·λ^k, by summing a bounded error through the positive Perron vector. Thus at bounded leaf physical matrices the Laurent scalar-product count is

    r_k ≤ exp(O(dℓ + log w)) · [ (L/w)^3 λ^(6d) ]^k.

This includes the terminal cap u³ and the coefficient length starting constants. Choose k=Θ(ε^(−3/2)ℓ), so kεg dominates the fixed log prefactor, obtaining r_k < v_k^(9/4+ε/2). At this choice log v_k=Θ(ε^(−5/2)ℓ²), up to constants in the integer parameter choices.

## Degree budget and final division-free exactification

The complete half-round encoder/decoder has Laurent exponents in magnitude at most D₀=O(d·w⁴) before composition, independent of input polynomial lengths. The separator's Lagrange pole/order bounds give w⁴ (carrier L≈2w), and the primal/dual charts have parameter exponents bounded independently of a,b; their combinatorial polynomial shifts change coordinate indices, not approximation parameter powers. Substitute the primal/dual parameter by a sufficient integer multiple in the exponent to suppress the outer separator poles. Tensoring 2d factors and the three physical orientations adds their exponent spans.

Compose with successively rescaled inner parameters. If a partial chart has maximal factor exponent in magnitude P, using inner parameter raised to 3P+1 suppresses every outer product of poles. The new magnitude is at most P+(3P+1)D₀. Thus after k half-rounds the log exponent bound is O(k log D₀)=O(k log w). Terminal full interval products can use monic evaluated truncated convolution over Z (one Laurent slot per output interval coefficient). Their factors have pole/order at most O(d(a+b)²); using a last sufficient rescaling changes the log bound by at most O(log d+k log λ). This leaves an integral Laurent base with max magnitude D, log D=O(ε^(−3)ℓ³), and the same r_k. At no stage is degree assumed to grow linearly in k.

Now tensor this fixed base H times. The factor degrees have length O(HD), and the full output has no negative powers and has the ordinary MM as constant term. Expanding the two input polynomials gives at most O((HD)²) exact ordered copies of the r_k^H products, followed by the coefficient at the negative of the two encoded input degrees. This removes the approximation with integer coefficients and no division. Since log D/(ε log v_k)=O(ε^(−3/2)ℓ), choose H=O(ε^(−3/2)ℓ) to absorb even this quadratic factor in the strict exponential gap. The side v_k^H has the claimed log size. Ordinary block recursion on that exact fixed base therefore gives full arithmetic complexity below the specified exponent, with a constant depending on ε.

For comparison only, doing the analogous accounting with the published equal reset uses c=Θ(ε^(−1)), d=Θ(ε^(−2)ℓ), k=Θ(ε^(−2)ℓ), and H=O(ε^(−2)ℓ), resulting in a conservative exp(O(ε^(−5)ℓ³)) finite-base bound in that implementation. This is not a lower bound on what an optimized equal-reset extraction or a different method can achieve.

As a nonuniform arithmetic consequence, tune ε on input size n to (log n)^(-1/5)(log log n)^(3/5). The resulting explicit family uses

    n^(9/4) · exp(O((log n)^(4/5)(log log n)^(3/5)))

scalar ring operations. Indeed v is then below n for sufficiently large n, selecting the next block-power costs only v^{O(1)}, and all encoders and decoders of the fixed finite base can be implemented densely with v^{O(1)} overhead. The two exponents ε log n and log v have the displayed order. This is not a bit-complexity bound, nor a comparison to an optimized dependence in other constructive 9/4 proofs.
