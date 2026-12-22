# F228 — Systematic weighted-bank improvement, independently replayed

This is a delta to B's odd/mixed-characteristic relative-label bank, concurrently derived and incorporated by B. It keeps the trace tape and literal bank keys unchanged, and establishes the weighted code accounting and resulting exponent. It is not a separate priority claim.

Use an injective systematic binary generator g(z)=(z,h(z)), h:F₂^ℓ→F₂^{L−ℓ} linear. For each nonzero binary relative index z, the sign multiplicity 2^{wt(z)} from the odd-characteristic wrapping maps cancels the 2^{-wt(z)} factor of its own systematic physical support exactly:
    2^{wt(z)} 2^{-wt(g(z))} = 2^{-wt(h(z))}.
The key itself still stores the exact signed relative field value; this is a count improvement, not a way to forget signs. Let the columns of h be uniform independent binary vectors. For each z≠0 the resulting bits are independent Bernoulli(1/2), so the expected weighted sum is
    (2^ℓ−1)(3/4)^{L−ℓ}.
Conditional expectation by columns attains this value, and injection of g is automatic (even if a small finite fixture's potential exceeds 1). The ordinary erasure bad-difference bound (using full wt(g(z))) is no greater than the weighted bound. The field-price q and the fixed number of classes are unchanged.

Write c₀=log₂(4/3), k=2^ℓ, ℓ≈γ L, q≈k^λ. Relative bank exponent is γ(λ+1+c₀)−c₀. As in B, choose β with τ/γ<β<1 first and choose λ>1 sufficiently close to 1 both for helper overhang and positive bank margin. Uniform tiling then supports
    α < c₀/(2+c₀) = 0.171855509242725… .
The trace tape and CRT across prime-power components give the same leading product count with power-saving excess over rings of any fixed positive characteristic, under the audited tape hypotheses. Characteristic 2-power already has the stronger 0.20751875… from C903. The formula does not cover characteristic zero or a signed-ternary arbitrary-ring scope.

Independent exact fixture `f228-systematic-index-bank/replay_systematic_weighted_code.py` enumerates all 4,096 random complement generators for L=7,ℓ=4: mean 405/64, conditional-expectation construction 23/4, visually distinct output bank keys (377,568, from 984,960 uses) all within the 1,789,952 billed upper bound. Real physical x/y XOR differences and odd q=19 signed difference keys are checked. The small fixture checks identity/counting only, not competitive rates or the separate rich tape. No publication.
