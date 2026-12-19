# Complete test for catalytic removal of the aspect-profile obstruction

Given two finite positive **rational** aspect measures μ,ν with equal total mass and equal first moment, and support in (0,∞), consider whether some finite positive rational measure κ can satisfy

    μ * κ ≤cx ν * κ,

where * multiplies independent points and their weights, and ≤cx is convex order. The aspect measures of matrix-product sums are of this form. Conversely every rational κ here is realizable by an ordinary matrix-product sum after uniform scaling of its weights. Thus this statement captures exactly the effect of arbitrary tensor catalysts on **the complete convex shape-profile obstruction**, not whether the original tensors actually convert.

**Theorem.** A finite κ exists if and only if either μ=ν or all the following inequalities hold strictly, writing Δ=ν−μ:

    Integral x^p dΔ(x) > 0             for p<0 or p>1;
    Integral x^p dΔ(x) < 0             for 0<p<1;
    Integral log(x) dΔ(x) < 0;
    Integral x log(x) dΔ(x) > 0.

The equality case uses the scalar unit. In the nontrivial case there is a constructive κ supported on the powers of one positive rational q. No common geometric grid is needed for the original measures.

## Necessity and reduction

The convex-order identity in [CATALYST-SPECTRUM.md](CATALYST-SPECTRUM.md) gives necessity by moments: coefficients of a product measure multiply, and the catalyst factor is positive. For the two logarithmic functions, the extra term cancels by equality of the masses or first moments, respectively. If the two original measures differ, convolution with a positive finite measure cannot erase their difference (compare their largest nonzero signed support point). Then every strictly convex test is strict. The listed powers in the intermediate range are strictly concave, giving the opposite sign.

Remove the common atomwise mass of μ and ν first. It cancels after any possible convolution. The residual measures still have the same strict tests, equal mass, equal first moment and disjoint supports. Their extrema satisfy

    min supp(ν) < min supp(μ) ≤ max supp(μ) < max supp(ν).

For if the largest source point exceeded the largest target point, the sign for large positive p would be wrong; disjoint supports rule out equality. The negative tail gives the corresponding smallest-point inequality. In particular ν has at least two support points. Write M for their common mass and m for their common mean.

## Sandwich both measures on one rational geometric grid

Take small positive rational ε. Push every point in ν to (1−ε)x+εm, retaining its weight; call the result ν_ε. For any hinge `(x−t)_+`, Jensen gives

    H_(ν_ε)(t) ≤ (1−ε) H_ν(t) + ε M(m−t)_+.

For every t strictly between ν’s extreme points, the right side is strictly smaller than H_ν(t), since ν has mass both below and above t. Choose a compact interval strictly inside those extrema containing all of ν_ε. The hinge gap is bounded below by a positive constant on that interval, after enlarging it a little if needed.

Now choose a rational q>1 sufficiently close to one. Replace each point x by its two neighbouring powers of q, with nonnegative weights chosen to preserve its mean and mass. This spreads it in convex order. Apply this to μ, obtaining μ⁺ with `μ≤cx μ⁺`. Apply it separately to ν_ε, obtaining ν⁻. The rounded ν support remains in the compact interior interval. The change to any hinge is uniformly bounded by M times the largest rounding distance, because hinges are 1-Lipschitz. Thus ν⁻ lies convexly below ν by the uniform strict gap on that compact interval. Outside the interval, H_(ν⁻) is either zero or M(m−t), so it is still no larger than H_ν. Consequently

    μ ≤cx μ⁺,            ν⁻ ≤cx ν.

The four measures can be arbitrarily close in the atom-splitting sense by taking ε small and then q close to one. All weights and grid points are rational.

## Why the strict tests survive the approximation

There are infinitely many p to control. On a compact range of p not including small neighbourhoods of 0 or 1, the strict signs have a positive margin by continuity and compactness. The approximations move each atom's mass only a small distance inside a fixed compact subset of (0,∞), so both moments and their first p-derivatives converge uniformly on compact p-ranges. Around p=0 and p=1 the original derivative signs are strict by the logarithmic tests, so the signs of the perturbed moments are forced on both sides of those roots, still exactly zero at the roots because mass and mean are preserved.

For both infinite tails use the strict extreme separation of the residual measures. For all sufficiently close approximations, some fixed positive portion of target mass at its largest original atom stays farther right than all source mass by a fixed multiplicative ratio >1. For all sufficiently large positive p it then outweighs the entire source moment, uniformly. The target's smallest original atom gives the identical argument for all sufficiently large negative p. These bounds supply the finite cutoff used in the compact argument. Thus choose ε and q small enough that μ⁺,ν⁻ retain every strict inequality.

Apply the [geometric-grid polynomial criterion](CATALYST-SPECTRUM.md) to μ⁺,ν⁻. It gives a finite rational κ with `μ⁺*κ ≤cx ν⁻*κ`, using a finite binomial multiplier. Convex order is preserved under convolution with any positive finite measure: for each positive constant y, the function x↦φ(xy) is convex if φ is. Sandwich using the two approximation inequalities, and restore the common masses removed at the start. This proves sufficiency without any condition on the original aspect grid. ∎

## Exact nongrid witness

Start with source weights `16 at 1, 8 at 4`, and target weights `8 at 1/2, 12 at 2, 2 at 3, 1 at 6, 1 at 8`. Both have mass 24 and first moment 48. Their support includes 2 and 3, which cannot both be integer powers of the same rational by unique prime factorization. Contract the target by ε=1/10 about the mean 2; round both measures onto q=5/4. The resulting nontrivial hinge polynomial has negative coefficients before multiplying, and strictly positive coefficients after multiplying by `(1+x)^128`. An independent convolution verifies the inequality on every actual nongrid breakpoint, not just the rounded grid.

Run `python3 -B catalyst_nongrid.py | cmp - catalyst_nongrid.json`. All measures and hinges are exact rational numbers. The proof, not sampling on p, establishes the general result.
