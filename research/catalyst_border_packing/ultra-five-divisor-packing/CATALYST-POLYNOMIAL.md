# Polynomial positivity and matrix-product catalyst size

For every integer r≥1 there is a fixed finite set of ordinary matrix-product formats with the following property. A family using Θ(a²) source calls and about five times as many target calls has an exact tensor catalyst, but its smallest possible largest catalyst dimension M satisfies

    log₂ M = π a^(r+1) + O(a^r)       (a≥2^r).

The error constant can be taken independent of r. The lower bound allows every nonzero tensor catalyst, not only matrix-product sums, and arbitrary linear border restrictions. The upper bound is exact by coordinate restrictions over every field. The statement also holds if one minimizes just the larger of the two saturated outside dimensions.

In particular, no constant C bounds all such minimum dimensions by 2^(N^C), where N is the number of source calls. This remains true along families with polynomially bounded base widths: take a=2^r, then N=Θ(4^r), the largest base width is O(N), and

    log₂ log₂ M = (1/4) (log₂ N)^2 + O(log N).

These are finite conversions of sums of independent matrix products. Two modes are saturated. The middle mode is not, and there is no scalar-rank, running-time, or exponent claim.

## Encode any integer polynomial

Let G(x)=sum g_i x^i be any integer polynomial of degree d, with g_0,g_d>0. Put

    A_i = 2 (|g_(i−1)|+|g_i|+|g_(i+1)|),    0≤i≤d,
    B(x) = 5 A(x)+(2x^(−1)−5+2x)G(x),

where unspecified g_i and A_i are zero. Since g_0,g_d>0 and A_i dominates the absolute terms on the interior, both A and B have nonnegative integer coefficients, and A−G does too. Interpret A_i as the number of source packets of slope index i, and B_i as the number of target packets of slope index i. The target packet has dimensions

    MM(1, b_i, c_i),          b_i=2^(i+1),   c_i=2^(d+1−i),
    −1≤i≤d+1.

The source packet at index i has dimensions MM(1,5b_i,5c_i). There are at most d+1 source formats and d+3 target formats. The two outside dimensions match, because B−5A vanishes at 2 and at 1/2. For the upper-bound family below, the middle dimensions are 25·2^(d+2) A(1) and 2^(d+2)[5 A(1)−1].

**Claim.** The source converts to the target with some arbitrary border catalyst if and only if G(x)>0 for every x>0. Whenever the answer is yes, an exact ordinary matrix-product-sum catalyst exists. Without any catalyst, border conversion holds if and only if G has nonnegative coefficients.

For necessity, normalize each base aspect b_i/c_i by multiplying it by 2^d, so aspects are 4^i, and use the canonical aspect-profile obstruction of [CATALYST-SPECTRUM.md](CATALYST-SPECTRUM.md). Its signed weight polynomial is 2^(d+1)[B(x/2)−5A(x/2)]. The grid hinge polynomial is therefore 3·2^(d+1)G(2x). Any actual border catalyst has a positive canonical measure with atoms u_h/v_h and weights v_h, where u_h,v_h are the two quotient dimensions. Replace each atom by a mean-preserving mixture of its neighboring powers of four. For every grid breakpoint 4^k, the function (4^i s−4^k)_+ is affine between adjacent grid powers in s, so the exact hinge differences do not change. The resulting weighted Laurent polynomial K' with nonnegative coefficients is nonzero and G(2x)K'(x) has nonnegative coefficients. For any positive real x this product is strictly positive, proving necessity. If no catalyst is present, the same argument just says that G has nonnegative coefficients.

For sufficiency, any such positive G has a nonzero polynomial multiplier K with nonnegative integer coefficients and GK coefficientwise nonnegative. For example, factor G over the reals. Each negative real root contributes a positive-coefficient linear factor. Each nonreal conjugate pair admits a positive integer multiplier by the sine construction below, and there are no other roots. This existence argument does not require the roots to be rational. Write D=deg K. Use K_j copies of MM(1,2^j,2^(D−j)) for the catalyst at each index j. After taking tensor products, both widths depend only on the combined index i+j. Set X=GK. Since A−G≥0, exactly X_q of the (AK)_q source blocks can be split at every combined index q. An unsplit block accommodates five identical target slots. A split block accommodates two slots of widths (b/2,2c) and two of widths (2b,c/2); both sums equal (5b,5c). The new count polynomial is 5 AK+(2x^(−1)−5+2x)X=BK. Separate diagonal placements preserve the independence of all target right operands. Thus ordinary coordinate restrictions give all desired tensor coefficients exactly. When G has nonnegative coefficients, take K=1, the scalar multiplicative identity.

## Small-angle roots force large tensor modes

Suppose G has a nonreal root of argument θ with 0<θ<π. The ordinary polynomial obtained by shifting G(2x)K'(x) to constant order zero must have degree at least π/θ. Otherwise, when evaluated at that root divided by 2, all its nonzero summands lie in a common open half-plane. In particular, if s is the largest index minus the smallest in K', then

    s ≥ π/θ−d.

The two extreme nonzero indices in K' can each be at most one grid step outside the aspect range of the original catalyst. The ratio between the largest and smallest original aspects is therefore at least 4^(s−2). Each original aspect lies between 1/d_V and d_U, where d_U,d_V are the catalyst's two concise outside dimensions. Consequently

    log₂ max(d_U,d_V) ≥ π/θ−d−2.

Removing redundant variables from the catalyst can only decrease its dimensions. This proof applies even when the catalyst tensor has no ordinary packet decomposition and when the conversion is only a border restriction.

## An integer multiplier with controlled height

For a conjugate pair ρ exp(±iθ), write its normalized factor as Q(x)=1−2 cos(θ)x/ρ+x²/ρ². If θ≥π/2 take K=1. Otherwise choose N=ceil(π/θ)+5 and put D=N−2. The real coefficient list ρ^(−j) sin((j+1)π/N), 0≤j≤D, gives a positive product with Q. Indeed the interior coefficients of this product are the sine entries multiplied by 2 cos(π/N)−2 cos θ, with the appropriate power of ρ. Its two endpoint coefficients are also positive.

For the applications here ρ≥1. Multiply the list by H=512 N⁴ ρ^(N+2), then round each entry to within one of an integer. The difference of the two cosines with factor two is ≥20π/N³. To see it, θ≥π/(N−5), so θ−π/N≥5π/N², and 2 sin u≥4/N over that integration interval. Also each sine entry is ≥2/N. The unrounded interior margin is then bigger than 4, while a coefficient changes by at most 4, since 1+2/ρ+1/ρ²≤4. The rounded entries remain positive. Thus the product with Q is coefficientwise positive. The resulting multiplier has degree N−2 and

    log₂ ||K||_1 ≤ (N+2) log₂ ρ + O(log N).

For the general positivity claim when ρ<1, an arbitrarily large common scaling before rounding still preserves the finitely many strictly positive coefficients. Only existence is needed there. Multiplying the integer multipliers of the individual quadratic factors gives an integer multiplier for G, with additive degrees and additive log coefficient sums. For the tensor catalyst produced from K, all three mode dimensions are bounded by 2^D ||K||_1.

## A family with arbitrarily high powers in the exponent

Take z=x−1 and

    G_(a,r)(x) = (a z−1)^2 + z^(2r),           r≥1, a≥2^r.

Its degree is 2r and its constant and leading coefficients are positive. It is positive on the whole real axis, since the two squares have no common zero. Its sum of absolute coefficients is G_(a,r)(−1)=(2a+1)²+4^r, because the coefficient signs alternate. Hence A(1)=2[3 G_(a,r)(−1)−g_0−g_(2r)]=Θ(a²), with absolute constants, and B(1)=5 A(1)−1. The source and target format counts are 2r+1 and 2r+3, independent of a for fixed r. The coefficient of x is negative, so no uncatalyzed border conversion exists.

The roots of G come from a z−1=±i z^r. Each sign has one root in the closed disk |z−1/a|≤1/a. The map z↦1/a±i z^r/a takes the disk into itself and has derivative norm at most r·2^(r−1)/a^r≤1/2 there. It also maps the smaller disk of radius 2 a^(−r−1) into itself, since (1+2/a^r)^r≤2. On the smaller disk its derivative norm is ≤2r/a^r. Comparing the fixed point with the first iterate at 1/a gives

    z = 1/a ± i a^(−r−1) + O(r a^(−2r−1)).

Their x-roots are a conjugate pair of modulus at least 1 and at most 1+O(1/a), with positive argument θ=a^(−r−1)(1+O(1/a)) in the upper half-plane. These constants are uniform: r/a^r=O(1/a) and the estimates bound θ away from zero relative to a^(−r−1), for large a. Finitely many small a can be included by increasing the constants, since none of the roots is real.

For r≥2, any of the other roots has |z|>2/a, since |z|≤2/a implies |z−1/a|=|z|^r/a≤1/a and places it in the first disk. Thus

    a/2 ≤ |z|^(r−1) ≤ 3a/2,       |z|≥2.

From z^(r−1)=∓i(a−1/z), its argument in absolute value is ≥(π/2−1/(2a−1))/(r−1). Adding 1 to z decreases the absolute argument by at most a factor of two, since 1+z has argument between those of 1+exp(i arg z) and z. Every such x-root has |x|≥1 and |arg x|≥1/[2(r−1)]. Hence every other conjugate factor needs only O(r) multiplier degree; its radius is at most 1+(3a/2)^(1/(r−1)).

The near-real pair forces log₂ M≥π/θ−2r−2. In the exact upper construction, that pair contributes π/θ+O(1) to the multiplier degree and O(a^r) to the log coefficient sum. All far pairs together contribute O(r²) to the degree and O(r² log a) to the log coefficient sum. These are O(a^r) throughout a≥2^r. Applying the explicit packet construction proves the claimed matching leading term. The double-log formula for a=2^r now follows from log₂ N=2r+O(1). Since the largest width is ≤5·2^(2r+2), even explicitly listing the base sparse coefficients uses size polynomial in N. The catalyst lower bound is not an artifact of binary encoding of enormous base widths.

## An upper bound for the whole encoded class

For any positive integer G in this construction, let H=max_i |g_i|. There is an exact catalyst with

    log₂ log₂ (M+2) = O(d²+d log(H+2)+1).

Here the constant is absolute and M denotes the optimum. This sharpens the polynomial-width conclusion into a worst-case order for this encoded class, not for general matrix-product sums. With N=A(1) and largest width N^O(1), we have H≤N and d=O(log N), so the entire class has log₂ log₂ (M+2)=O((log N)^2). The a=2^r family attains this order.

To prove the bound, take the primitive integer square-free part F of G by retaining each distinct irreducible factor once. Its Mahler measure is at most that of G and hence at most (d+1)H. The measure bound follows from its product formula and the mean of log |G(e^(it))| on the circle. Write m=deg F. For roots α,β of F, their distance is at least

    2^(−m(m−1)/2) · Mahler(F)^(−m+1).

Indeed the square root of the absolute discriminant is a nonzero product of pair distances times |lead(F)|^(m−1), and is at least 1. Bound all distances except this one by 2 max(1,|α_i|) max(1,|α_j|) and extend the upper product by the missing bound, which is at least one. Apply the result to each nonreal root and its conjugate. Its modulus ρ lies between 1/(H+1) and H+1 by the ordinary root bound for G and its reciprocal. Since 2ρ θ≥2ρ sin θ, all the multiplier degrees are at most 2^O(d²+d log(H+2)). The coefficient-height bound extends to ρ<1 by using H_amp=512 N_0^4 max(1,ρ)^(N_0+2) max(1,1/ρ)^2 for the sine length parameter N_0. The extra max factor controls the rounding error when ρ<1. The log of the coefficient sum is O(N_0(1+|log ρ|)+log N_0), so multiplication over at most d conjugate factors and the explicit packet construction give the bound. Constant polynomials and polynomials with no nonreal roots already have K=1.

## Replay and provenance

    python3 -B catalyst_polynomial.py | cmp - catalyst_polynomial.json
    shasum -a 256 -c CATALYST-POLYNOMIAL.sha256

The replay uses provisional numerical roots to propose explicit integer coefficients for small and moderate cases. It accepts them only after exact convolution and transport checks. It independently checks 4,416 tensor coefficients by labeled literal expansion in a small case. The lower bounds are certified using rational contraction and a rational enclosure for π. For example, r=4,a=16, with 7,488 source calls and 37,439 target calls, forces at least one catalyst outside mode of dimension ≥2^3,499,649. Only the exact lower certificate and base dimensions are materialized at that size; the exact upper bound is the closed construction in the proof.

See [CATALYST-POLYNOMIAL-PRIOR.md](CATALYST-POLYNOMIAL-PRIOR.md) for what the literature already gives.
