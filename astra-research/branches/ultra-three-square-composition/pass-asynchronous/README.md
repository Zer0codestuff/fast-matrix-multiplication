# Unequal polynomial lengths strengthen the fixed Pass recurrence

This is a finite-catalogue improvement to the constructive Full/Mid pipeline, not a smaller global matrix multiplication exponent. The starting point is Pass's [Matrix Multiplication from Polynomial Packings](https://arxiv.org/html/2610.28627v2), especially Lemmas 3.2 and 4.1 and the primal Theorem 3.1. Use the same exact balanced catalogue and [heterogeneous type selection](../pass-heterogeneous/README.md). Nothing in the source alphabet or allowed ring needs to change.

The published round restores the two polynomial lengths to the same value after each pair of half-rounds. This is unnecessary. After one half, the exact shape symmetry Q_(a,b′)≅Q_(b′,a) allows iteration immediately at the unequal labels. Starting from a=b=1 set

    (a,b) -> (b + ceil((a+2b−1)/c), a),       c≥1.

Indeed the required right-length increment is only c(b′−b)≥a+2b−1 at this half step. This works even at c=1, where the equal reset fails its second increment. As before all source tasks at one level have the same shape, so the global batch rounding and common matrix widths from the heterogeneous proof still apply. The label recurrence only changes the polynomial shape, not the physical matrix width.

Put β=1/c, γ=1+2/c and

    λ=(β+sqrt(β²+4γ))/2.

After translating A=a−1/3 and B=b−1/3, the update is the positive linear recurrence N(A,B)=(βA+γB,A) plus a nonnegative first-coordinate error strictly less than 1. Its growth is Θ(λ^k): lower comparison with N^k follows by induction from positivity and upper comparison follows by summing the bounded additive errors against a positive Perron vector. Thus in the previous fixed-catalogue pressure condition replace the old pair-round growth ρ=1+3/(c−1) by **λ²**. The resulting condition for a finite exact ordinary matrix multiplication base below exponent τ is

    Σ_h (v_h/u)^(τ/3) > L λ^(2d).

For completeness, after selecting one fixed type length t, a half-round multiplies the number of tasks by at most the steady factor (L^t/W)^3 and divides the physical side by V/U, up to bounded padding. The final polynomial coefficient cost at bounded matrices after k such half-rounds is O(λ^(6dt k)). This gives the displayed condition by the same strict type-count margin. Choose one finite Laurent base first, then tensor that fixed base for ordinary exact extraction; no bound on preliminary Laurent degree is inferred from this schedule.

## Improved convergence in the primal parameter

For large same-left amplification depth d, the unchanged catalogue gives u=c^(2d) and log(w/u)=2d log γ+O(log d). Even with the original uniform width w and number of columns 2w−1, the c-dependent limiting threshold becomes

    3 log λ / log γ,

instead of (3/2) log(1+3/(c−1))/log γ. With z=atanh(1/(c+1))=(log γ)/2 one has log λ=z+asinh(sinh(z)/2). Since sinh(z)/2>sinh(z/2), the threshold is strictly above 9/4 for every finite c. Its expansion is

    3 log λ / log γ = 9/4 + (3/32) z² + O(z⁴),

while the equal reset has positive excess Θ(1/c). The improved family reaches fixed tolerance from the limit with c=O(1/sqrt(tolerance)) rather than order 1/tolerance, before accounting for d or the outer exactification. This is not a claim about optimized final formula size or wall-clock performance.

## An architecture-level barrier under arbitrary length schedules

Even allowing arbitrary choices of c, orientations, and unequal intermediate lengths in this shape pipeline, the **standard polynomial-effort certificate** with shared-leg width carriers cannot give an exponent below 9/4. This does not lower-bound other leaf algorithms or unrestricted ordinary MM.

For positive shifted lengths put F(A,B)=(AB)^(1/6)(A+B)^(2/3). Any legal b-update has B′≥B+(A+2B)/c. It satisfies

    F(A,B′)/F(A,B) ≥ γ^(3/4).

The same holds for the other axis by symmetry, and padding only increases F. Here is an exact single-variable proof. Let u=1+A/B≥1, t=1/(c+1)∈(0,1/2], and use the smallest allowed, unrounded B′. Then

    (F(A,B′)/F(A,B))^12 / γ^9
      = (1+tu)^2(1+t/u)^8 / [(1−t)(1+t)^9].

For fixed t the log of the numerator has its unique minimum at the positive root of u²−3tu−4=0, as follows by setting its derivative to zero; derivative sign is the sign of that quadratic. This root is at least 2 and hence admissible. At the minimizer the derivative with respect to t of the log ratio is

    16/(u+t) + 1/(1−t) − 9/(1+t).

It is nonnegative. Indeed let R=(8−4t−3t²)/(4−5t), with positive denominator here. Substitution gives

    R²−3tR−4 = 36t²(1−t²)/(4−5t)^2 ≥0,

hence u≤R. This is equivalent to the claimed derivative inequality. The minimum log ratio tends to zero at t=0, proving the potential bound. The infinitesimal balanced case shows the uniform exponent 3/4 in this length potential cannot be made strictly larger across all c.

Now consider one composable half-round with shape multiplicity s=dt fixed, and a type class selected after t copies of its same-left catalogue with amplification d. The pressure ceiling for α=3/4 follows even without any optimality claim about the catalogue or type pruning:

    Σ_h (v_h/u_source)^α / L
      ≤ w L^(α−1)/u_source^α
      ≤ (w/u_source)^α
      ≤ γ^(2dα).

Here positive widths have v_h≤L, w≤L (injective first input), and w≤(c+2)^(2d), u_source=c^(2d). The sum of type weights is the t-th power of the displayed expression. For any one W-target type of common width V from L^t source calls of width U=u_source^t, this gives

    W(V/U)^α/L^t ≤ γ^(2sα).

Thus the cube source-count ratio (L^t/W)^3 is at least (V/U)^(9/4) / γ^(6sα). Across any sequence of these half-rounds the length potential increases by at least the product of γ^α, and F(A,B) is bounded above by a constant times a+b−1. Charging terminal polynomials by the usual (a+b−1)^(6s) cancels the γ denominators in the source ratios. The charged budget is at least a constant times the product of side ratios raised to 9/4. Rounding independent counts and physical dimensions cannot improve the certificate. This argument assumes the same composable shape power s throughout the nontrivial rounds, but allows c, separator width profile, type selection, orientation and padding to vary at every step. It is an obstruction to this effort analysis, not a lower bound for the actual rank of its terminal shape.

## Reproduction

```sh
set -o pipefail
shasum -c SHA256SUMS
python3 -B verify.py | cmp - replay.json
```

The independent integer arithmetic replay verifies the exact comparison brackets, length recurrences, the quartic residual identity and positive rational samples of the per-step potential. All full polynomial packing identities are inherited from the verified heterogeneous/Full–Mid package, not claimed to be materialized at the large finite type depth.

### Certified fixed examples

The 64-bin exact pressure replay certifies thresholds **below 2.375** at (c,d)=(1,32), **below 2.410** at (2,32), and **below 2.343** at (2,64), each with an explicit finite type depth at most 8,192. At c=2 even optimized heterogeneous widths on the same balanced catalogue cannot certify exponent 3 in the old equal reset: at α=1 the normalized pressure is at most w/u<4^d, while the old polynomial factor is exactly 4^d. This comparison is scoped to the same charged catalogue architecture.

[QUANTITATIVE.md](QUANTITATIVE.md) avoids type pruning altogether with ordinary uniform widths and gives an explicit division-free native integral exact base of side exp(O(ε^−4 log³(2/ε))) below 9/4+ε.
