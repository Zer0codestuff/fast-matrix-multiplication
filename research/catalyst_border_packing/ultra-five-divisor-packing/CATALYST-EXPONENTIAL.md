# Sharp exponential catalyst size for fixed matrix-product formats

For positive integers m, the two outside-saturated sums below have an **exact** ordinary matrix-product catalyst. Nevertheless, every arbitrary tensor catalyst, even when a border restriction is allowed, needs an exponentially large mode.

Let `M_m` be the smallest possible largest catalyst mode dimension (one may instead minimize the larger of the two saturated outside mode dimensions). Then

    π sqrt(m) − O(1) ≤ log₂(M_m) ≤ π sqrt(m) + O(log m).

In particular `lim log₂(M_m)/sqrt(m)=π`.

Both sides use only fixed ordinary matrix-product formats, independent of m. The source has 4m calls and the target has 20m−1. The uncatalyzed conversion fails even on the border. The proof gives the same asymptotic minimum over every coefficient field, with exact positive constructions over the original field. This is a fixed-resource catalysis result, not a scalar bilinear rank, running-time, or exponent claim.

## The base packets

Use the formal variable x to record an integer slope index. A target type with index i is `MM(1,8·2^i,8·2^(−i))`. The available i are −1,0,1,2,3, so all widths are positive integers. A source at index i has both widths multiplied by five. Put

    G_m(x) = m − (2m−1)x + m x²,
    A(x) = 2m + 2m x²,
    B(x) = 5A(x) + (2x^(−1) − 5 + 2x) G_m(x).

Source counts at each slope are the coefficients of A; target counts are those of B. Explicitly:

| Side | Packet format | Count |
|---|---|---:|
| Source | MM(1,40,40) | 2m |
| Source | MM(1,160,10) | 2m |
| Target | MM(1,4,16) | 2m |
| Target | MM(1,8,8) | m+2 |
| Target | MM(1,16,4) | 14m−5 |
| Target | MM(1,32,2) | m+2 |
| Target | MM(1,64,1) | 2m |

The outside dimensions agree at (400m,100m). The third dimension is not saturated, and is not required: each source width product is 1600, each target width product is 64. One can uniformly scale the outer row axis and both width axes if desired, without changing any conclusion. Thus neither a single row nor a unit width is essential.

## A lower bound against every arbitrary tensor catalyst

Use the [canonical aspect measure of a catalyst](CATALYST-SPECTRUM.md). Its atoms have positive rational aspect ratios r=u/v, with weights v from the canonical slope layers. Any actual border conversion must make the signed aspect measures convexly ordered after multiplication by these atoms and weights. The aspect of a base packet at index i is 4^i, with weight equal to its second width. The signed measure difference on those points has Laurent polynomial

    D(4x) = 8 [B(2x)−5 A(2x)].
    
The dyadic-grid calculation in the spectrum theorem, here with ratio q=4, relates the hinge polynomial H to D by `D(4x)=(x−1)(4x−1)/(3x)·H(x)`. Because the displayed stencil becomes `x^(−1)−5+4x` at 2x, the base hinge polynomial is therefore

    H(x) = 24 G_m(2x).

**Round arbitrary catalyst atoms onto the same grid.** Replace an atom r between two adjacent powers of four by its mean-preserving mixture of those two endpoints. At every base grid threshold 4^k, this leaves its entire hinge contribution unchanged: that contribution is a signed sum of `(4^i r−4^k)_+`, each affine in r between adjacent powers of four. Before rounding every hinge was nonnegative. After rounding the combined measure is supported on the grid, so agreement at grid breakpoints implies all hinges remain nonnegative. Every original atom produces at most two positive rounded coefficients.

Let K be the rounded catalyst's weighted polynomial, including the factor of the atom ratio in each weight as in [the hinge convolution formula](CATALYST-SPECTRUM.md). The coefficients of `G_m(2x)K(x)` are nonnegative. Make the substitution y=2x and write w_j for the nonnegative coefficients of K(y/2). On any **consecutive positive run** of this finite sequence we have

    w_(j−1) + w_(j+1) ≥ (2−1/m) w_j,

with zeros at the adjacent positions just outside the run. Multiply by the positive sine eigenvector of the path adjacency matrix and sum over a run of length s. The sum gives `2 cos(π/(s+1)) ≥ 2−1/m`. Consequently every positive run has length at least

    L_m = ceil(π / arccos(1−1/(2m))) − 1 = (π+o(1)) sqrt(m).

Some run exists since the catalyst is nonzero. Its first and last grid positions differ by at least L_m−1. The original catalyst ratios producing those two positions can each be at most one grid step toward the other; hence the original catalyst ratio span is at least `4^(L_m−3)`. For an arbitrary tensor catalyst with outside dimensions d_U,d_V, every canonical ratio u/v is between 1/d_V and d_U. Therefore

    d_U d_V ≥ 4^(L_m−3),       max(d_U,d_V) ≥ 2^(L_m−3).

This is a necessary bound for actual arbitrary catalysis, proved using only the primary hinge obstruction, even with nongrid catalyst ratios and no restrictions on the catalyst's radicals.

## Explicit exact conversions and matching upper bound

Choose a finite polynomial `K(x)=sum_(j=0…D) K_j x^j` of strictly positive integers such that G_m K is coefficientwise nonnegative. For every j use K_j catalyst packets

    MM(1, 2^j, 2^(D−j)).

Their product with a base target of index i has widths `(8·2^(i+j),8·2^(D−i−j))`. Thus width depends only on the combined slope index; source widths at the same combined index are five times larger. The combined count polynomials are AK and BK. Set `X=G_m K`; then `0≤X≤AK` coefficientwise, because `A−G_m=m+(2m−1)x+m x²` has nonnegative coefficients.

At combined index q, choose exactly X_q source blocks to split. There are two ways to fill each source block:

- **Retain:** five identical target slots all at index q.
- **Split:** two target slots at q−1 and two at q+1. If the q-slot widths are b,c, these are two each of `(b/2,2c)` and `(2b,c/2)`; their two summed widths are exactly 5b,5c.

These assignments produce precisely BK, by its polynomial definition. Pack the matching outside blocks and all target right operands on separate diagonals. The independent targets retain their distinct middle matrices. This is an exact ordinary transport, not a limit or an invocation of real fractional transport.

To make K economical, choose an even integer N with

    N ≥ π sqrt(m) + 4,
    N = π sqrt(m) + O(1).

For example, multiply a rational upper approximation to π of error O(1/m²) by ceil(sqrt(m)), add 4, and round up to even. This gives N≤16 sqrt(m). On the path of length L=N−1 use the positive sine eigenvector values `s_j=sin(π(j+1)/N)` for j=0,…,L−1. Its eigenvalue λ is at least `2−(π/N)^2`, so

    λ − (2−1/m) ≥ 1/(4 m^(3/2)),     min_j s_j ≥ 2/N ≥ 1/(8 sqrt(m)).

Indeed 1−(π sqrt(m)/N)² is at least (N−π sqrt(m))/N≥4/N; use N≤16 sqrt(m) and the elementary sine chord inequality. Round `4096 m² s_j` to positive integers K_j, within error one in each entry. The eigenvector inequality has margin at least 128 before rounding; rounding changes its left-minus-right side by less than four. Therefore G_m K has nonnegative coefficients including the endpoints. All K_j are polynomially bounded in m and D=L−1=π sqrt(m)+O(1). The three catalyst modes have dimensions respectively `sum K_j 2^j`, `2^D sum K_j`, and `sum K_j 2^(D−j)`. Each is bounded by `(D+1)(4096m²+1) 2^D`. Since arccos(1−1/(2m))=1/sqrt(m)+O(m^(−3/2)), the lower bound gives L_m=π sqrt(m)+O(1). Together these prove the stated additive logarithmic bounds and leading constant π. The middle-mode factor D+1 does not change it.

## Provenance

The quadratic support-width threshold is classical, and geometric-grid polynomial constructions for trumping are known. The fixed-format exact tensor realization and the bound against arbitrary tensor catalysts are distinguished in the [primary literature check](CATALYST-EXPONENTIAL-PRIOR.md).

## Exact replay

    python3 -B catalyst_exponential.py | cmp - catalyst_exponential.json
    shasum -a 256 -c CATALYST-EXPONENTIAL.sha256

The program calculates rational sine approximations using the alternating series and Machin's arctangent identity. It rechecks polynomial positivity and every width and multiplicity equation with integers, without expanding large catalysts. For m=1,2 it uses smaller explicit K and checks separately labelled literal tensor-product terms, including zero support. The lower-bound run length is also independently computed without trigonometry by the exact characteristic recurrence of the path adjacency matrices.
