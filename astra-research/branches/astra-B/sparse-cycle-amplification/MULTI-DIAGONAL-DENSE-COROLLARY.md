# Dense width-two corollary, with a separate nondivision specification

The same ordered tape of MULTI-DIAGONAL-INCIDENCE-THEOREM.md §1 implies
an ordinary exact signed-ternary dense (n×2) by (2×n) bilinear
algorithm with (n²+O(n²log log n/log n)) ordered ring products
over every associative unital ring. This statement concerns the
multiplicative count, not the runtime, full arithmetic complexity,
unrestricted thin exponent, or a full square matrix multiplication.
Leading 1 in the commutative characteristic ≠2 field model was already
obtained by Brockett and Dobkin (1976); the distinctions asserted here
are no division/signed ternary, any associative ring (hence including
characteristic 2), and the accompanying exact masked theorem.

## A. Translation of the affine-incidence algorithm

Index dense rows by (a,b), columns by (x,y) in F_q². Every dense
output has a unique offset (τ=y-ax-b). For each (τ∈F_q),
use exactly the same group schedule and intercepts as in the
incidence theorem, but assign y_i = a_i x_i+b_i+τ. The exact matches
in each offset cover those q³ coordinates once and only once.
All q offsets therefore partition the n² dense coordinates, n=q².
The column-difference types of off-diagonals do not change and their
offsets increase by τ, so across *all* translated masks the correction
pool is simply bounded by {x-f(a)∈S}, regardless of offset. Each has
the same H0,H1 formulas on the same input vertices, including when
that coordinate is itself a desired output of another group; no
chosen output value is used as input to the H products. Compute each
only once globally. Counts are private (k+1)q⁴/k, plus at most
2q³|S|, since choosing a, type, b and y specifies a unique pool point.
There is no extra summation across offsets because a requested
output belongs to only one of them.

The explicit replay lifts *all* q=9 masks, checks each of the 6561
output coordinates is emitted once, and compares all outputs with
ordered noncommuting 2-by-2 integer blocks. The large-q asymptotic
is proved by the affine construction and not extrapolated from this
small non-winning case.

## B. Independent completely explicit dense grid (no norm or probability)

Let k=3^d≥3, R=k³ (or another sufficiently large power of 3),
and V a size-k additive subspace of F_R. Index rows and columns
by (G=F_R^{k-1}), so (n_0=R^{k-1}). Let S be all difference
labels with at least one coordinate zero; (|S|≤(k-1)n_0/R).
Enumerate V* as λ_1,…,λ_(k-1). For each target difference t in G,
choose direction vector (s_i=-t_i/λ_i). If it is zero (only at
t=0), choose any nonzero s with a coordinate zero. Then for all
λ∈V*, t+λ s∈S: for nonzero t this follows at the coordinate i of
λ=λ_i, and for zero t it follows at the zero coordinate of s.
This elementary division is label arithmetic in characteristic 3.

For each t and each slope-label coset of the size-k subgroup Vs,
match row (a) to column (a+t) for all a in the coset. All requested
dense outputs occur exactly once, by their unique difference
t=column−row. Every cross pair among two distinct coset members has
difference t+λ s∈S. Use the same literal H0,H1 products banked per
(row,column) correction pair. Private cost is (n_0²(1+1/k)),
and correction cost at most (2n_0|S|). Thus for R=k³, total is
(n_0²(1+O(1/k))), with
(k=Θ(log n_0/log log n_0)). For arbitrary n tending to infinity
choose the largest member (n_0(k)) of the grid sequence not
exceeding (sqrt n). Since successive k differ by factor three,
their log n0 values have a bounded ratio, so
(k=Θ(log n/log log n)). Partition rows and columns into blocks
of size n0 and pad the last block on each side by zero. No padding
occurs in the inner width, and ((n+n_0)^2=n²+O(n^{3/2})). This gives
the stated asymptotic for every n, with an explicit schedule. The
field-valued coefficients of the output tensor itself are 0, ±1 only.
For k=3 an exact factor count can be obtained on the 729-label
grid (F_{27}^2): pool (|S|=53), hence upper
(708588+77274=785862), compared to the Hopcroft–Kerr formula 797526
for this same dense width-two size. This is a comparator, not a
claim that no other algorithm improves the finite 729 price.

## Literature boundary

Hopcroft and Kerr, https://doi.org/10.1137/0120004, give
(lceil(3pn+max(n,p))/2ceil) in the noncommutative model,
where p and n are the outer sizes. Brockett and Dobkin,
https://doi.org/10.1137/0205041 (and published correction
https://doi.org/10.1137/0207021), already give n²+o(n²) for thin
products with multiplication and division by two. Modern comparison:
Keewoo Lee, https://arxiv.org/abs/2612.07975v2 §1 and Thm 1.1,
states the Brockett–Dobkin leading constant in characteristic ≠2
and proves Θ_alpha(n²) for polynomial thin width for every field,
with constants depending on α. This note does not improve that
width range or claim literature priority outside the stated
nondivision leading-count and mask comparisons. A further primary
literature review for leading 1 in characteristic 2 remains prudent.
