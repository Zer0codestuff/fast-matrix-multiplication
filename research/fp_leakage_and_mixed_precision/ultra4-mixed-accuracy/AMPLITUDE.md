# Quantitative spurious error, not just qualitative zero failure

Under the exact-linear-stage model in README.md, one can bound the size
of the deterministic leaking output. There are two results below: a
general accuracy-versus-leakage inequality for arbitrary real factors
and a much stronger per-output amplitude bound for ternary factors.
Both concern unbounded exponents by default; the last section records
when the ternary jump can be fitted within a finite exponent window.

## A general tradeoff for selected outputs

Choose a set of C output positions and use binary nearest-even at
possibly different leaf significand precisions p_s. Define:

- E: supremum of |F(A,B)_(i,k)−B_(j,k)|/||B||_max for the selected
  outputs and correct-row elementary A=E_(i,j).
- Z: supremum of |F(A,B)_(i,k)|/||B||_max for those outputs and
  wrong-row elementary A=E_(i′,j), i′≠i.

Both suprema can take B with finite dyadic entries, since away from
thresholds the displayed output values are continuous and limits
approaching a threshold suffice.

If nC>r, then

    E + K Z ≥ 1,
    K = (2/ln 2) √((m−1)n C) Σ_s 2^(p_s−1).                 (1)

This implies a strictly positive deterministic off-row error floor for
fast accurate algorithms, not just the existence of some spurious value.
It is usually much smaller than the specialized ternary floor below.

### Proof

Fix a wrong-row elementary input for a selected output. Isolate a
jump of one right-projective group across b·B=t>0 as in README.md.
The minimum achievable ||B||_max on that hyperplane is t/||b||₁;
take B proportional to the coordinate signs of b. Points avoiding
other threshold hyperplanes are dense within the given hyperplane,
so the two one-sided limits can be compared arbitrarily near a
minimum-norm point. The jump height Δ obeys |Δ|/t≤2Z/||b||₁.

Integrate that group's scalar rounded function f against dt/t²
over any octave with regular endpoints. Homogeneity cancels the
endpoint terms in integration by parts. Its averaged slope is
therefore the sum of normalized jumps over that octave divided by
ln 2. A nonzero binary rounded product with p_s bits has
2^(p_s−1) thresholds per octave. If J_b is the number of possibly
active thresholds for the group, the magnitude of the off-row
entry of its averaged coefficient matrix is bounded by

    2 Z J_b / (||b||₁ ln 2).

For a common bound take J_b=Σ_s 2^(p_s−1) over that group's
products. Let M_b be its matrix restricted to the C outputs, and
D_b its block-diagonal truncation retaining matching input/output
rows. The spectral norm ||M_b−D_b||₂ is at most its Frobenius norm,
hence bounded by the previous entrywise limit times √((m−1)n C).

Since rank(M_b)≤r_b (its number of leaves), the best rank-r_b
spectral approximation to D_b is within ||M_b−D_b||₂: in the
min-max formula for its (r_b+1)st singular value, use ker(M_b). It can be
chosen block diagonal by retaining the largest singular values
across the separate row blocks. Call it D′_b. The aligned formula
using D′_b has at most r products in total. When evaluated at a
correct-row elementary input and one selected output, the original
D_b agrees with M_b exactly; replacing it by D′_b costs at most
||M_b−D_b||₂ ||b||₁ ||B||_max. Sum over groups. The aligned formula
has the unit kernel witness from the main theorem because nC>r,
while the error of the averaged actual F there is at most E.
This proves (1).

A sharper computable K replaces √((m−1)n C)Σ_s 2^(p_s−1) by

    Σ_s 2^(p_s−1) √N_s,

where N_s counts the off-row pairs (input A coordinate, selected output)
at which both the term's left and decoder coefficients are nonzero.
Indeed each off-row entry needs only thresholds of the leaves present
in that entry. Bound the group Frobenius norm of the resulting
nonnegative matrix of threshold counts by summing its per-leaf
Frobenius norms. The replay in this directory stores conservative
integer ceilings of √N_s summed over the four ternary schemes.
If the original unrounded rule is exact, the same proof with
μ₀ T in place of T gives the useful accuracy-free bound

    K Z ≥ μ₀ − (d/2) Γ_row

whenever nC>r, using the μ₀,d interval from README.md.

## Ternary factors: per-output amplitude under any precision assignment

Fix one wrong-row elementary left input and one output. Group the terms
by their projective right factors. Normalize a ternary right vector b by
making its first nonzero entry +1. The left input makes each active
scalar argument exactly ±(b·B). At every binary precision q, collect the
signed integer decoder coefficient a_q multiplying RN_q(b·B).
The odd normalized midpoint mantissas belong to disjoint sets for
different precisions: each lies in the unique odd range 2^q<M<2^(q+1).
Thus a nonzero a_q cannot have its one-sided jump interfered with by a
different precision in the same projective group. Distinct groups can
again be separated by hyperplanes.

Let P bound the largest per-leaf precision, and suppose the unrounded
group coefficient Σ_q a_q is nonzero. Some integer bucket has
|a_q|≥1. Choose its smallest normalized midpoint M=2^q+1; the normalized
jump height of RN_q there is 2/M. Comparing the two sides at the
minimum-norm point gives a deterministic spurious-output floor

    ||b||₁ /(2^P+1)

as a normalized supremum. With uniform precision the numerator
can be strengthened by multiplying by |Σ_q a_q|. The same proof
applies after transposition. It also extends to signed-power-of-two
integer factor entries: normalization and single-entry evaluation
only contribute signed dyadic scalings, which do not move the
midpoint classes between precisions, and the individual grouped
weights are integers.

The same algebraic block-diagonal rank argument of README.md, applied
to the ordinary unrounded tensor and its projective factor groups,
forces at least mp−floor(r/n) positions with some nonzero group
coefficient under such a wrong-row input, irrespective of how
the leaf precisions are allocated. For the actual ternary reference
kernels, **every** output has an explicit nonzero group.

### Exact lower profiles for the fixed factors

Multiply each numerator below by 1/(2^P+1). The minimum is over all
outputs for which a nonzero-group certificate exists. The maximum is
the largest certified lower numerator among these outputs. The two
numbers in each column are for row-absent / column-absent probes.
These are lower bounds on a supremum for different inputs at each
output, not measured error and not a claim that one matrix pair
simultaneously attains them.

| Kernel | Positions with certificates | Minimum numerator | Maximum numerator |
|---|---:|---:|---:|
| Strassen | 2 / 2 of 4 | 2 / 2 | 2 / 2 |
| A255 ternary 313 | 63 / 63 of 63 | 2 / 4 | 22 / 21 |
| Ternary 314 comparator | 63 / 63 of 63 | 2 / 3 | 22 / 30 |
| Phase-controller ternary 313 | 63 / 63 of 63 | 4 / 5 | 20 / 21 |

At P=11 the phase controller therefore has per-output floors
4/2049≈0.001952 and 5/2049≈0.002440. Recheck the exact signed group
sums and every per-output witness numerator with:

    python3 -B amplitude.py --verify

### Finite exponent ranges

For the ternary case, freely place the chosen midpoint by a power-of-two
scale so its value is between ||b||₁/2 and ||b||₁. The minimal-norm
right input then has norm at most one, and the selected product
threshold is at least 1/2 and no greater than the right input dimension.
Other ternary active scalar leaf products remain bounded in magnitude
by that dimension (up to an arbitrarily small perturbation when
isolating the jump). Thus in ordinary half-like exponent ranges the
chosen discontinuity can be normal and no other term overflows.
Possible small subnormal/zero leaves do not interfere with a distinct
isolated hyperplane. This argument assumes the relevant finite formats
support the indicated interval normally, leaves are rounded only
at the products and the inputs have sufficient storage precision.
Fixed-format **same-precision input** examples were separately
verified in the [deterministic-zero packet](../ultra4-deterministic-zero);
the density argument here does not in itself restrict inputs to that
finite floating lattice.
