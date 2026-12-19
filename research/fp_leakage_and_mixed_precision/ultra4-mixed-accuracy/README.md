# Arbitrary mixed precision: an accuracy/structural-zero dichotomy

For matrix multiplication using a fixed bilinear decomposition with r
products, let m,n,p be the usual three physical dimensions. Use exact
linear encoders and decoder, but round each scalar leaf product
deterministically, allowing **any mix of precisions and even radices**.
In the ideal unbounded-exponent model:

**If more than floor(r/n) output entries always stay zero whenever
their left input row is absent, the worst normalized error is at least
one on one-entry left inputs.** Here normalized means division by
||A||_max ||B||_max. The unit lower bound comes from a selected output
whose correct value comes from a single entry of B and has magnitude
||A||_max ||B||_max. With a common radix there is a real input at which
the computed entry is zero or has the wrong sign. It suffices to define
the clean-output tests on left basis matrices outside the output row;
the other input can range over finite radix-adic vectors.

In particular any rank-saving rule with uniform normalized one-entry
error strictly below one must admit deterministic structural-zero
failures. At r=313 for 7×7×9 the number of susceptible entries is at
least **19**. The transposed statement holds for absent columns of
the right input. No assumption of the original unrounded rule being
exact is needed for this numerical dichotomy. The theorem does not
assume independent or adversarial perturbations or claim actual
errors under additional encoder/decoder rounding.

The [previous packet](../ultra4-deterministic-zero) proved a sharper
fixed-precision impossibility without such an accuracy premise, and
exhibited three mixed precisions whose rounded terms cancel despite a
nonzero underlying exact slope. The argument here bypasses that example
by averaging the **actual numerical map**, not by reconstructing its
formal unrounded slopes.

For the two local ternary 313 kernels a
[finite binary16-range regression suite](UNIVERSAL-SUITE.md) now
certifies failure at **all 63 positions** under **all 10^313 per-leaf
assignments** among precisions 2 through 11. It uses 2,520 fixed
binary32-exact input pairs, rejects exponent-edge cases in all leaves
reaching the tested output, and supplies explicit positive amplitude
floors. It does not need the ideal infinite-exponent theorem to verify
those particular artifacts.

## 1. Logarithmic averaging extracts an effective bilinear rule

Write the actual output map as

    F(A,B) = Σ_s w_s R_s((u_s·A)(v_s·B)),

where each R_s may have its own rounding format. Assume R_s is a step
function away from zero with locally finite thresholds, is O(|t|) at zero,
and satisfies R_s(b_s t)=b_s R_s(t) for some radix b_s>1. Standard ideal
formats meet these conditions. Define the averaged rule

    S(A,B) = lim_(T→∞) (1/(2T)) ∫₀ᵀ
         exp(−t) [F(A, exp(t) B) − F(A, −exp(t) B)] dt.

(The symmetrization can be omitted for nearest-even.) For a scalar
leaf, the corresponding normalized integrand for positive product
argument is periodic in t with its own period ln b_s. Cesàro averaging
gives the mean of one period, times the original argument. Thus

    S(A,B) = Σ_s μ_s w_s (u_s·A)(v_s·B),

with μ_s the log-scale average of the odd part of R_s(t)/t.
No common radix, common period, or exchange of an infinite set of
leaves is required. If a common radix exists, one radix period suffices.
If the actual map has normalized max-entry error at most E on a class of
inputs stable under B scaling and sign, the averaged map has that same
error bound. This follows by the triangle inequality applied to the
integrand; ordinary matrix multiplication itself is invariant under the
normalize-and-average operation.

## 2. Clean outputs constrain each right direction after averaging

Group right factors by their projective direction b_α; absorb their
scalar normalization into u_s before evaluating the leaf products.
On a fixed left basis input A outside row i, the scalar row-(i,k)
decoded value is a sum of ridge functions f_α(b_α·B). Suppose the
entry is always zero in these tests. The jump of one f_α across any
threshold hyperplane can be isolated from the other projective directions:
choose a point off the countably many intersections with their threshold
hyperplanes, then compare the two one-sided limits. Dense radix-adic
inputs suffice because the rounded function is continuous off thresholds.
Thus each f_α has no jumps. It is constant off thresholds on each sign
half-line by local finiteness; since every leaf tends to zero as the
scalar argument tends to zero, that constant is zero. This last step
does not require a common scaling period among the terms.

The log average of each group's numerical function is therefore zero.
For an output that is clean on every wrong-row left basis input,
the corresponding column of the grouped matrix of S has support
only on the correct input row. This is the key distinction: the
conclusion concerns μ_s-weighted slopes, and need not hold for the
unweighted slopes of the formal exact tensor.

## 3. A unit kernel witness makes the error lower bound dimension-free

For a right-direction group α, form the matrix M_α of its contribution
to S on the selected clean output coordinates, with rows indexed by
A entries. Its rank is at most the number r_α of original leaves in
that group, and Σ_α r_α≤r. The matrices are block diagonal by input
row/output row. Split their ranks across these row blocks and use an
ordinary rank factorization of each block. This gives an algebraic
formula for S on the clean outputs, with row i using k_i products,
and Σ_i k_i≤r.

If row i has c_i clean outputs and nΣ_i c_i>r, some k_i<n c_i.
Restrict B to the c_i selected columns. The k_i right factors have a
nonzero common-kernel vector B₀ on that space. Normalize a max entry
B₀(j,k) to sign ±1. With A=E_(i,j), the true selected output is that
entry while S(A,B₀)_(i,k)=0. Thus the normalized elementary error of S
is at least one, and that of F must be at least one as a supremum.
For a common radix the finite-period average of the signed computed
value is zero, so some regular scale gives the wrong sign or zero
while the correct value is nonzero. For mixed radices the sup statement
is sufficient and follows from Cesàro averaging.

On finite radix-adic input vectors the same supremum lower bound
holds: for fixed A and real B₀, for almost every scale along the
integration line all nonzero products avoid thresholds. The zero
products cause no discontinuity at zero. Approximate a regular
wrong-accuracy point by radix-adic inputs, retaining the one-entry
left support. In this form, for every η<1 a finite-digit witness
achieves normalized error >η; no claim is made that the data fit
the product precision itself.

## 4. Correctly rounded binary leaves: quadratic amplification necessity

Suppose now that the **unrounded** rule is exact, and all scalar products
are binary nearest-even at precisions p_s≥p₀. Set u=2^−p₀ and

    d = u² / [8 ln(2)(1−u²)].

For each precision p, its mean is

    μ_p = (1/ln 2) ∫₁² RN_p(t) dt/t²
        = (1/ln 2) Σ_(odd M, 2^p<M<2^(p+1)) 2/M,

the composite midpoint approximation to ∫₁² 1/t dt divided by ln 2.
The second equality follows by summing the jump heights divided by
their locations; the boundary terms cancel by dyadic scaling.
In particular 0<1−μ_p≤d. To check the upper bound, on a midpoint cell
of width h=2·2^−p and midpoint c use

    ∫_(c−h/2)^(c+h/2) dx/x − h/c
         = Σ_(j≥1) 2(h/(2c))^(2j+1)/(2j+1)
         ≤ (h³/(12 c³)) / (1−u²).

The midpoint sum Σ h c^−3 is at most ∫₁² x^−3 dx=3/8 by convexity.
Divide by ln 2 and use h≤2u. Refining the midpoint approximation
increases μ_p, also by convexity, so exact low-precision sums sharpen
this universal estimate.

Define the maximum one-entry coefficient exposure in correct rows by

    Γ_row = max_(i,j,k) Σ_s |u_s(i,j)| ||v_s||₁ |w_s(i,k)|

and M=Σ_s ||u_s||₁ ||v_s||₁ ||w_s||₁. Choose μ₀=1−d/2. If the clean
count C exceeds floor(r/n), the unit kernel witness has elementary
error μ₀ when comparing S to μ₀ times the true product. On the other
hand this error is at most (d/2)Γ_row, by the coefficients
(μ_s−μ₀) on each term of an exact original decomposition. Necessarily

    Γ_row ≥ 2/d−1.

There is also a global coefficient certificate

    M ≥ (2/d−1)(nC−r).

For each row, on the clean subset the true row-product flattening
contains a padded identity of size n c_i. Its entrywise ℓ₁ distance
to the rank-k_i approximation from S is at least μ₀(n c_i−k_i):
project away the approximation's column space in that square
submatrix and take the trace of the residual against the projection,
whose entries have magnitude at most one. Sum over rows and use
||S−μ₀ T||₁≤(d/2)M for the full coefficient tensor. Transpose for
Γ_col and column-clean outputs.

For binary16 this threshold **exceeds 46,516,307.78**. The amplification
required to evade the clean-count barrier scales as u⁻², not u⁻¹.
For a finite set of actual allowed precisions, use the exact admissible
interval of μ_s in place of [1−d,1]. For any fixed minimum precision
p₀, the slightly stronger interval is [μ_p₀,1], which gives threshold
(1+μ_p₀)/(1−μ_p₀).

### Certified thresholds on fixed kernels

All quantities here are exact rational coefficient exposures. The last
two columns give sufficient **minimum per-leaf significand bit counts**
for the arbitrary-mix clean-output count, by the strongest interval
below; there is no restriction on the other leaves having greater
precision.

| Kernel | Γ_row | Γ_col | Row bits | Column bits |
|---|---:|---:|---:|---:|
| Strassen | 3 | 3 | 2 | 2 |
| Published Wells 313 | 1557 | 5611/3 | 4 | 4 |
| Local A255 ternary 313 | 147 | 85 | 2 | 2 |
| Ternary 314 comparator | 187 | 173 | 3 | 2 |
| Phase-controller ternary 313 | 177 | 85 | 2 | 2 |

The rigorous cutoff at two bits is just above 185.508001, obtained by
the exact 24/35 midpoint sum divided by a rational upper bound for
ln 2. At three and four bits the corresponding cutoffs are above
718.297477 and 2847.785080. These certificates do not require the
algorithms to be numerically accurate; they rule out a separation failure
simply because the coefficient exposure is too small to hide it.

    python3 -B exposures.py --verify

The verifier obtains its log bounds from the rational series
ln 2 = 2 atanh(1/3) and independently sums the fixed factor magnitudes.
See [AMPLITUDE.md](AMPLITUDE.md) for lower bounds on the **size** of
the deterministic spurious outputs. Nothing was published.
