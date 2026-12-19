# Catalyst cancellation when one side has a common row count and the other a common width

Two direct sums of ordinary products have saturated outside dimensions. Suppose every source packet has the same row count a and every target packet has the same **ordered** width pair v,w:

    S = direct sum of MM(a,b_i,c_i),
    T = direct sum of MM(u_j,v,w),
    a sum b_i = v sum u_j,        a sum c_i = w sum u_j.

Then the following are equivalent, even over the algebraic closure and allowing arbitrary tensor catalysts:

1. S border-restricts to T after tensoring both with some nonzero tensor C.
2. S restricts to T exactly without a catalyst.
3. For every i,j, `b_i/v = c_i/w` is a positive integer and `a` divides `u_j`.

In particular a single ordinary matrix multiplication can never gain a new outside-saturated conversion to another single ordinary multiplication by tensoring with a catalyst. For example, `MM(2,3,3)` cannot produce `MM(3,2,2)` even with arbitrary border catalysis, although the two outside dimensions match and the target middle dimension is smaller. This concerns fixed tensor resources, not unrestricted operation counts.

## First prove the aspect-ratio obstruction

This part does not require the source's row counts to be equal, or the target width pairs to be literally equal. It only requires a **common target aspect** `v_j/w_j=ρ`.

For an arbitrary concise catalyst C use the [canonical profile](CATALYST-COMPLETE.md)

    F(t) = max { t dim X − dim Y : all C arrows send X into Y }.

It is a convex piecewise-linear function with a nontrivial positive breakpoint: its initial slope is zero and its eventual slope is the nonzero outside domain dimension. In a full packet `MM(a,b,c)⊗C`, at λ the largest weighted objective is `a c F(λ b/c)`. Indeed the canonical maximizers must factor under multiplicity and independent b- and c-axis changes of basis, just as in the square-packet proof. Add over independent packets.

In any border restriction at saturated outside dimensions, the target maximum objective is at least the source maximum objective, for every λ. Transport a full-source maximizing pair to the generic restriction and take its limit; the target pair is still admissible and has the same dimensions. This also applies after tensoring both sides with C.

But the weights `a_i c_i` on the source sum to the corresponding target sum W, and the weighted mean of the source ratios `b_i/c_i` is ρ by outside saturation. Jensen's inequality gives

    sum_i a_i c_i F(λ b_i/c_i) >= W F(λρ),

where the right side is exactly the target maximum objective. If the source aspect ratios are not all identical, choose λ putting the smallest and largest scaled ratios on opposite sides of any positive breakpoint of F. Jensen is then **strict**, because F is not affine over this interval, and both endpoints have positive weight. This contradicts the necessary reverse inequality. Hence all source and target aspect ratios have to coincide.

## Integrality and cancellation

Tensor with one fixed ordinary rectangular product that scales the shared aspect to square. The **same** factors scale all relevant source and target widths, so dividing them out later preserves each width ratio. This does not assume that the catalyst C itself has square outside dimensions. The [arbitrary catalyst replacement theorem](CATALYST-COMPLETE.md) now gives a matrix-product-sum catalyst with packets `(d_h,e_h,f_h)` and exact transport. We may continue with the squared base widths, denoting their common target width by v.

For a fixed source label i, the width equation for its row h reads

    sum_k M_(h,k) e_k = (b_i/v) e_h,

where M aggregates that row's nonnegative integer entries over all target labels j at catalyst label k. Thus `b_i/v` is a rational eigenvalue of a finite integer matrix; it is an integer because its irreducible denominator must divide the leading coefficient of a monic integer characteristic polynomial. This applies to every source i. Likewise for a fixed target label j, aggregate the multiplicity equations over all source labels i at catalyst label h. They say that `u_j/a` is a rational eigenvalue of a finite integer matrix with positive eigenvector `(d_h)`. Hence it too is an integer. The original, unsquared ratios agree by the aspect theorem.

Conversely, if these integers exist, give each source i exactly `b_i/v=c_i/w` slots and assign `u_j/a` slots to target j, without any type restriction. The totals agree by saturation. Matching them in sequence yields the exact integer transport and explicit diagonal blocks. This proves cancellation.

## Replay

Run `python3 -B catalyst_cancel.py | cmp - catalyst_cancel.json`. The two sides of the profile inequality are computed by independent subspace enumeration over F2, F3 and F7, including rectangular catalysts. The integer part is cross-checked against the earlier exact transport enumerator on a finite parameter slice; the proof covers all sizes and arbitrary border catalysts.
