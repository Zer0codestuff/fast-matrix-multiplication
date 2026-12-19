# The minimum number of matrix-product catalyst summands can be any integer

For each integer m≥2, there are explicit direct sums of ordinary products S and T such that:

1. Under tensor powers, S can border-restrict to T precisely at exponents divisible by m. Every possible power has an exact coordinate construction.
2. A catalyst C made of m ordinary matrix products satisfies `S⊗C → T⊗C` exactly.
3. **No catalyst that is a direct sum of fewer than m ordinary matrix products** can activate this conversion, even if those products have arbitrary rectangular shapes and the conversion is a border restriction.

The result concerns the number of summands in a displayed matrix-product catalyst. It is not a bound for unrestricted catalysts, a scalar-product bound, or a claim that the catalyst is free to evaluate.

## Parameters and tensor powers

Choose a prime ℓ and a residue c in {2,…,ℓ−1} of exact order m modulo ℓ. Such choices exist without prime search in a progression: some prime divisor ℓ of the integer cyclotomic value `Φ_m(m)>1` works with `c=m mod ℓ`. Indeed ℓ does not divide m since the cyclotomic polynomial has constant term 1, and the factors of `x^m−1` modulo ℓ have no shared roots. A root of `Φ_m` thus cannot have smaller order. The value `Φ_m(m)>1` follows from the complex roots of unity, since every distance from m to a primitive m-th root is greater than 1.

Write `w_h` for the least positive residue of `c^h mod ℓ`, for h=0,…,m−1, with indices taken cyclically. Choose

    q ≥ max(ℓ, (c−1) sum_(h=1,…,m−1) w_h),       b=ℓ q+c.

Let S be ℓ copies of `MM(b,b,b)`. Let T consist of ℓ width-one products and b−1 width-ℓ products, all with b outside rows. Both outside variable dimensions are saturated. The [exact two-width residue test](TENSOR-THRESHOLD.md) has α=1 and β=b−1≥ℓ². Thus the tensor power works precisely when `b^p mod ℓ=1`, i.e. when m divides p.

## Lower bound on any matrix-product-sum catalyst

Suppose C is a direct sum of `MM(a_h,v_h,z_h)` packets and activates the failed base conversion by any border restriction. Saturation holds after tensoring; apply [arbitrary rectangular transport](FULL-TRANSPORT.md), using only its first width equation and multiplicity equation.

Let d be the smallest ℓ-adic valuation among the positive integers `v_h`; call the catalyst labels of valuation d minimal. A source transport row built from a minimal label has width `b v_h` with valuation d and outer multiplicity `b a_h`. Its exact width equation requires at least one target slot of valuation d. Such slots are exactly the ℓ width-one labels of T tensored with a minimal catalyst component; the width-ℓ slots have larger valuation.

Count occurrences weighted by their source outer multiplicities. The minimal source rows have total weight `ℓ b sum_(h minimal) a_h`. The exact column equations give the **same total** across the minimal target columns. It follows that every minimal row uses exactly one minimal target slot and no other row uses one. Reducing the width equation modulo ℓ after dividing by ℓ^d, that slot has residue c times the normalized residue of the source minimal catalyst width. Hence the nonempty set of normalized residues of minimal catalyst labels is closed under multiplication by c. Each orbit in the nonzero residues has length m, forcing at least m distinct labels in C. The argument is an integer statement and does not depend on the coefficient field.

## Matching m-summand catalyst and explicit maps

Let C be the direct sum of `MM(1,w_h,w_h)` over all m residue labels. There are ℓ source bins of width `b w_h` for each h, with b outside rows. Each receives one of the ℓ small target slots of width `w_(h+1)` and multiplicity b. Divide remaining capacities and item widths by ℓ. Each bin of group h now has capacity

    (b w_h − w_(h+1))/ℓ = q w_h + floor(c w_h/ℓ).

The remaining target slots are b−1 copies of each normalized width `w_h`.

- For every h≥1, put q items of width `w_h` in each of its ℓ bins. This leaves c−1 items of that width to place.
- Group 0 has each bin of capacity q, since `w_0=1` and `w_1=c`. Put all these leftover nonunit items in one of those bins: their combined width is at most q by choice.
- Fill all remaining space with the b−1 items of width `w_0=1`. Total capacity equals total item width, so this fills it exactly.

This provides the integral transport, hence exact coordinate maps. For example m=3 permits ℓ=7, c=2 and b=51, with catalyst widths 1,2,4. The base source is seven 51-square calls; the target has seven width-one and 50 width-seven products with 51 rows. There is no one- or two-summand matrix-product catalyst, whatever its rectangular shapes. A common scaling of all dimensions in the base pair, or one in the witness catalyst, can eliminate all width-one operands without changing the result: the extra common single matrix-product factors cancel from the integer transport equations.

Replay with `python3 -B catalyst_order.py | cmp - catalyst_order.json` and `shasum -a 256 -c CATALYST-ORDER.sha256`. The replay checks every row/column for the explicit packed schedules, enumerates residue orbits in all small prime cases, and compares a literal factorized trace expansion for the m=2 catalyst.
