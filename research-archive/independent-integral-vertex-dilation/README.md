# Integral independent-vertex dilation and 8 × 12 × 12 in 720 products

This directory contains a division-free exact bilinear formula for the dense product of an 8 × 12 matrix and a 12 × 12 matrix, using **720 products**. Inputs and outputs are ordinary row-major, and each product multiplies an A-linear form by a B-linear form in that order. The coefficient identity is integral, so it remains valid over every unital associative ring, including noncommutative rings and rings with 2-torsion. This is an upper bound and does not establish optimal rank, worldwide priority or a hardware performance improvement.

The portable verifier needs only Python 3:

```sh
python3 verify.py
```

It verifies all 4,096 independent-vertex Laurent identities without taking a numerical approximation, all 2,160 coefficient vectors of the flat ordered compilation, 324 equations for the 15-product inner tape, and all 1,327,104 integer coefficient equations of the final witness, with 720 active products mod 2. File hashes are pinned in the verifier.

## General mechanism

The 48-term outer tape lives in three **independent** vertex algebras Z[t_i,t_i⁻¹,(t_i−1)⁻¹]. In fact the middle vertex uses only t₁ and t₁⁻¹. Each leg factor only has variables from its two endpoint algebras. Choose integral matrices T_i for the three inner dimensions, with T_i and T_i−I unimodular wherever needed, and evaluate each Laurent monomial on its own side. For the two inputs and one output, a given coefficient word becomes

```
G0 F0 · A · G1 F1 · B · G2 F2
```

Only coefficients attached to the **same vertex** combine; no matrix coefficient is commuted across A or B. For each of the 48 outer slots there is one inner matrix multiplication. Thus, writing R_Z for the minimum number of products in an integral ordered bilinear formula,

```text
R_Z(4a,4b,4c) <= 48 R_Z(a,b,c)        for all a,b,c >= 2.
```

Every d≥2 is a sum of 2s and 3s. The companion matrices for t²−t−1 and t³−t−1, and those companions minus I, are integral unimodular. Their direct sums cover every required dimension. For the concrete witness the inner shape is (2,3,3) and its 15-product tape comes from [AlphaTensor's public integral scheme](https://github.com/google-deepmind/alphatensor), whose coefficient arrays are embedded in the witness and independently checked. The base rank-48 work [Dumas–Pernet–Sedoglavic](https://arxiv.org/abs/2506.13242) and its symmetry structures are prior art. A substitution into an arbitrary scalar scheme over a single shared parameter would not justify the noncentral evaluation above.

## Matched comparison

The pinned [Perminov integral/ternary 735-product scheme](https://github.com/dronperminov/FastMatrixMultiplication/blob/main/schemes/status/ZT/8x12x12_m735_ZT.json) uses 15 more products. The [Lille primary catalogue](https://fmm.univ-lille.fr/8x12x12.html) already documents 720 as the Kronecker product of the 15-product (2,3,3) scheme with a rational 48-product (4,4,4) tape; the latter uses nonintegral coefficients, so that published composition is not an all-ring formula as written. The known characteristic-2 47-product base from [AlphaTensor](https://doi.org/10.1038/s41586-022-05172-4) gives 705 by ordinary composition, so the 720 result is not a reduction in characteristic 2 either. The improvement is specifically over the checked integer baseline, not the rational or binary one.

The separate matched integer replay also found 735 as the best upper bound from its fixed-point catalogue closure under coordinate padding, one-axis splitting and Kronecker composition (cap 12), and from 9,326,317 per-product adaptive coordinate width assignments over 33 integer outer formulas of largest outer dimension at most 4. Both 7×105 and 49×15 are ordinary integral comparisons at 735. The replay's finite scope and pinned catalogue checksum are recorded in `matched-integer-baseline.json`; this does not assert completeness over all possible formulas or non-coordinate changes of basis.
