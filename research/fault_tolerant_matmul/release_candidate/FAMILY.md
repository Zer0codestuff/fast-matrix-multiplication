# A fixed-list characteristic-zero construction for f faulty products

Consider any exact bilinear m×n times n×p algorithm with R products over a characteristic-zero field. Assume its output matrices have rational coefficients; clear denominators per direction. Protect against at most f arbitrary wrong bilinear products, including products used in the checks. Linear arithmetic, comparison and decoding are trusted. A logical scalar output check is one rank-one contraction and costs n fresh bilinear products.

There is an explicit fixed list with cost **R+nf on a clean run and at most R+2nf in total**. The clean and worst-case numbers of checks are optimal among fixed, separately evaluated scalar output-check lists whenever the output directions include 2f independent vectors. This is a unit-arithmetic result. The deterministic constants below can be large; it is not a speed claim or a literature-priority claim.

## Construction

Associate to the primitive integer coefficient matrix W the polynomial

    P_W(z) = Σ W_ik z^(i+mk),    0 ≤ i < m, 0 ≤ k < p.

The association is injective. Let r₀ be the minimum of 2f, mp and the number of distinct nonzero output directions. Sort the directions' integer coefficient 1-norms as L₁≥L₂≥…≥1. Put

    K = 1 + r₀! · L₁ · … · Lᵣ₀.

For e=1,…,2f, test the output using the left weights K^(ei) and right weights K^(emk). Its contribution from W is P_W(K^e). Compute the first f checks and return the observed output if all agree. Otherwise compute the remaining f and select any explanation using at most f faulty main or check groups consistent with all observations.

## Why every required projection has full rank

Take r≤r₀ linearly independent directions and any r distinct evaluation labels e₁<…<eᵣ. Define D(X)=det[P_j(X^eᵢ)]. It is a nonzero integer polynomial. Indeed, constant rational column operations replace the P_j by a basis with distinct leading degrees d₁<…<dᵣ. In the determinant for that basis, pairing increasing degrees with increasing exponents gives a strictly larger leading degree than any other permutation, by strict rearrangement. Choosing any nonleading term of a polynomial also lowers the exponent because every eᵢ is positive. The winning term has nonzero coefficient. Constant basis changes preserve whether the determinant vanishes identically.

The sum of the absolute coefficients of D is at most r! times the product of the r selected 1-norms, hence less than K. At X=K the leading coefficient, a nonzero integer, dominates the sum of all smaller-degree terms. Therefore **every such minor is nonzero**. This bound is proved for all choices; it does not depend on checking random examples.

## Fault correction and lower bound

A fault in a main product changes the output along one of the W directions. A fault in a check product changes only that check coordinate. For any collection of at most 2f such directions, first delete rows associated with the distinct failed check groups. If g rows were deleted there remain 2f−g rows, at least the rank of the collected main directions. The proven minor property means the surviving measurements are injective on their span. This argument also holds for block errors in an algebra over the field: the same invertible scalar minor solves the vector-valued equations. Two at-most-f-fault explanations of a full syndrome can therefore never prescribe different output corrections. Applied to f initial rows and the actual at-most-f faults, the same observation proves that a zero initial syndrome implies a correct output.

For the converse, fewer than f scalar queries cannot detect all f-direction errors if f independent directions are available. For a fixed list shorter than 2f, select 2f independent main directions. The induced map has nonzero kernel; split a nonzero kernel vector into two groups of size at most f. They describe two different corrections with exactly the same observations. Joint-product reuse, adaptive selection of later probe coefficients, raw-input checks, bit complexity and wall-clock behavior are not covered by this converse.

## Concrete implications for the ternary 313

The released 7×7×9 output map spans the 63 output coordinates, so the fixed-list lower bound applies for f≤31. For three faults this gives **334 products when clean, 355 worst case**. The deterministic base is 41,587,200,001; the largest coefficient in a contraction has 13,123 bits. For four faults the costs are 341 and 369, with 24,389-bit contraction coefficients. For one or two faults the much smaller tabulated witnesses in the main report are preferable; the two-fault witness additionally works modulo 2³¹−1.

Run python3 -B deterministic_family.py to compute these bases and check 96 sample minors by arbitrary-integer fraction-free elimination. The general proof above, not the sample, supplies the guarantee.
