# Actual bounded-word converse: exact integer multiplication reduces to backward diagonalization

December 25, 2026. **Backward-error converse.** An algorithm for arbitrary complex normwise backward diagonalization on the ordinary fixed grid, returning an actual invertible eigenvector matrix V and diagonal D with ||H-VDV^-1||<=delta, for real-component words O(log(n/delta)), gives exact bounded-integer matrix multiplication by one call on order 3n and delta with log(1/delta)=O(b+log n), plus O(n² poly(b+log n)) readout bit work. Here A,B are n-by-n signed b-bit integer input matrices. This converse is valid even for promised original uniformly well-conditioned diagonalizing basis and a separated set of simple target eigenvalues. The output V need not be normalized nor promised well-conditioned; the certificate of a true backward diagonalization alone suffices. For arbitrary output word length W, charge the actual word readout/division cost instead. Thus at usual polylog input widths, the new full backward diagonalization theorem is at the same bounded-word exact MM exponent up to slack and polynomial logarithmic overhead. It is not a reduction from real-field formal circuit lower bounds to arbitrary bit algorithms, and not a lower for eigenvalues-only Schur output.

The algebraic block triangular reduction is explicit prior, Demmel–Luo–Schneider–Wang, *Minimizing the arithmetic and communication complexity of Jacobi’s method for eigenvalues and singular values: part one—serial algorithms*, IMA JNA, published 5 Nov 2026, Appendix A, equations A.1/A.2, https://doi.org/10.1093/imanum/drag104. That exact-arithmetic proof reads a column of AB from the top block of an eigenvector with last block e_j, after scaling. We credit it directly. Here we give the normalized finite backward-error transfer and arbitrary column-scale readout specific to our actual-bit theorem, not claim a new algebraic reduction. Direct 2025–26 arXiv/GitHub/IMA primary gate performed. The reduction uses ordinary short-grid entries, not expanded determinants or rational inverse computations.

## 1. Uniformly conditioned input and target label guard

Let A,B have integer entries of absolute value <=2^b. Let alpha be a power of two in [1/(128 n 2^b),1/(64 n 2^b)] and choose h a power of two in [1/(32n),1/(16n)]. Let a=-1/2, b0=0, lambda_j=1/4+jh for j=1,...,n. These scalars are exact short dyadics, with lambda_j in [1/4,5/16] and mutual gap h. Form the real contraction

    H = [ a I,  alpha A, 0;
          0,    b0 I,    alpha B;
          0,    0,       diag(lambda_j) ].                         (1)

Its norm is <=1/2+alpha||A||+alpha||B||<1, with alpha||A||,alpha||B||<=1/64. It takes O(n²) short scalar operations to construct; AB is NOT computed. Let Lambda=diag(lambda_j). A conceptual eigenbasis is the block upper unit triangular

    E = [ I, (alpha/(b0-a)) A, alpha² A B diag(1/(lambda_j (lambda_j-a)));
          0, I, alpha B diag(1/lambda_j);
          0, 0, I ].                                             (2)

Literal multiplication verifies H E = E diag(aI,b0I,Lambda); repeated eigenvalues a,b0 are semisimple. Off-diagonal block norms bounded respectively by 2/64, (alpha||A||)(alpha||B||)/(1/4 * 3/4), 4/64; by sum ||E-I||<1/4. Hence ||E||<=5/4, ||E^-1||<=4/3, and cond<2. The multiplication in (2) is proof only, not part of input construction.

Let any actual V,D with V invertible and ||H−VDV^-1||<=delta be supplied. Put F=VDV^-1−H. By Bauer–Fike in basis E, all approximate labels lie within 2delta of one of a,b0,lambda_j. Along H+tF, t∈[0,1], the corresponding disjoint unions of disks retain multiplicities; for delta<h/16, each lambda_j disk has exactly one eigenvalue of D, simple. Choose that column of V by ordinary dyadic label comparison, e.g. circular disk radius h/4. No need to compute eigenvector conditioning from output, and no use of approximate eigenvectors for the repeated two other groups. There are exactly n selected columns. Sorting or direct binary indexing costs near-linear scalar work in n.

## 2. Robust ratio readout without computing V^-1 or normalizing the stored column

Fix lambda_j' (the unique D value near lambda_j). The corresponding stored nonzero column v is a true eigenvector of H+F. Conceptually rescale it to norm one w=(x,y,z) on the three blocks, not numerically necessary. Then

    (a-lambda_j') x + alpha A y = r_x,
    -lambda_j' y + alpha B z = r_y,
    (Lambda-lambda_j'I) z = r_z,

where r=−F w has norm <=delta. For i≠j, |lambda_i-lambda_j'|>=h/2, so ||z_off||<=2delta/h. Also |lambda_j'|>=1/8 and |lambda_j'−a|>=1/2. Thus ||y||<=8alpha||B||||z||+8delta<=||z||/8+8delta and ||x||<=2alpha||A||||y||+2delta<=||y||/32+2delta. Since ||w||=1, for delta sufficiently small (as it will be) ||z||>=1/2, and for delta<=h/64, |z_j|>=1/3. In particular the actual stored coordinate v_bottom,j is nonzero. Its magnitude may be tiny due to arbitrary column scaling, but the ratio by that coordinate removes that scaling exactly; there is no condition estimate or division by an approximate inferred vector norm.

Write x'=x/z_j, y'=y/z_j, z'=z/z_j. Then z'_j=1, ||z'−e_j||<=6delta/h, and residual norms in these equations <=3delta. The denominator differences satisfy |1/lambda_j'−1/lambda_j|<=64delta and |1/(lambda_j'−a)−1/(lambda_j−a)|<=8delta. Using the displayed middle and top equations, first

    ||y' − alpha B e_j/lambda_j|| <= C delta/h,

then

    ||x' − alpha² AB e_j/(lambda_j(lambda_j−a))|| <= C' delta/h.

The constants can be absolute (e.g. C'=1024 by crude triangle inequalities), since alpha||A||,alpha||B||<=1/64 and h<=1. Choose a dyadic tolerance delta<=alpha² h/2^20. Then the decoded real numbers

    Re( lambda_j(lambda_j−a) / alpha² * (v_top,i / v_bottom,j) )

are each within 1/8 of the exact integer (AB)_ij. The known lambda_j, a, alpha are input constants; the ratio uses only the actual stored V entries, not an inaccessible exact eigenvector. The algorithm may compute the complex ratio by rational numerator/denominator arithmetic of constant depth on the short returned dyadics, or round with absolute error small enough to leave the nearest-integer guarantee. Because both terms are finite fixed-grid words, the denominator and numerator bit lengths are at most a constant times b+log n; no expanded long coordinate or actual inverse is needed. Round to the unique nearest integer. For arbitrary b, log(1/delta)=O(b+log n); every decoded integer has O(b+log n) bits. Construction/readout n² poly(b+log n) bit work. The exact product inherits whatever success probability the diagonalization has. For Las Vegas, a certified accepted backward residual always gives exact AB, so the reduction preserves the Las Vegas guarantee. A pair oracle S D T^-1,S T^-1 with B=I also gives right eigenvectors of the nearby pair; if both additive residuals <=delta, B' close to I and ||B'^-1 A'−H||=O(delta), so the same reduction (tighten by a constant) applies using T. No forward-error or output coefficient normalization assumption beyond literal finite entries. The already-known exact-arithmetic reduction is thus robust in the bounded-word model of our theorem.

## 3. Relation to the main result and exact fixtures

Combine with the [general nonnormal diagonalization proof](../diagonalization/PROOF.md) to obtain equality of admitted bounded-word exact multiplication and full general backward eigensystem exponent up to arbitrary slack/soft factors, in the stated input/output and probability model. Conditional named 2026 arithmetic upper is not asserted unconditional or a formal lower. This is an equivalence transfer, not a practical implementation speedup. The included exact checker constructs literal small rational eigenbases, imposes actual perturbations through finite stored similarity factors with independently bounded full backward residual, permutes labels and rescales eigenvector columns by arbitrary dyadic scales, and recovers every integer product by the ratio readout. It checks the uniform-condition construction and label separation exactly. These fixtures do not substitute for the analytic backward-error implication above.
