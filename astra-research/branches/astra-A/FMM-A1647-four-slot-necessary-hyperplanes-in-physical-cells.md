# A1647 — Exact ray hyperplanes for a four-slot circuit

Scope: A1644's fixed double-L quotient of the inner six-square core. If quotienting one more physical ray r in a paired mode reduces that tensor's exact rank to at most 10, r must lie in an explicit union of two hyperplanes. This applies to every required ray of a four-slot exterior circuit, both allowed rank profiles. It is only a necessary condition, not a rank-152 result.

## Uniform order-seven commutator test

In the double quotient, take the indicated invertible order-eight reference and normalize it to identity. For the other paired side work with transposed normalized slices. Fix two normalized slices A,B, and set D=[A,B], of rank 6. The two independent left common eigen-covectors l_i and right common eigenvectors e_i in the certificate satisfy l_i D=0 and D e_i=0. Let r be the ray to quotient, and ell a complementary covector, d=ell(r)≠0. The order-seven chart identifies ker(ell) with the output quotient along r; normalized projected operators are restrictions of P A P and P B P, with P=I−r ell/d.

Their commutator is invertible exactly when the following bordered matrix is invertible:
```
[ dD − (Ar)(ell B) + (Br)(ell A)     r ]
[                 ell                0 ]
```
Indeed the bordered kernel eliminates vectors off ker(ell), and its column r tests outputs modulo r; the remaining block is d times the compressed commutator. Exact rank≤10 would force all these order-seven commutators to have rank≤2(10−7)=6 by Strassen.

The bordered determinant has bidegree (8,8) in r,ell. It is divisible by d^5: the multilinear determinant has seven factors chosen from the upper-left block, and terms with more than two columns from its rank-two update vanish identically. Move the two old left null covectors into two row coordinates and the right null vectors into two column coordinates by constant invertible basis changes. Those rows factor l_i(r) and those columns ell(e_i), because l_i,e_i are actual eigen-directions of both A and B. These four linear polynomials are pairwise coprime to d (d is a nondegenerate bilinear form on the two eight-dimensional spaces, irreducible). Thus the determinant factors exactly as
`d^5 · l_1(r)l_2(r) · ell(e_1)ell(e_2) · ell(Q r)`
up to a fixed scalar absorbed into Q, a residual bilinear form. This identity is characteristic zero.

A1646 reconstructs Q by its values on two admissible bases (64 bordered determinants per orientation). The independent A1647 script does not use a bordered determinant: it tests all those 64 values via the order-seven commutator itself. In the adapted domain basis [basis of ker(ell),r] and ordered codomain with the quotient rows followed by ell/d, the bordered determinant equals **−d^8 det(compressed commutator)**, as follows by expansion of the last row/column and cancellation of the invertible reference determinant in order seven. Thus the direct replay checks the entire residual bilinear form. Both constructions find rank(Q)=7, with ker(Q) annihilated by one of the two left eigen-covectors. For r outside both left hyperplanes, Qr≠0 and a suitable ell avoids the four nonzero linear restrictions d,ell(e1),ell(e2),ell(Qr). Hence such an r is rigorously excluded without a finite-field premise.

## Necessary hyperplanes in the original 8-coordinate mode charts

Here h is the **held** mode of the double quotient, m the mode to quotient further, and coordinates are zero-based on the respective A1527 e8-quotient. Either listed linear form must vanish.

| h | m | forms |
|---|---|---|
|0|1| r6 ; r3−r4 |
|0|2| r7 ; r0+r1 |
|1|2| r0+r1 ; r5 |
|1|0| r2−r3 ; r5 |
|2|0| r2−r3 ; r6 |
|2|1| r3−r4 ; r7 |

The right-side charts are converted from the normalized transpose via r ↦ N^−T r, so these are physical coordinates, not reference-dependent dual coordinates omitted from the table. The independent replay verifies 384 exact order-seven commutators, the six pairs of normalized null eigenflags, and the rank of the residual forms. Files `FMM-A1646-exact-third-ray-bilinear-obstruction.json`, `FMM-A1647-independent-double-ray-bilinear-replay.json`; rerun companion programs as named. No resolution on the hyperplanes themselves is claimed.

Next: combine this necessary condition with actual exterior overlap signatures and same-reference saturation on those hyperplanes. Avoid replacing a union of two essential hyperplanes with separate generic exclusions.
