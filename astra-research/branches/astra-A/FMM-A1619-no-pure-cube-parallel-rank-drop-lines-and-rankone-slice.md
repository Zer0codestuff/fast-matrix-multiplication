# A1619 | No affine rank-drop line parallel to the pure cube; stronger exterior rank-one obstruction

Scope: the A1463 inner C of the active 21-slot core of the 6³ rank-153 algorithm. For every choice of x_A in its 9D space, the affine family C+(x_A+t L_A)L_B L_C is **not** contained in geometric border rank≤13. The assertion holds in all three rotations. As a consequence, a rank-one exterior A slice of a rank-14 completion U is impossible when the class of a_A mod L_A misses the nine explicit A1552 exceptional spaces. Unlike A1577 the new conclusion uses **no hypotheses on a_B or the clean polar of a_A**.

## Rule out every affine line of the indicated direction

Use the A1578 two tests for each free direction, contracting in the other two, fixed, modes so f,u,v kill their fixed L and w evaluates it at 1. Only the w-slice changes, by a rank-one matrix with one fixed factor and one factor x_A+tL_A. Its 8-minor F is total degree≤2 in that factor. Write F1,F2 for the linear and quadratic parts. With s=1/t and divide by t², its formal expansion is
```
F2(L_A) + s (F1(L_A) + D F2(L_A)[x_A]) + O(s²).
```
The leading F2(L_A) is the A1578 product of eight distinct lines. A balanced arc must lift at one of its unordered partitions into quartics; as in A1579, coprimality rules out fractional-order cancellation and its first derivative must belong to G·S4+H·S4. Since the pure direction L contributes 2F2(L) to the derivative, this induces linear equations in only eight unknown coordinates of x_A mod L_A. The two independent fixed-axis tests yield 35² possible simultaneous partitions.

A1617 checks the augmented tangent systems by exact polynomial evaluation modulo 1009 on the degree-eight triangular grid. The tangent ideal subspace has rank29 both exactly and mod 1009. Among the 1,225 pairs in each rotation, the coefficient-vs-augmented rank counts (8,9)/(7,8) are respectively 1200/25, 1150/75, 1200/25. These are **absolute characteristic-zero contradictions**, not bare modular inconsistent systems:
- for coefficient rank 8 there are only 8 unknowns, giving the exact upper;
- for the rank-7 cases, A1584 explicitly lifts the direction d into the same pair of factor partitions for the leading F2 conditions, so the coefficient matrix already has an exact null direction d mod L and its exact upper is 7. These are exactly the pairs surviving the unaugmented A1582 test.
The augmented lower then exceeds the coefficient upper in each case. Independent A1618 uses exact evaluations at projective cross-line intersections rather than the full tangent ideal, and gets the same rank contradictions. Thus at least one necessary balanced minor fails on every such line.

## Exclude the generic rank-one slice without a second-axis gate

A rank-one exterior A slice has a_C=δ_Aδ_C L_C and a_C≠0, so δ_Aδ_C≠0. A1577 already proves under the stated A1552 assumption that every actual exterior-active ratio v belongs to span(a_A,L_A). This uses the order-10 commutator and does not use A1577's additional assumptions needed for its older second step.

Put A′=a_A−δ_Aδ_B L_A, B′=a_B−δ_Bδ_C L_B and C′ as in A1577. Project s_A→−v using an actual term, so the resulting rank≤13 tensor is
```
V = C′ + A′ s′_B L_C + L_A B′ s′_C + (δ_B L_A−v) s′_B s′_C.
```
Send s′_B→λ L_B, s′_C→δ_A L_C. For every λ the result is
```
C + ((λ−δ_C)a_A−λδ_A v) L_B L_C,
```
of rank≤13. Write v=η a_A+ρ L_A. If 1−δ_Aη≠0 choose λ=δ_C/(1−δ_Aη), leaving a pure cube shift, impossible even at zero by A1572 and exact rank(C)=14. If 1−δ_Aη=0 but ρ≠0, the resulting family is exactly an affine line parallel to the pure cube, now impossible. Thus v=a_A/δ_A.

Finally in V send the *old* s′_C to the new s″_C+δ_A L_C (an invertible shear). This gives
```
V′ = D0 + L_A B′ s″_C − (A′/δ_A) s′_B s″_C,
D0 = C−δ_C a_A L_B L_C.
```
The s′_B slice is a nonzero rank-one pair (A′≠0 since a_A not on L under the hypothesis). Reserve a product with that pair by ordinary paired-dyad substitution, then project away s″_C, killing both the reserved term and its free-leg corrections. Hence rank(D0)≤12. But D0/L_B equals C/L_B, of exact rank13 by A1543. Contradiction.

Artifacts: FMM-A1617-pure-cube-affine-pole-mixed-tangent-result.json, FMM-A1618-pure-cube-affine-pole-mixed-tangent-independent-result.json and paired scripts. Nothing here rules out the exceptional A1552 arrangement or the general rank-two exterior slices, and no global rank-152 result is asserted.
