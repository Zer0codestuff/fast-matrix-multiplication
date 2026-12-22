# A genuinely overlapping gauge family raises the component count to 232

Over characteristic zero the ordinary ordered Strassen square lies on
at least **232 irreducible components** of the full 49-term 4×4 Brent
variety, in at least six dimensions. D1113 adds 54 dimension-163
components to the D1102 inventory (36 of dimension 155, 108 of dimension
156, 18 of dimension 167, 14 of dimension 170, and 2 of dimension 197).
The count is in the ordered affine factor space, not after all term
symmetries. It is not a classification or a rank lower for 4×4.

## Common-leg overlap principle

Independently change the outer 2×2 physical gauge in every column and
the inner gauge in every row, each preserving its own complete Strassen
algorithm. At a given intersection (i,j), permit either one whole atom
to remain fixed, or both whole atoms to change only **one common
factor leg**. Fixing a factor ray can be made literal by moving its
nonzero scalar into the sole other leg. For the latter type write
the two factor changes in that leg as U→U+dU and V→V+dV. Use the
combined matrix

```
U⊗V + dU⊗V + U⊗dV,
```

not the usual product of the changed factors, in the chosen leg.
The other two legs are unchanged. This one complete slot exactly
equals the sum of the two singly changed complete tensors minus the
original slot; when only one complete atom changes, the same statement
holds with one zero delta. Therefore summing over the tape gives the
target, by exact cancellation of all separate column and row deltas.
No extra product is used at an overlapping slot.

For a rank-one Strassen label, a physical vertex matrix is constrained
to preserve the column line of its outgoing factor and/or the kernel
line of the incoming factor (as required by the specified fixed rays).
For the identity label a fixed leg sets the two adjacent matrices equal
(up to scalar, which is already accounted for by reciprocal scales).
These vertex constraints define a product of open invertible loci
inside linear subspaces, containing the identity and hence irreducible.
The ray normalization is rational and defined throughout the invertible
packet. Global GL4³ gauges and arbitrary factor scales may be appended.

## Certified representative

Use inner row gauges in rows 1 and 3. Use outer column gauges in all
seven columns. Write O when the outer atom is fixed in a slot,
I when the inner is fixed, and 2 when both may change in factor leg 2.
In row order 1,3 and column order 0,…,6 the overlap stencil is:

```
O 2 O 2 O O O
I O O O O O O
```

The other rows have no inner change. The replay lifts deterministic
modular gauges to rational gauges obeying all line constraints, then
replays the entire 4,096 full Brent equations over Q, and certifies a
163×163 parameter-differential minor of residue 450, and a 2,189×2,189
ambient Brent derivative minor of residue 295, both modulo 1,009.
There are 2,352 displayed factor variables. Image dimension is ≥163
and local dimension is ≤163 at that point, so the irreducible family
closure is an irreducible component. At overlap slots (1,1) and (1,3)
both changes are nonzero and the altered physical leg has reshaped
Kronecker rank 2 in the original digit coordinates. This rules out
a purely disjoint chart description *in that gauge*, not arbitrary
physical isotopy; the new component is proved by the dimension, not
that rank observation.

## Fifty-four ordered components

The representative has exact low rows {1,3} and exact low columns
{0,1,3}, where low means factor-span dimension at most five in each
of the three modes. These same inequalities for the specified labels
are universal in the family:

* Row 3 and column 0 each have at most one exception to a common
  Kronecker factor ray, in every mode.
* Row 1 has no exception in modes 0,1 and exactly two possible
  exceptional slots (columns 1,3) in mode 2. In that mode the five other
  inner factor matrices have exact span dimension 3: they are the
  unmarked five standard matrices in a single common inner row gauge,
  also allowing their respective scalar normalizations. Thus total ≤5.
* Columns 1 and 3 have a one-exception bound in modes 0,1. In mode 2
  there are two possible exceptions (rows 1,3). The same complementary
  five Strassen matrices, now in a common outer column gauge, span
  dimension 3, giving ≤5.
* Every column (whether low or not) has at most two exceptions because
  there are only two active inner rows, so every column factor-span
  is ≤6. A row of the exact sample has rank 7 in a mode.

These determinantal predicates are closed and invariant under all appended
global gauges/scales. Independently transported one-digit Strassen common
conjugations and simultaneous cyclic leg permutations give exactly 27
different certified signatures of the indicated types: the shared cyclic
permutation acts on both digits, not independently. Each distinct
same-sized signature is separated from another by a low-span determinant.
Swapping the digits gives 27 more; the universal width-six column bound
is violated by a mirrored sample because that sample has a column of
rank seven. Thus 54 are genuinely new in the ordered variety.

## Finite product survival

At an overlap where the variable factor is A in a cyclic product ABC, the
other two factors B,C are unchanged on each digit. Its new one-digit cyclic
projector is P+dP with dP=dA·BC. The cyclic identity BC A' BC=BC for a
gauged Strassen atom gives P dP=0 and (dP)^2=0, whereas dP P=dP by the
original identity. Likewise for the other digit. The combined composed
matrix is P⊗Q+dP⊗Q+P⊗dQ; its difference from P⊗Q maps the old image into
the old kernel and vanishes on the old kernel. It is therefore an
idempotent of the original rank. The other cyclic orders have the same
characteristic polynomial, and at non-overlap slots physical gauges
preserve it directly. The resulting fixed, nonzero characteristic
polynomial data persist across closure, so no complete product vanishes
anywhere on any of these 54 components at finite coordinates. This does
not assert the same for still unidentified components reachable by
changing charts.

Replay: `OPENBLAS_NUM_THREADS=1 SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B verify_D1113_Strassen_square_overlapping_163_component.py`.
Exact result SHA256
`0f65cdd3232be21b5ef505b9a18ce7798f393ad94a6e2ad22b2ff349fb989a79`.
