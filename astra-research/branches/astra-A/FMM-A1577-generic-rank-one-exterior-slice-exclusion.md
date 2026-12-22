# A1577 | A generic rank-one exterior slice is impossible

Scope: A1463's hypothetical 14-term completion U of the active 21-slot core of the 6³ rank-153 algorithm. This closes a positive-dimensional rank-one-slice chart, not all exterior perturbations. Rotate all statements cyclically.

Let the exterior A slice have rank 1, i.e. a_C=δ_Aδ_C L_C; A1529 ensures a_C≠0, so δ_Aδ_C≠0. Assume the class of a_A mod L_A misses the nine explicit exceptional spaces of A1552 (just the six matched cover-edge spaces and corner-character pair would suffice). Then every actual A-exterior-active ratio v=x/α lies in span(a_A,L_A). Moreover if the class of a_B misses the ten spaces of A1563 for B as held axis and the A first clean form does not vanish at a_A, **no such rank-14 completion exists**. All qualifications are exact characteristic-zero hypotheses.

## Keep the two 10-dimensional factors

Change B,C exterior coordinates by s_B^old→s'_B−δ_C L_B and s_C^old→s'_C−δ_A L_C. Define
```
A' = a_A−δ_Aδ_B L_A,
B' = a_B−δ_Bδ_C L_B,
C' = C−δ_C a_A L_B L_C−δ_A L_A a_B L_C+δ_Aδ_Bδ_C L_A L_B L_C.
```
Then U becomes C'+A' s'_B L_C+L_A B' s'_C+(s_A+δ_B L_A)s'_B s'_C. The δ_B L_A term must be retained. Send s_A→−v for an actual A-exterior-active ratio. This eliminates its physical term, hence the resulting 9×10×10 tensor V has rank ≤13. For a held A functional f its matrix is
```
[ C'_f          f(L_A) B' ]
[ f(A') L_C^T   δ_B f(L_A)−f(v) ] .
```

If v is outside span(a_A,L_A), choose f,y,z in the annihilator of that span with f(v)≠0 and f a generic reference there. This is possible on the dense open of A1552 after excluding one more proper hyperplane. The reference is diag(C_f,−f(v)), invertible of order **10**. The y,z operators normalize block diagonally with their unchanged upper C blocks. Pick x(L_A)=1. The top block of the full commutator for x+t z with y is the old 9×9 commutator of the upper blocks: cross terms do not enter because y is block diagonal. In the fixed normalized coordinates of A1552, the terms of C'_x−C_x have row factor L_B or column factor L_C, so they cannot affect the old base missing-corner entry (i,j) of the commutator with y (the row and column in question are diagonal for the unchanged y algebra). The change in normalization from the initial reference in the L_A-annihilator only rescales that corner by a nonzero diagonal entry.

Use exactly the six matched supported rows R and columns S from A1552, and add i,j. The coefficient of t^6 in this 7-minor is the product of the nonzero matched six-minor of the unmodified (z,y) commutator and the nonzero missing-corner entry of (x,y). Both nonvanishing assumptions are the same edge and character tests checked in A1552 with only span(a_A,L_A) quotiented out. The 7-minor is therefore nonzero at some t. An order-10 invertible slice of a rank-13 tensor requires commutator rank ≤2(13−10)=6. This pointwise Strassen inequality follows from the diagonal extension argument of A1553 and extends to any invertible reference by density in the reference. Contradiction, so v must belong to span(a_A,L_A).

## Use the surviving rank-one possibility against itself

Applying A1563 with B as the held axis gives ell_A,1(v)=0 for every A-exterior-active ratio. Since ell_A,1(L_A)=0 and ell_A,1(a_A)≠0, the span condition makes every such v parallel to L_A. Projecting the completion onto C gives a minimal width-14 C formula, and its quotient by L_A has rank 13 (A1543). Hence at most one original factor can be on L_A; some exterior-active factor is required by the s_A s_B s_C coefficient. We have exactly one, a singleton circuit. Its other two inner factors are on L_B,L_C by A1564 (equivalently, the unique term must realize the rank-one exterior A slice). Thus C has a nonzero pure L³ term in a 14-term formula, giving a width-13 expression of C−t L³ for t≠0. A1572 excludes this for every such scalar, even at geometric border rank.

Independent coordinate sanity check: `fmm_a1577_rank_one_exterior_slice_large_commutator.py` builds the original U and the projected 9×10×10 tensor as literal exact rational arrays, compares the displayed block formula, and finds upper-block commutator rank 7 or 8 (whole commutator rank 8 or 9) in each of nine fixed examples including δ_B=0 and all three rotations. These samples do not substitute for the open-branch argument. No assertion for rank-two slices or the exceptional hyperplanes.
