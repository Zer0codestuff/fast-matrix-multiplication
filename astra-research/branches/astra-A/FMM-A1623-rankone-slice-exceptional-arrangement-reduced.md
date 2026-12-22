# A1623 | Rank-one exterior slices cannot occupy the generic portions of any cover space

Scope as A1463/A1619. For rank-one exterior slices the generic portion of a cover-space exception can be narrowed to explicit **character extensions of the ratio span**, rather than imposing that a_A avoid all six covers. A full exclusion on these strata remains open because the exterior diagonal entries must be retained. No rank-152 result.

## Re-use the exterior commutator without killing the ratio in the reference

A rank-one exterior A slice forces a_C=δ_Aδ_C L_C with δ_Aδ_C≠0. By the all-δ plane test A1610 rotated to that alignment, a_A and a_B are outside P_A and P_B, respectively. In particular a_A is not aligned and its quotient is not on d_A, the unique (nonzero) common ray of every nonzero triple intersection of the six cover spaces. Thus the quotient of a_A can meet at most two of those spaces.

For any actual A-exterior-active ratio v outside span(L_A,a_A), use the A1620 10×10 pencil after projecting s_A→−v. Since the old c′=a_C−δ_Aδ_C L_C is now zero, the top slice no longer has the term −x(v)L_B(c′)^T. One can take f,y,z in the annihilator of **just** L_A,a_A, with f(v)≠0 directly. The reference stays invertible on a nonempty open there if a_A mod L_A lies on no diagonal character line. The y,z operators now have bottom scalars proportional to y(v),z(v), and these scalars need not be zero. This requires a small care in the minor proof: choose y,z with y(v)=z(v)=0 only if restoring the prior A1620 hypothesis; otherwise keep their normalized scalars, and replace every diagonal difference with the appropriate relative difference to the bottom scalar as follows.

Let η_y=y(v)/f(v), η_z=z(v)/f(v). The unchanged y,z operators are still block diagonal; the [z,y] commutator has zero bottom row and column. The off-diagonal blocks of [x,y], after multiplying the last column by −f(v), are
```
x(L_A)(η_y I−Y)b′,
x(A′) L_C^T C_f^(-1)(Y−η_y I).
```
The t-leading minors are exactly the A1620 minors, now with normalized differences λ_s−η_y and λ_r−η_y instead of λ_s,λ_r. The differences vanish identically on the held annihilator precisely if the quotient ratio class produces the corresponding character equation after reference normalization; if both r and s conditions are nonzero, the same determinants contradict rank≤6.

This leaves explicit affine exceptional equations on v. The resulting necessary condition is:

If a_A avoids the diagonal-character rays and M_ij and b′ has one of the two indicated nonzero coordinates, every active ratio is either in span(a_A,L_A), or it has
```
 v ∈ span(a_A,L_A,χ_s2)
 or v ∈ span(a_A,L_A,χ_r) for every omitted clean row r
     with b′_r != 0,
```
where the row alternatives are only required if there are one or two bad cover spaces. With all six covers good only the column alternative remains. This follows by choosing one generic f,y,z in the smaller annihilator and selecting at least four good matched pivots; because a_A avoids M_ij, the unchanged (i,j) corner is nonzero for the four-pivot case. The bottom relative differences are the only new factors. Any ratio with no such exception would therefore be in span(a_A,L_A), which A1619 excludes for rank one on a **per-ratio basis**: its affine-line argument forces v=a_A/δ_A and its last slice charge immediately contradicts rank≤13.

Thus a rank-one exterior slice in the stated generic arrangement must support all its exterior-active ratios on at most the indicated character extensions of span(a_A,L_A). It is incorrect to erase the relative bottom diagonal terms and thereby claim complete exclusion. The geometric triple-intersection input and fixed supports are verified by A1620; this is a symbolic refinement of that check, not a rank-152 result.
