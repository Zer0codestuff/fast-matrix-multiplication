# One E35 defect: two adjoining pure column-defect bands

Use native shape (2d,2d+1,2d+1), first (short) axis removed by the
improved E35 construction. Put X=2d and L=d−1. Native B has a pure
row-X family of d products in each of 2d+1 independent rightward
directions; native C has another pure row-X family of d products
for each of 2d+1 rightward directions, forming a full circuit in
dimension 2d. The families use different column-correction slots.

For B the directions are upper Q rows at all d+1 vertices (slot2),
lower Q rows at 1,...,L (slot5), and the signed sum of the Q rows
for the synthetic second defect (slot5). The missing lower row at
0 is replaced by this signed sum, whose coefficient on that row
is nonzero, proving invertibility. The lost slot5 cohort at i=0
is exactly the first E35 star on C. For C use slots 1 (real only)
and 4 (all d+1 vertices), with common e_X from P^T e=t e_X
and with C[X,X]=0 from the E35 pivot. Let A_i be the upper T
row and B_i the (T,-S) row of the lower block. The C directions
are A_i,B_i for i=0,...,L and B_D=e_(2d−1). They span the
2d short directions, and their unique relation is
Σ_i A_i−Σ_i B_i−B_D=0 with all coordinates nonzero. Thus
any w_C≤2d of these are independent; when w_C=2d we also lose
the final cohort automatically.

## Both incident holes simultaneously

Let native B have its last-row entries absent on w_B long-axis
columns J_B, and C have its last-row entries absent on w_C
short-axis columns J_C. Assume that **the shared last coordinate
X belongs to J_B**. Choose the shared long-axis basis G2 as
follows. Select w_B B directions and choose one p among them with
p[X]≠0, putting p in column X. For the other slots in J_B insert
v−(v[X]/p[X])p. Complete the remaining columns with standard
directions in ker(e_X). Independence follows because replacing
the original selected columns by this shear leaves the span.
All coordinates other than X annihilate the C covector e_X^T,
while the selected B directions are supported in J_B. The short
axis G0 independently packs a w_C-dimensional C span in J_C.
Basis changes act as G0 A G1^(-1), G1 B G2^(-1),
G2 C G0^(-1), with G1=I, so preserve the trilinear trace.

The two exact disjoint band losses therefore give

    r_E35-one(d) − d·(w_B+w_C) − d·[w_C=2d].

Both masks here are on different native **rows**, not the same
axis twice. The condition about X is needed for simultaneous
alignment; no independent arbitrary masks claim. With B's or
C's width zero use its other family by itself. A tail rectangle
naturally contains X when B's band width is positive.

At equal widths w_B=w_C=d this improves the separate even-core
plus two fringe products bound by 2d²−6d+2. This reference
partitions out the last inner row and last output column:
r_even(2d)+2d(2d+1−w_B)+2d(2d−w_C), since the doubly-last
B position is absent. For d8 the separate reference is 2,500
while the new exact projection uses 2,418 products. Both are
constructive bounds, not statements about projected tensor rank
lower bounds or about complete rectangular matrix multiplication.

Reproducer `materialize_E35_one_defect_double_cohort.py`.
Exact d8 archive `16x17x17_m2418_Q_B-E35-one-defect-dual-cohort-B8-C8.txt.gz`,
SHA256 uncompressed 19f929ed9959746a4d55de36e9ed9b627945a5f75c51d416e99e7ee94ecea4bb.
16 explicitly missing factor coordinates in the two different legs;
all 21,381,376 masked coefficients zero and three independent noncommuting
block cases. This and other artifacts are saved only locally.

## Nested B bands: multiple pure row directions for the same column cohort

Suppose B row X misses a wide band of width w, and that s additional
B rows miss a nested band of width u≤w. The shared last coordinate X
must be in the narrower band if one also projects the C row.
Choose m=min(u,d−1) real right directions g_h among the narrow
columns, excluding h=3, and complete to the wide strong B set.
For each such g_h the native B factor has the additional
edge/vertex/boundary family from the two-defect proof, but here the
left side still has all 2d+1 coordinates:

- For each i≠h, edge(i,h) slots 8,11 give projective left directions
  rho_i and rho_i+rho_h, respectively (signs immaterial for support).
- Vertex(h) slots 0,5 give rho_h.
- The synthetic boundary slot26 gives a left vector in the span
  of e_X and Σ rho_i; only guaranteed in the chosen left subspace
  when it contains all d of the independent rho_i.

The strong row direction is e_X. Take its span plus s selected
rho_i, choosing min(s,m) of the real directions indexed by h.
For selected h within this left span, the extra family contributes
2s ordinary products. For other h, the first direction of each
contained rho_i gives s. This guarantees a further reduction

    s·m + s·min(s,m) + m·[s=d]

beyond the d·w strong B deletion, independently of the already
proved strong C deletion. The short narrow column span can be
extended inside the wide span, then the shared-axis distinguished
basis column is chosen inside the narrower span to keep the C
row covector fixed. Use the inverse transpose of a left basis
for the B mask so the strong row maps to X and the s other
directions map into the neighboring absent rows.

Exact d8 demonstrations (B last row with width8, C width8):
- s=4 with all five B rows missing width8: 2,370 products (−176
  from full; at least −172 guaranteed by family counts; four more
  are actual tensor zeros in this gauge).
- s=4 with only width5 on the four extra B rows: 2,382 (−164,
  matches the formula exactly).
Both whole masked 21,381,376-coefficient tests and three block
trials pass. Their dedicated stable materializer is
materialize_E35_one_defect_rectangle.py. F46 short×short B band
work studies a different native palette and is not included.
