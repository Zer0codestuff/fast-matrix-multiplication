# Sharp nested-mask price within the E35 A-star packet (rational)

This is a restricted optimum for one exact tagged rank-one family,
not a lower bound for matrix multiplication or even for every E35
factor. Use the complete d−1 nonexceptional A stars (exclude h=3)
in the native one-defect chart. The independent right rays are
`g_h`; the left rays in star h are

    rho_i, rho_i+rho_h (each i != h), rho_h (twice), sum_i rho_i.

These are projective identities with rho_i chosen with the raw S
signs; the last ray is exactly e_L. The three raw fixtures d7/8/12
validate the stated identities for every relevant tag. The assumed
coordinate holes are row-prefix or row-suffix sets nested along
columns (all physical columns can be reordered). No arbitrary
non-nested staircase claim.

**Price.** Sort the missing column widths in decreasing order,
take the largest d−1 (or all smaller number of columns), and cap
each width at d. Denote the resulting widths a_j. In addition to
`sum a_j + # {j:a_j=d}`, a star earns a bonus `a_j` if assigned
a distinct row position at most a_j. Thus the exact maximum number
of deletions in the tagged family under separate invertible changes
of the two incidence bases is the sum above plus the maximum
weight deadline matching. Assign widths in decreasing order,
placing a matched star into the latest available slot by its
deadline; this is optimal by the usual matching exchange or by
the independent subset DP in the pilot. Any unmatched stars and
all unstarred rho names can fill the unused row slots.

## Why a noncoordinate flag cannot do better

Fix a left subspace V in the d-dimensional rho space, dim V=a.
Let z be the number of rho_i individually in V, and use quotient
vectors q_i=rho_i mod V. Put e=a−z. These nonzero q_i have exactly
e independent linear relations. The packets of a star h with
q_h=0 contribute 2z ordinary terms. For q_h nonzero they contribute
z+p_h with p_h=# {i:q_i=-q_h}, and p_h≤e by independent pair-sum
relations. The synthetic term adds one iff sum q_i=0. When a=d
it is always present; otherwise, if q_h=0, sum q_i=0 implies
z<a, so 2z+1≤2a. If q_h is nonzero and p_h<e, z+p_h+1≤a.

The only exception is q_h nonzero, p_h=e and sum q_i=0. The
pair-sum relations exhaust the nonzero dependencies, so all
outside their support are independent modulo that class. The
all-sum relation then forces p_h=1 and exactly two nonzero
coordinates. This is a=d−1 and V is the coordinate hyperplane
with two missing basis vectors replaced by their sum. Each of
its two special stars then scores a+1, rather than a. In the
coordinate rounding, keep every pure rho vector, and put one
of the special stars in the last slot if it is used. If both
are used, the rounded pair scores 2a+a≥2(a+1) for d≥3;
if only one is used, it scores 2a≥a+1. If neither is used any
choice works.

For nested masks, intersect the pulled-back physical row-hole
flag with the rho span. The pure rho_i membership is nested;
ordering every rho_i by its earliest birth, and filling remaining
slots, preserves every such membership. If the exceptional
hyperplane occurs, refine the last tie at its a=d−1 level as
above. Any alternative flag is therefore weakly dominated by
a rho-coordinate flag for the aggregate stars. It is harmless
to round to each whole physical width capped at d, since the
actual intersections may only be smaller. The same exceptional
hyperplane can only appear once as a proper subspace of a flag.

A transformed g_h may cover multiple physical columns, but then
its admissible left subspace is the intersection of those column
flags, hence the smallest one. The independent g_h support sets
have a distinct representative system (full column rank implies
a nonzero minor, and a nonzero determinant has a transversal).
Relocating each star to its matched single coordinate preserves
or enlarges its row flag, so using the largest d−1 columns is
optimal. Conversely, put each chosen g_h in that physical slot,
and complete both incidence bases arbitrarily. This proves the
scoped optimum, not just a sufficient construction. It works
over Q; no finite characteristic generalization claimed.

## Joint A staircase, B nested rectangle, C strong tail

When the distinguished common J slot is the widest A missing
column, the previous sparse inner basis still works: g_L maps to
that slot, g_h maps to the sum of its individual slot and the
widest slot. The intersection therefore equals the individual
column flag, and the same B row coordinates remain pure. Put the
rho order from the deadline matching in the first shared axis,
and the dual C alpha order follows. Physical B/C packing is
unchanged from B-E35-JOINT-RECTANGULAR-COHORTS.md.

Example d8 widths 8,6,5,3,2: exact A packet price 49, versus best
single inscribed rectangle price 30. Stacked with the unchanged
B width8, extra four rows at width5, and C width8, combined
projection deletes 213 from rank 2,546 to **2,333**.
Reproducer: `materialize_E35_one_defect_three_rectangles.py FILE
8 8 8 4 --ta=5 --wb-small=5 --A-steps=8,6,5,3,2`.

## Simultaneous B staircase and pure boundary ray

B's right star packets have the same staircase score after
quotienting the fixed left e_X; the synthetic B boundary26 is
sum rho_i minus e_X, so it behaves identically in the quotient.
Use d−2 regular B stars (exclude 3 and L for compatibility with
A and the pure output slot). The extra right ray e_X also has
one boundary19 term per ordinary rho_i. It shares the d strong
column products, not their tags. This extra ray has linear
reward equal to its staircase height, without a deadline bonus.
Try its placement and solve the remaining regular weighted
matching. The exact d8 double staircase mask gives 2,326 products
and 21,778 linear operations vs 2,522+22,208 in identity gauge;
all 21,381,376 exact coefficients and 3 noncommuting trials pass.
The disjoint counts are 49 A, 64 strong B, 42 regular B, 1 B
boundary19 and 64 strong C. Outer-composition status separate.

For completeness the raw A/B ray law comes before any scan:
`Y0(i,h)+Y2(i,h)=X0(i,h)+X2(i,h)=rho_i tensor g_h`, since both
view offsets cancel, the matching P rows add to the S row and
the Q upper row is `g_h`. On a real diagonal this is `ell_h`.
The A edge 6/9 and B edge 8/11 slots select respectively this
expression and its sum with `ell_h`, up to sign. Vertex rotations
choose `ell_h` twice. Boundary heptad slots A27/B26 use the same
paired raw rows at (D,h): the left direction up to sign is
`sum rho_i`, minus e_X before the A row is removed; for B the
fixed e_X is retained. The known `(2,3)` edge dropout is the
reason to exclude h=3, not an empirical absence criterion.
