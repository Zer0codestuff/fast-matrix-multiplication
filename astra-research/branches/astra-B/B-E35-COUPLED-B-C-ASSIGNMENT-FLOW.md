# Exact placement optimisation where B and C compete for the same axis

Use the compatible one-defect chart from B-E35-COUPLED-LOWER-C-COHORTS.md.
After choosing u lower short coordinates, every physical K coordinate j
can host a regular B right star, the special B carrier e_X, or a C
lower row (except C's distinguished row j=0, already handled). A C row
uses a lower B carrier beta_h if j lies in B's wide band, preserving its
strong price but excluding the B ordinary star at that position. The
respective C column-five packet is then counted only in B.

At physical j let b_j be extra B row-hole height, and c_j the C lower
row's usable width (capped by u). Each possible assignment has base
and optional deadline bonus:

| assignment | base | bonus | deadline |
|---|---:|---:|---:|
| B regular | b_j+[b_j=d] | b_j | b_j |
| B special e_X boundary19 | b_j | 0 | – |
| C inside B wide band | c_j | c_j | c_j |
| C outside B wide band | 2c_j | c_j−1 | c_j |

A deadline j claims one distinct short S-coordinate row slot with
ordinal at most j. The B regular, B special and C type caps are d−2,
1, d−3. C gets u eligible bonus ordinals (or u−1 at the weaker
short-span threshold). Allow dummy, no-bonus slots so a direction
need not claim a deadline. Match physical positions, with unit
capacity, against those slots and three aggregate family caps. A
standard exact min-cost integral flow solves this constrained chart
assignment. It is not a lower bound against all arbitrary gauges;
its optimum is for the stated tagged-role assignment grammar.

For materialization pick C row names and B star names from their
respective awarded row ordinals; unmatched roles get distinct
remaining eligible names. Their literal carrier spans are
independent and the cleaned upper/lower K basis copies the desired
physical positions. C arrays may use nonconsecutive rows inside B's
wide band. Exact assertions check rank-one ray forms, all deleted
indices, and pairwise disjointness of every counted tagged group.

The pilot tests 400 small models against independent exhaustive
physical role assignments and independent per-family deadline
schedules. d8 B heights (8,8,5,2,1), C main width 14 plus heights
(6,6,5,4,2) and u=6: best old prefix-rectangle/standalone B price 50,
flow price 69. B wins positions 0 and 1 while C wins 2,3,4,5.
The guaranteed rank is 2,325, and nine further non-counted
projection zeros reduce the actual rank to **2,316**. Directly projecting the prior B-only gauge onto these same masks
keeps 2,344. Better prior C-rectangle gauges 4×4 and 3×5 both give
2,327 after projection, including incidental unpriced zeros. The
new 2,316 scheme therefore beats the best tested actual prior
projection by 11, not its conservative packet-count bound by 28.
All archived controls verify the 21,381,376 exact masked coefficients and three noncommuting block trials. Identity gauge
uses 2,426+22,175; flow uses 2,316+22,488 in the matched fused
structured compiler. This compares arithmetic upper bounds, not
wall time or optimum overall rank.

Implementation: E35_joint_C_B_deadline_flow.py and the archive
certificate `16x17x17_m2316_Q_B-E35-one-defect-coupled-flow-s8-A0x0-B5-8_8_5_2_1-C14x6x6_6_5_4_2-certificate.json`.

## Arithmetic and matched projection update

Pair the B upper/lower source directions on names 1 and 4, reorder
C labels to 1,4,5,6,3, and replace the fully covered short upper span
by coordinate units. Because the A mask is empty, the G1 pivot need
not be g_L; restore e_X. These changes do not worsen the proved
flow price and improve incidental deletions and basis operations.
The exact strongest measured fixture is **2,312 products +21,961
linear**, vs both the actual C-rectangle **2,327+22,681** and the
identity-gauge **2,426+22,175**, at identical masks/structured phase
portfolio and all 21,381,376 exact coefficients +3 each. Ledger
`16x17x17_m2312_Q_B-E35-one-defect-coupled-flow-s8-A0x0-B5-8_8_5_2_1-C14x6x6_6_5_4_2-pair-b1_4-c1_4_5_6_3-unit-phasewise-fusion-matched-arithmetic.json`.

The initial matched full-outer pilot on 15,907 placements reported
one possible 16-product strict improvement. This is not a new flow
win: a stronger old C-rectangle price accounts for all u external
column-five rays when the row's label is not selected. That exact
old price already gives the same 16-product change on that uniform
C profile. Reprice the comparator before reporting any outer gains.
