# A full lower C band with its anchor and a simultaneous B staircase

Native format is (2d,n,n), n=2d+1, d≥5. A has no hole. C's
masked rows are the last q rows, all over its d lower coordinates
on the short axis. B has its last W output-axis columns masked to
nonincreasing heights 1+b_j on the middle axis. Assume W<q. Put the
C strong X row in position j=0 and the C e0 anchor at j=q−1
(tail ordinals start at zero). The latter is exterior to B. The
relative price below is an upper bound for this shape-restricted
tensor, not an unrestricted rank result.

In the existing raw one-defect chart, the ordinary C rays are
l_h=e_d−e_(d+h) for 1≤h<d−1 and l_(d−1)=e_d.
Their natural B carriers beta_h, 1≤h≤d−1, pair diagonally, with
nonzero diagonal entries (and e0 pairs zero). The anchor e0 pairs
nontrivially with only the B strong ray g0, so forbid that ray in B.
B retains its width-W strong packet using vectors orthogonal to the
outside C rays and the anchor. In fact its 2d+1 raw strong rays are
a basis (see the one-defect double-cohort proof); exactly one is
forbidden for each C exterior ordinary row, and one more for the
anchor. Thus completion is possible provided
W + (# ordinary C roles exterior to B) ≤ 2d. The j=0 B pivot can be
any still available strong ray; it has nonzero X coefficient.
Subtract this pivot and then the beta_h duals to clean remaining
non-pivot physical columns, preserving the relevant coordinate flag.
The anchor column can be the literal unit e0.

The full d-wide short band contains every lower right vector,
including the dependent ray for h=d−1 and the synthetic ray.
Therefore an ordinary C role gives 2d+1 deleted products inside
B, or 3d+1 outside. Inside, d column-slot-5 terms are counted
only in B. For h=2 the source already deleted edge(2,3) slot4;
apply one correction at full cardinality d−1 by assigning h2 last.
The C anchor contributes 2d+2 further terms. Each ordinary
C role adds one distinct bridge edge(h,0) slot11 since its C factor
is (e0+l_h)⊗(a signed sum of lambda0 and lambda_h), now zero
by the two rows. With individually sign-normalized rays the last
index uses a difference, which has the same full-lower support. Neither
anchor column-slot-2 nor these bridges overlap B: g0 has been
excluded, including as a B ordinary star. Other B tags and C tags
are disjoint. The remaining usual B regular stars omit 0 and 3;
the special X boundary star is unchanged.

This is an exact min-cost flow over the named inventory. Reserve
the anchor position in advance. Use the usual B deadline bins but
cap them at d−3. C roles have constant price 2d+2 inside B or 3d+2
outside B (including bridges); the last C unit has cost 1. Add
2d+2 for the anchor, and d(W+1) for the strong B and strong C
packets. Code E35_joint_C_B_deadline_flow.py::optimal_full_anchor,
140 independent exhaustive subset/deadline controls.
The materializer rechecks all coefficients and subset overlaps
directly, including l_(d−1), h2 and the anchor/bridge tags.

- d8: B heights extra (4,3,1), nine C rows of width 8.
  Guarantee 2,323; actual **2,319**. Old standalone 2,339 C
  anchor projected to the same B+C holes gives 2,323, and after
  exact common-leg compression 2,322; matched compression gives
  no reduction to 2,319. Old nonanchor joint flow is 2,358.
  Every listed comparison independently verifies the same
  21,381,376 exact coefficients and three noncommuting blocks.
- d12: B heights extra (12,9,7,3,1), thirteen C rows of width 12.
  New **6,634**, all 225,000,000 exact coefficients and three blocks.
  Direct d12 and comparator archives use the same physical holes.

## Anchor inside B; matched second fixture

The anchor is not forced exterior. Any C position j>0 inside B may
carry g0 itself. C's e0 then occupies just that coordinate by the
same cleanup as the beta_h directions, using g0−X-pivot correction.
Its d column-slot-2 products are already in the B strong packet,
so charge only d+2 extra anchor products (not 2d+2). The B regular
g0 star remains unavailable; consequently bridge edge(h,0) slot11
still adds once per ordinary C role. Outside B, g0 is excluded
as in the exterior proof. Select the best anchor position by exact
flow, with equal B deadlines interchangeable. This extension also
permits W≥q. The 140 exhaustive controls now independently handle
both interior and exterior anchor locations.

Interior physical d8: 8-wide B, 6×8 C, anchor position 5. Exact
2,373, with 21,381,376 exact checks and three noncommuting blocks.
Exterior d12: prior standalone 6,691 projected to the same B+C
holes gives 6,647; exact common-leg compression changes it to 6,646,
and leaves new 6,634 unchanged. Both checked at all 225,000,000
coefficients and three noncommuting blocks. The d8 and d12 files
are bounds on different masked operators from the interleaved
A/B/C fixtures, not a direct rank comparison to those operators.
