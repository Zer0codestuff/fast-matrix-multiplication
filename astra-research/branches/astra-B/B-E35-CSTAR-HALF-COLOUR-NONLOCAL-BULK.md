# Nonlocal replacement on the one-defect C-star graph

This changes the three-ordinary-label sector of a *masked* tensor,
not the unmasked rank. Work in the one-cut odd E35 chart after exact
C-only coherent potentials. Let E be a directed graph on m chosen
ordinary marks, none equal to 0 or L=d-1, such that every allowed
arc satisfies C=(x,y,-x,-y). Retain only arcs belonging to at least
one allowed ordinary oriented 3-cycle. Let F count these cycles up
to cyclic rotation, counting the two directions separately.

For an arc e=(u,v), write N_e={w : v→w,w→u both allowed}. All
angular packets of the cycles can be replaced without affecting
the other raw terms. The cost of the new angular sector, after
updates to separately counted live edge products, is at most
```
min(R_Q(2m,2m,m), 4 R_Q(m,m)) + 8 |E|.
```
For a full clique the previous C-only pair-pivot route charges
7F=14 C(m,3), excluding the edge products counted separately.

## Explanation and exact proof

1. **Three distinct arcs.** A single ordinary angular packet,
   expanded coefficient by coefficient (E33's raw expansion), has
   zero three-distinct-arc support in anticyclic leg assignment.
   The cyclic assignment is the 2×2 color matrix trace with sign
   (-1)^color-row on each factor. Under the C star the signed color
   matrix C has both rows equal to (x,y). Hence collapse the two
   columns of B; retain A at size 2m×2m and C at m×2m. The full
   trace is one product of 2m×2m by 2m×m, and an equivalent
   implementation is 4 square products M_m. Input/color blocks on
   disallowed arcs (including diagonals) are set to zero.
2. **Two distinct arcs.** For each directed arc and each repeated
   phase, E33's two correction outputs are a sum of the third
   factor on arcs v→w or w→u, with w∈N_e; sums are linear and
   cost no additional bilinear products. E33 groups these into two
   2×2 color pair spans, each priced at three. In phase (B,C)
   the sums C0+C2 and C1+C3 are zero; four row terms disappear
   completely. In phase (A,B) the two column receivers see only
   C0+C2 or C1+C3 on the exterior arc, and their exterior costs
   are zero. The surviving counts are (4,2,6) = 12.
3. **One arc.** Its coefficient is multiplied by |N_e|, since
   each admissible third name supplies the exact same raw local
   coefficient. The projected 4×4×2 same-edge tensor is in the
   12 existing pair spaces. The exact coefficient vector needs
   only eight changes: see same_edge_coefficients in
   B-E35-CSTAR-HALF-COLOUR-NONLOCAL-BULK-EXACT.json. The solver
   replays all 32 scalar entries over Q, and independently tests
   the complete unmasked color projection in 21 rational block
   trials with 3 through 9 names. This step is uniform and does not
   assume a clique or nonzero numerical genericity.
4. **Four existing receivers.** In phase (A,B), the first two
   remaining products have A0,A1 and share the B factor B0+B2.
   Their pair sum is the fixed A⊗B pair of edge slot 8.
   The other two have A2,A3 and B1+B3, summing to the negative
   of the fixed A⊗B pair of edge slot 0. In phase (C,A), two
   pairs similarly sum to (x+y)(A0+A2) and -(x+y)(A1+A3),
   the fixed far pairs of slots 6 and 1 respectively. For any
   two raw pair dyads U,V, use U(O-Q)+(U+V)Q while adding Q
   to the existing receiver (with the stated sign); only the
   first product is new. These four changes are disjoint by
   native tag and commute with one another. Slots1/6 have
   nonzero B in the baseline because B is unmasked. For C
   slots0/8, let e=(i,j), choose a third ordinary mark l not
   equal to i,j,0,L and perturb the single adapted C row d+j
   by the signed coordinate difference e_(d+i)-e_(d+l) for
   slot0, and e_i-e_l for slot8 (take l outside 0,L; d>=5 has
   at least three eligible ordinary labels). The perturbation is
   orthogonal to all masked C native row-sum functionals and to
   the X cohort, and the explicit short-column fill vanishes.
   It leaves all coherent s_i choices fixed (raw opposite row
   signs), and each receiver then sees one nonzero entry.
   Exact current code checks this constructive support witness
   for all i,j at d=5,8,12,16, returning -1,+1. Subsequent
   optional B projection is valid; don't blindly add a B rebate
   counting any of these receiver tags again.

All partition corrections use N_e, so the proof also applies to
the directed non-clique E produced by Ferrers zero flags. One may
apply the nonlocal replacement to any subgraph whose cycle packets
are selected, merging other local face identities only afterwards.
They send their independent corrections to B in slots1/6 and
can superpose. No diameter/symmetry property of E is used.

For m=28 four exact LITA28 leaves
at R=9,832 give 39,328 core and 6,048 corrections, 45,376 vs 45,864.
For m=30 the matched table has R(30,60,60)=47,496, which is four
LITA30 leaves at 11,874, plus 6,960 =54,456 vs 56,840. These are
bulk-sector prices before arbitrary full-factor recompression, not
claims about full matrix products or historical priority.

## Physical non-clique replay

The d8 one-cut fixture uses 17 arcs and 12 admissible orientations.
Replay removes 96 raw angular terms, changes precisely 68 existing
edge factors, and adds 136 repeated terms and 144 elementary core
terms; total 2,579, zero of all 21,381,376 exact coefficients plus
three noncommuting blocks. This elementary small core is intentionally
not a rank improvement. It verifies all sign conventions and the
per-arc neighbor intersections in the actual coordinate chart.
See `16x17x17_m2579_Q_B-E35-CSTAR-HALF-COLOUR-NONLOCAL-GRAPH-profile12-12-10-8-6-6-certificate.json`.
Of 600 sampled large C-only rectangles (native fits under 96), this
nonlocal price never beats the same-mask guillotine portfolio; the
best comparison still loses by 16,438. The sector comparison is
not an outer-frontier claim.

## Both A and C half-colour: a smaller core and four new terms per arc

Assign A's row-sum rays to the upper coordinate of each paired
short flag used by C; shear the companion C column beta_i by
subtracting alpha_i. These operations preserve all the C even or
odd prefix spans used by the initial order. On the other A axis
choose a column flag containing every selected alpha_i,beta_i.
An A zero rectangle with m such rows and 2m such columns makes
both P_A and Q_A zero on all selected arcs without any logical
potential in A: the short structural defect is an A row defect,
not an A column defect encroaching on these choices. The two
physical masks are compatible since A's m row directions have
full pairing rank with the m paired C column flags.

The core is now M(m,2m,m) (or two M_m), because the signed color
rows in both A and C coincide. The repeated terms occur only in
phases (A,B) and (C,A), with counts 4 and 2; both phase-one terms
are now zero after projecting the exterior A factor. The uniform
same-edge target still has an exact representation in the six
retained spans: the 16-entry check uses eight ±1 coefficients,
`B-E35-CSTAR-DUAL-HALF-COLOUR-NONLOCAL-EXACT.json`. Merge the two
pairs in phase (A,B) into the same existing slots0/8, leaving just
4 added products per allowed arc. Their B factors are unprojected
and each A sum A0+A1 or A2+A3 survives on an antisymmetric row-pair
test with only an off-diagonal ordinary column nonzero; the same
C support witnesses apply exactly. Slots1/6 are already zero on
their A factors and are **not** counted as reservoirs.

The one-orientation angular coordinate spans have ranks (8,7,8)
in A⊗B,A⊗C,B⊗C; after any of the eight allowed A⊗C pivots, all
three pair ranks are exactly seven. This only rules out a second
pure within-face pair pivot in that chart. It is not a rank lower
bound against edge updates or other algorithm families.

The d8 physical dual replay removes 64 angular terms, updates 24
edge products, adds 48 elementary core and 48 repeated terms:
2,378, zero on all 21,381,376 coefficients plus three blocks. Its
local pair comparator 2,338 is better at this small size, so this
is a sign and coupling test, not a local saving. The first plain
two-square even LITA cost win against the sector comparator is
m12: 2×1080 + 4×132 = 2,688 vs 3,080 (−392), before any extra
drop from projected diagonal blocks. Large exact same-gauge replay
uses the actual reduced LITA square source.

At d14,m12 the physically masked **28×29×29 / 8,326** construction
versus the same local-only 8,850 is archived. The two 1,080-product
LITA squares become 2,028 active products after the literal diagonal
holes (132 omissions). There are 440 angular packets, 3,520 removals,
264 existing edge updates and 528 new corrections, starting from
9,290 raw terms. Complete 554,508,304 exact Brent entries and +3
zero. This is before same common-leg compression; the proof and
compilation are independent of whether the same-mask split wins.
