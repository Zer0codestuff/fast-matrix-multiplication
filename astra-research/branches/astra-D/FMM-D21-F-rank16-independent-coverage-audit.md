# D21 — F30 rank 16 exclusion audit and exact residual rank 17

This is for the *fixed-32* DPS201 binary residual (and its verified
canonical transport), not for arbitrary decompositions of 4×4 matrix
multiplication. An independent replay of the supplied 17-term binary
upper-bound witness checks all 512 coefficients. F's 49-term integral
ambient witness with the same 32 terms was separately verified in D17.

## H = 15 reductions

The two light forms and their coverage are already independently verified
in D20; F10's guarantee also holds at rank16 (if the seven invertible
slices all have at least nine incidences then their count must be 64,
forcing six odd weights, impossible for a binary linear form on a 3-space).
The eight inactive C factors are annihilated by light and their rank
is at least seven since W→H/D has rank seven. Thus their rank is exactly
seven and their unique dependence has support length d+1. Removing any
factor in that dependence leaves a basis. For its seven separating dual
forms (modulo light), the removed factor contributes precisely d times
and is the single common rank-one dyad S. The other seven dyads are all
distinct and unequal to S, since any equality would merge products to
rank≤15 (excluded independently). An error zero in a doubleton is
therefore impossible. Over F2 any nonzero error that is a sum of two
dyads has rank one or two. At rank one, the split shares the left or
right factor, two disjoint possibilities of 254 ordered pairs each.
At rank two, a choice of ordered basis of the column plane yields a
unique split (six choices). The code's column-mask formulas implement
these two cases.

## Independent generation/count of the radius-two dictionary

For each six-dimensional U in the kernel of M+P, write X=M(U) and
Y=(I+M)(U). A projector P agreeing with M on U exists iff X∩Y=0:
then extend X and Y to complementary image/kernel. Since X+Y contains
U, the quotient dim c is ≤2. For each quotient splitting with dimensions
r,c−r, there are 2^(r dimY + (c−r) dimX) graph lifts, independently
choosing the shifts into the opposite fixed space. The sums for c=0,1,2
are respectively 1; 2^dimX+2^dimY; and
2^(2 dimX)+2^(2 dimY)+6·2^(dimX+dimY). Enumerate U by annihilators of
distinct two-spaces in the dual, not by the generator's RREF forward
construction. Subtract 10,795 for a rank-zero error and 127 for each
rank-one error, leaving exact counts for rank two. Independently validate
the rank and idempotence of each binary record and reject duplicates.
For **each** of the 127 forms in both light pencils, both counts exactly
equal the records in the supplied bin files. Totals: 16,560 + 3,496,824
light 4; 9,794 + 2,175,408 light 7.

## Search coverage and exclusions

Recompute 48/4 exact slice stabilizers from the already-verified
automorphisms and check their action on all eight pencil generators:
the normalized AB action is similarity by the A matrix. The 1,527/16,425
anchor representatives give disjoint full orbits covering all 65,025
nonzero dyads in both cases. Independently replay the singleton clique
bounds (no 4 for light4, no 5 for light7), so exactly d=4..7 and d=3..7
are needed. Each of the nine verdict logs explicitly closes the complete
anchor interval from zero to the appropriate orbit count, not a pilot.
The common-anchor DFS requires distinct matrix dyads, commutation,
and independence modulo light; greedy coloring is a proper coloring of
each induced candidate graph, minimum degree bounds clique size, and
the partial linear span test is an exact upper bound. The split between
doubletons and singletons does not remove any feasible branch.

H13 was independently replayed for **rank16** on all 324 octads:
there are at most two contributed dimensions per nonzero syndrome
bucket; for syndrome rank three at least one bucket contributes two.
Modulo a chosen such bucket, search the three possible cosets of a
plane by their summed dimension bounds. Only 48 relevant pairs across
324 rows and none give dimension 16. H14 reps light7 id9/10 were also
independently replayed at rank16: each gives eight projection spans,
each with one exact dyad lift, none all commuting idempotents.
For the remaining H14 cases, checked coverage of the supplied complete
replays: in light4 id1/25, offblock spans of dimensions ≤6 are excluded
by bucket ranks, dimension7 admits one-dimensional kernel including
zero pure-block, and dimension8 is enumerated by the same nontrivial-
bucket/quotient-plane criterion. For light7 id8/26, pure-block rank6
would need two dyads in each of two blocks and at most two total can
remain; dimension7 permits one common diagonal translation and forces
at least two missing canonical rays; dimension8 has no translation
and forces at least four missing rays. These thresholds justify the
coset-size prefilters; all fixed lifts, repeats and zero columns
needed in dimension7 are included. The two large H14 executables and
full common-anchor graph search were audited, not rerun.

The independent verifiers and their logs are `audit_F_rank16_*`;
the original F30 input and verdict logs are read-only.
