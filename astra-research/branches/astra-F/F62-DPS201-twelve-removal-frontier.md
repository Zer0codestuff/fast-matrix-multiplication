# F62 — DPS201 radius 12 (closed)

Binary field F₂ only, hence obstructions for integer decompositions with
the specified binary overlap. F61 remains the completed radius:
no binary ≤48 shares 38 or more literal old products. Before this note, the objective at
radius twelve is to rule out overlap 37.

For n=12, all 92,263,734,836 subsets were counted by exact monotone
rank pruning; 22,180 survived the F59 bound n−r_m≥4 in every mode:
20,408 of shape (8,8,8), 565 in each of (7,8,8),(8,7,8),(8,8,7),
and 77 of shape (7,7,7). There are 675 relation-isomorphism classes
of those masks. Counts include no truncated shard.

## Exact elimination on an isolated block

Let J contain the removed products and I⊂J be a block of k terms.
Suppose in first mode m their factors are independent and span a
k-dimensional subspace E with zero intersection with the span of
the remaining factors. In a second mode b, suppose likewise the
span F of the group's factors has zero intersection with the remaining
span G, without requiring the group's factors to be independent there.
Let T_J denote the corresponding local tensor. If its rank is ≤r,
project a decomposition onto concise factor spaces and then choose k
of its m-factors with independent images in the quotient by the
remaining m-space. These exist since marginal conciseness forces the
factors of a decomposition to span the full marginal. Project away their
span, fixing the old remaining m-space; independently project b along
F, fixing G. The second projection kills the old block even after the
first, while the first kills at least k decomposition terms.
Consequently rank(T_{J\I})≤r−k. The reverse bound follows by adding the
k native terms, so rank(T_J)=k+rank(T_{J\I}).

In particular, a term that is a coloop in two mode matroids can be
peeled. The replay uses the stronger version: a whole b-mode connected
component composed of m-mode coloops qualifies. Its connected components
are computed by joining the positions in the fundamental circuits of a
column basis; the code checks the stated rank/directness conditions again
for each recorded witness. Here every witness has k=1. The F61 radius-11
closure is enough after restoring that native product. The exact test
removes 16,508 masks: 15,010 of shape (8,8,8), 474 of each mixed shape,
and 76 of shape (7,7,7).

## Only surviving 7×7×7 mask is excluded

The 77 deep masks of shape (7,7,7) have just one not peeled:
22630521438336, fast isomorphism type 668. Its ordinary middle Koszul
flattening in each mode has rank 216 and a rank-one term contributes at
most 20, so any rank ≤11 would use exactly 11 terms. Every single
direction quotient in mode 0 has some Koszul bound at least 10, and
exactly 15 directions have strongest bound exactly 10; the other 112
have lower bound 11. Thus the hypothetical eleven factors are nonzero,
distinct, and drawn from those 15. For each of the following five
2-spaces in mode 0, the resulting 5×7×7 tensor has middle Koszul
flattening rank 61; a term contributes at most 6. So the projected
rank is at least 11, and no selected direction can lie in any of
these subspaces:
  
- span(2,17), span(17,72), span(5,74), span(20,74), span(2,91).

These exclude seven of the fifteen directions, leaving exactly
{1,10,11,16,32,64,80,123}. Eight distinct directions cannot fill the
eleven-term decomposition. Conversely, there was no assumption that
the remaining eight directions are feasible. The redundant general SAT
encoding of one-/two-mode and subspace restrictions gave an independent
DRAT check (31 core input clauses, one core RUP lemma, VERIFIED).
This closes the entire marginal-(7,7,7) case.

## Remaining cases: quotient-three Fano planes at marginal 8

Before the Fano queue, there were 5,671 masks (489 types) unclosed,
each with at least one 8-dimensional marginal. Fix that mode and
write P for its 8-dimensional slice space. A concise local candidate
of ≤11 terms gives a true ambient candidate of ≤48 by adding back all
unchanged products. The F59 obstruction requires a quotient of dimension
at least three modulo the true 49-dimensional W. Since the local pair
span contains P⊂W, eleven independent dyads and a quotient of dimension
exactly three are forced. Its image modulo P is a Fano plane.
The quotient map from it into the ambient quotient by W must be
injective. It is necessary, in particular, that the quotient by the
span of the 12 *local native pair factors* still have dimension three.
This weaker test is intrinsic to the isomorphism type and so does not
require a distinct ambient W chart for each placement.

The F59 constraints on the active classes also transfer by that
injectivity. In the full plane let p be the number of classes occupied
by available rank-one dyads (not necessarily used by a candidate),
and call a bucket truly heavy if it has two dyads with rank-two
difference. It is necessary that p≥4 and that there be at least
3,3,2,1 truly heavy buckets for p=4,5,6,7, respectively. If p=4 the
classes must be an affine cap. The lower bounds are monotone in p and
every chosen heavy bucket is heavy in the full plane.

An exact speed-up can enumerate only occupied Fano lines incident to
a truly heavy bucket. For p≥5 there is always such a line through any
heavy point: five or more occupied points include four or more other
points in its three pairing classes. For an occupied line with heavy
point h, the four points off it pair by addition of h. If p≥6, one such
pair is occupied and is accessible using only heavy lines. If p=5 has
three required heavy buckets, and all three are in the line, every pair
off it links via a heavy point in the line. Otherwise at least one
outside point is itself heavy and links to the other occupied outside
point. Hence in every case an accessible outside anchor spans the
whole plane. The code canonicalizes only among these accessible
anchors and among heavy occupied lines. For p=4 there must be three
heavy points in an affine cap; their independent triple determines
the plane without using any lines. All bases in qualifying planes are
then enumerated and solved against the known slices. This optimization
was compared with the broader rank≤3 quotient-line generator, which
was in turn checked against quadratic quotient-line enumeration.
Positive models, if any, must still be reconstructed and rechecked
in all 4,096 ambient coefficients and separately checked modulo four.

## Replay

From class-seeds/arbitrary-single:

    head -50 ../../rank48-public/full_binary_rank49_population_flips.in |
      ./pair49_deep_removals.run 12 8 yes >pair49_deep_removals_0_n12.txt \
      2>pair49_deep_removals_0_n12.log
    python3 -B deep_removals_types_match.py 12
    python3 -B pair49_n12_split_drop.py 12
    python3 -B pair49_n12_deepest_direction.py --subspaces 3
    ../../rank48-public/proofs/drat-trim.run pair49_n12_deepest_direction_s3.cnf \
      pair49_n12_deepest_direction_s3.drat -w
    python3 -B pair49_n12_local_fano.py --timeout 120

The latter writes an exact journal per completed type; timeouts and
partial logs are not negative results. deep_local_fano_frontier.cpp is
the optimized exact quotient-three enumerator used by default. Previous
journal rows from deep_local_fano_lowrank.cpp are valid, too. No
char-zero or integral rank-48 certificate in this note.

## Completion (04:43 CET)

The radius-12 search is **closed**. The Fano journal has exactly 489
completed types and no timeouts; they account for all 5,671 masks of
maximum marginal eight not handled by the two-mode split. There are
zero binary decompositions in the remaining Fano planes. The partition
checker pair49_n12_checkpoint.py independently reconciles the full
census, projection witness list, exceptional Koszul mask, class lists
and per-type replay journals: 16,508 + 1 + 5,671 = 22,180; nothing
unclassified or unresolved. In addition to comparisons against the
previous line enumerator, the frontier engine recovered a planted
positive rank-11 decomposition of an 8×8×8 tensor through the affine
cap branch. Its 128-bit extension, which is not needed for this proof,
recovered a planted positive rank-12 decomposition on 9×9 pair
coordinates. The actual DPS201 12-removal census has no positive.

**Final exact conclusion at this radius:** no binary decomposition with
at most 48 products shares 37 or more literal products of a binary
49 belonging to the certified DPS201 orbit, and no integral 48 can have
such a reduction. At least thirteen old products must change. The
full rank-48 question over Z is open in this work; no conclusion over Q
is inferred. The radius-13 census is already running separately.

Aggregate exact Fano diagnostics (with multiplicity across the 489
localized searches): 1,037,090 planes passed the initial capacity and
bucket thresholds; 243,004 canonical plane instances were checked, and
none offered the required full independent dyadic basis after the
pairspace cuts. These plane counts are implementation statistics,
not orbit counts, and are not added to the 22,180 removal masks.
