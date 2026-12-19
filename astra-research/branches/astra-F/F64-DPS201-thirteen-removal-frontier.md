# F64 — DPS201 radius 13, closed

F62 closes overlap ≥37 on the DPS201 integral-49 binary orbit; the
present question is overlap 36. Binary field F₂ only. An impossibility
here is necessary for an integer algorithm with such a reduction, not
an impossibility over Q or a global rank bound.

## Census and exact reduction

All 262,596,783,764 thirteen-removal masks were counted in the exact
monotone-pruning DFS. F59 requires each marginal ≤9. Exactly 461,558
masks meet this necessary condition. The two-mode block-projection
lemma of F62 closes 449,838 using the completed radius 12: 449,522
isolated single products, 304 isolated three-product blocks, 12
isolated four-product blocks. Every witness is rechecked by its two
rank/direct-sum equalities. There remain 11,720 masks, 9,375 with
maximum marginal 9 and 2,345 of maximum marginal 8. The fast exact
relation-code classifier groups the unpeeled masks into 1,718 types.
Partial color refinement only selects comparison candidates; a found
isomorphism is checked by explicit permutation of the native code
masks in all three modes. The classifier was retested against the
previous canonical radius-eleven classification byte for byte.

For a type with maximum marginal 9, a binary length ≤12 would give
ambient ≤48. F59 requires quotient dimension three modulo W. Since
the local pairspan contains a nine-dimensional slice space, the
local quotient modulo those slices must be exactly three as well.
Hence the same exact Fano certificates as F62 apply. A 128-bit
implementation handles 9×9 pair coordinates, with a successful
planted positive rank-12 affine-cap regression and agreement with
the 64-bit implementation on all regression cases within 8×8.
The fast implementation computes reduced dyads by linear
superposition and avoids repeated adjacency hashes. It is compared
against the broader implementation on an actual 9×9 DPS201 gadget.

## Deep type 0 (six masks) excluded without CP equations

The lower set has 236 relation types. Deep-type numbering in this
section refers to pair49_n13_deep_prepass_bounded.json, not to the
mixed 1,718-type list. Consider deep type 0, shape 8×8×8. A Koszul
flattening has rank 391, with maximum per term 35, so rank at least 12.
Quotient by any line in each mode has a Koszul lower bound ≥11.
A putative rank-12 decomposition must therefore use *distinct*
directions in each mode. At most 22, 17, 22 eligible directions remain
after the projections which would already need twelve terms. Any
two-mode quotient by two chosen directions whose Koszul bound is
≥11 forces the two directions to be in the same CP product: otherwise
both would kill different terms, leaving at most 10.

There are exactly 367 such forced-coincidence pairs in the candidate
domain. To get a deterministic contradiction without SAT or CP atom
equations, choose the twelve selected directions in mode 1
(0-based), the mode with 17 candidates. For either outer mode, those
of its directions with no forced neighbor in the chosen set can be
selected freely. Those with at least two forced neighbors cannot be
selected. The rest are grouped by their single chosen neighbor and
one can select at most one direction per group. This condition is
necessary and is sufficient for the constraints between just those
two modes. Among the 6,188 choices in the middle mode, exactly one
permits twelve selections *in both* outer modes. For it, each outer
mode has twelve singleton groups and one two-direction group, thus
25 possible selections of size twelve. In all 625 pairs of
selections, the three-mode forced-edge graph has a component
containing two distinct directions of the same mode. This cannot
be realized as a collection of CP terms. Thus rank 12 is impossible.

A redundant direction-only SAT certificate (1,079 variables,
24,642 clauses) gives an independently checked DRAT proof, with
1,100 core clauses and 199 core RUP lemmas. Also UNSAT independently:
native-XOR CP encoding with exact slice-rank cuts, and a linear
parity atom selection among 8,228 eligible dyads/triples. These
are alternate encodings of the bounded question, not evidence that
any global algorithm was found. The exact CP SAT also excludes
deep types 1 and 2 (12 masks each). Additional simple substitution
certificates and Fano cases are recorded separately in their
journals; there is no finished coverage claim at radius 13.

## Replay

From class-seeds/arbitrary-single:

    head -50 ../../rank48-public/full_binary_rank49_population_flips.in |
      ./pair49_deep_removals.run 13 9 yes >pair49_deep_removals_0_n13.txt \
      2>pair49_deep_removals_0_n13.log
    python3 -B pair49_n12_split_drop.py 13
    python3 -B deep_removals_types_match.py 13 \
      --exclude pair49_deep_removals_0_n13_split_drop.json --tag _unpeeled
    python3 -B pair49_n12_local_fano.py --n 13 --class-tag _unpeeled \
      --prior-closed --prefer-lowslice --engine deep_local_fano_frontier128_fast.run
    python3 -B pair49_n13_deep_prepass.py --tag _bounded
    python3 -B pair49_n13_deep_exact_sat.py 0 1 2 --strong --seconds 180
    python3 -B pair49_n13_deep_atoms.py 0 --pairs --seconds 180
    python3 -B pair49_n13_deep_deterministic.py
    python3 -B pair49_n13_deep_direction_only.py 0
    ../../rank48-public/proofs/drat-trim.run pair49_n13_deep_dironly_0.cnf \
      pair49_n13_deep_dironly_0.drat -w

Fano and bounded SAT journals are resumable only on certified completed
rows. A timeout is not a negative result. Do not mix the independent
class numbering of the low-marginal list and all unpeeled types.

## Intrinsic tensor classes of the residual list

The 1,718 codes describe old decompositions, not tensor isomorphism
classes a priori. For each of the three modes of each representative,
we computed the multiset of ranks of every binary slice (all covectors),
an invariant of tensor equivalence under GL(F₂) on the three modes,
allowing mode permutations of matching dimensions. These invariants
give 1,714 singleton classes and exactly two collisions, (1566,1591)
and (1571,1597), in the all-unpeeled numbering. For both collisions
there is an explicit invertible tensor change of basis, verified
independently in all local tensor coefficients. Thus the exact number
of intrinsic tensor types in the unpeeled list is **1,716**. This
merges only the two indicated pairs; it says nothing about tensors
from excluded masks, and does not presume any extension of the
local isomorphisms to ambient isotopies of MM.

    python3 -B pair49_n13_tensor_invariants.py
    python3 -B pair49_n13_tensor_isomorphism.py
    python3 -B pair49_n13_tensor_iso_replay.py

For deep type 1, simple degree peeling suffices with the first mode
pair. A candidate direction u must exclude all its forbidden partners
and all but one forced partner in any other mode whose eligible
directions are distinct. If that requires discarding more than the
difference between available and twelve, u is impossible. Iterating
on the first pair drops initial cardinalities (32,16) to (12,13),
then the second cardinality to eight, a contradiction. This is a
short alternative to the exact CP UNSAT for this type.

Both extraordinary local equivalence pairs are now certified precisely
rank 13. For (1566,1591), the verified rank lower bound from ordinary
Koszul is 12, but a direction-quotient replay leaves only nine possible
distinct directions in mode 0, ruling out 12. For (1571,1597), the
projection replay leaves (13,12,13) eligible directions. Eight checked
pair quotients already make degree peeling lower the necessary sets to
(11,11,13), so again 12 is impossible. A redundant exact CP SAT is UNSAT
on both source representatives. Each orbit has 24 native masks across
its two relation types. Since the old decompositions have thirteen
terms, each of these two local tensors has rank exactly thirteen and
**two inequivalent optimal decompositions**. Indeed an equivalence of
decompositions would permute terms and carry all three relation codes
simultaneously, which was exhaustively ruled out by the relation-type
classifier. These are decomposition results for the localized tensors,
not a new ambient algorithm.

    python3 -B pair49_n13_iso_targets.py
    python3 -B pair49_n13_eligible_peeling.py \
      --bounds pair49_n13_deep_iso_targets.json --ids 1 --quick --tag _iso
    python3 -B pair49_n13_deep_exact_sat.py 0 1 --strong --seconds 360 \
      --bounds pair49_n13_deep_iso_targets.json --tag _iso

Co-located direction constraints remain useful beyond these examples:
the degree filter is applied to all deep types with at least two
certified distinct-direction modes, and the strongest remaining cases
are sent to the exact CP solver by a separate queue. The branch-wide
snapshot checker is pair49_n13_checkpoint.py; it deducts only exact
results and unions all masks without double counting. Remainders are
not the same as binary or integral witnesses.

## Completion (05:08 CET)

The radius-13 census is **closed**, with no surviving mask. Exact union
in pair49_n13_checkpoint.py: 449,838 by the two-mode peel, and the
following 11,720 additional masks (disjointly counted in this order of
certificate categories):

- 5,827 by the quotient-three search with optional direction filters,
- 3,548 by ordinary Koszul lower bounds on max-nine types not already
  covered in the first category,
- 1,893 by lower-marginal Koszul direction certificates,
- 236 by forced-edge degree peeling,
- 216 by exact CP/finite-atom SAT, including the final 16 types (174 masks).

All 9,375 residual max-nine masks (1,482 types) were closed within the
first two categories. The improved max-nine Fano search first computes
for each mode the projected middle Koszul rank under every single
direction quotient. A direction whose quotient needs ≥12 terms cannot
appear in a rank-12 decomposition. If each projection needs ≥11 terms,
selected directions in that mode must additionally be distinct. In
some cases fewer than twelve eligible directions suffice as a
contradiction. Otherwise enumerate actual rank-one dyads only from the
Cartesian product of the eligible directions in the two pair modes
and exclude ineligible coefficient directions in the third mode.
The F59 occupancy filters still hold for these allowed buckets, since
a candidate can use only allowed factors. A scanner rank truncated at
cut+1 is used only as a **lower** rank certificate. Full, independent
rank checks agreed on sampled quotient scans, and the restricted Fano
engine recovered planted positive 8×8/9×9 pair cases with direct
coefficient verification. No negative result is inferred from a timeout.

Final statement: **no binary algorithm with ≤48 terms shares at least
36 of the 49 original products of a binary reduction in the certified
DPS201 orbit**. This implies that an integral 48 with such a reduction
must differ in at least fourteen original products. It neither finds an
integral 48 nor excludes integral 48 globally. The next radius census
uses the fused C++ peel to avoid writing already excluded masks;
its radius-13 control agrees exactly with the independent Python peel
on all 461,558 cases.
