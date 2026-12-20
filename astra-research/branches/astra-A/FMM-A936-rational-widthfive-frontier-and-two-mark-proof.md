# A936: exact sparse-circuit frontier for five native helpers

Scope: freeze the complement of the named 14-term active packet plus
up to five native A675 helpers. This is a local-width statement about
the current 313 scheme; it is not a global lower bound.

## Census without a 19-billion-loop scan

For each mode quotient by the intrinsic space of the active 14
using exact rational row reduction, then individually clear and
normalize denominators of the 299 helper columns. A925 constructs
additional virtual coordinates as linear combinations of original
quotient coordinates. These are sound for necessary support tests:
a nonzero-coefficient dependence cannot have a singleton at any
original or virtual coordinate.

A926 enumerates every rational circuit of size at most five. Start
at its least vertex. At a partial subset a singleton coordinate
forces inclusion of a further column nonzero there (choose the
coordinate with fewest candidates). If no singleton remains and
the partial set is independent, a circuit extending it must have
an adjacent unselected column in the support intersection graph:
otherwise the relation would decompose into independent graph
components and not be minimal. This is complete because any
positively-supported part of a circuit is either the whole circuit
or is independent. Exact fraction-free elimination checks the
short relation and every deletion; virtual coordinates do not
replace exact rank. Three complete root sweeps return respectively
16,572, 6,386 and 8,402 distinct circuits. A929 reruns every
minimality/rank test independently with FLINT.

A helper is not a coloop in a mode iff it lies in a circuit in
that selection. Thus a packet is not immediately peelable iff
every helper is covered in at least two of the three colors of
circuits. A927 grows by adjoining a circuit for an insufficiently
covered helper, or adding a new helper only after all current
ones are covered. This is complete (a putative final packet
supplies a valid next move) and visits 53,946 width-five states.
It finds exactly 395 nonpeelables out of C(299,5)=19,256,456,934.
The same code at width four independently reproduces all 69 exact
A858 candidate sets, not just the count. Everything outside the
width-five frontier peels to width four, proved in A924.

## Bounds within the 395

A930 batch: 86. A928+A935 exact Horn: 73. A931+A932 marked
directions: 154 verified retractions. A933: all 395 helper-only
tensors are rank exactly five (flattening and/or exact Koszul/
normalized commutator tests); no 5→4 helper-only construction.
A934 verifies that 33 split off as actual independent modal
summands. Over C their rank adds to that of the rank-14 packet by
Buczyński–Postinghel–Rupniewski, Theorem 1.2, rank≤6 clause:
https://arxiv.org/abs/1902.06582. Hence this also rules out a
rational lower count. All A849 lower-bound identities apply over C.
The union of the verified categories has 345 distinct cases below
19 excluded, leaving 50. Counts are not simply added. A937 (general
marks) and A938 (constructive local walk) are separate experimental
runs; no outcomes of those runs are included in this count.

## Two-mark extension

If five helpers have quotient rank q=3 in mode b, a putative
length≤18 loses three paid terms by projecting onto the core
along three independent paid quotient directions. There remain
at most 15 terms. The two independent helper relations in the
b quotient fix two b-core images, starting from the same
unknown sacrifice projector, provided their two actual images
are independent. A931 chooses one paired-mode projection with
a shared factor a0 for both relations, and obtains two auxiliary
paired directions by suitable functionals in the last mode,
while retaining the core. A932 independently reconstructs all
retractions and the two auxiliary functionals and verifies the
physical identities. Thus the residual tensor must realize
the core plus two marked rank-one dyads on independent extra
slices. Eliminating two paid terms along those slices gives a
two-direction shift of the core with rank ≤13.

A931 certifies that such shifts cannot lower the original core
rank below 14 using A849's seven-plus-seven split: the seven
outer slices remain independent if their span meets no allowed
paired shift; in the column/row cases any old outer line that
could contact the shift has coefficient zero in every changing
output vector. After seven sacrifices, kill the six associated
V lines and one W line as in A849. Either a projection kills
both shift directions or their surviving W-flattening column
span is disjoint from the seven-dimensional column space of
the inner tensor. In either case the surviving W flattening
has rank seven. The same proof covers the previous single
marked case q=4; exceptional shifts are only used when verified
identical to the independently excluded A855 shift.

No exact algorithm at 312 has been found by these arguments.
