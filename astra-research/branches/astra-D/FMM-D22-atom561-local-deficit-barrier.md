# D22 — Atom 561 cannot reach three dirty products at deficit at most seven

This result concerns only the five-slot tensor [3,96,207,278,283] in the
D13 7×7×9 primitive trace scheme. Integral projection onto its saturated
4×4×3 marginal lattice is exact, so the result applies even if proposed
factors in a local replacement initially use ambient coordinates.
D19 realizes four dirty products with total deficit 7 in this packet.
No packet replacement using at most five products and at most three
nonintegral terms has deficit at most **8**. More strongly, at most
two dirty products are impossible even with arbitrary power-of-three
denominators. A larger packet, or a decrease to three dirty terms
with deficit at least nine, is not excluded by this certificate.

## Reduction and leading residue coverage

Let Z be nine times the packet tensor in the saturated integer basis,
and let P be its nonzero rank-one residue modulo 3. If at most three
terms have poles and total deficit is ≤8, a highest pole of order three
or more must occur twice, since otherwise it cannot cancel. The only
third-order possibilities are (3,3), (3,3,1) and (3,3,2). With maximum order two,
the possible profiles are (2), (2,1), (2,2), (2,1,1), (2,2,1), and
(2,2,2); profiles of smaller maximum order cannot yield P.

A single quadratic high term has leading residue P. The balanced
residue lift gives a first carry modulo 9. Quotient its freedom by the
ordinary rank-one tangent. Explicit first-order lifts across every
gauge-normalized residue give no carry of rank zero or rank one, and
21 first lifts with rank two. These rank-two residuals have at least one
flattening of rank two, so all ways to split into two rank-one atoms
come from the independent rank-one basis pairs in that two-dimensional
contraction image. They yield 36 exact simple residue decompositions.

A sum of two nonzero rank-one tensors which is rank one has at least
two shared projective factor directions, unless both are proportional,
an included special case. Indeed, each mode in which the first two
factors are independent exposes independent opposite pair vectors
unless those two opposite pair vectors are proportional; rank one
forces both opposite factors to be proportional. Thus enumerate all
three possible varying axes and every split in that mode, deduplicating
term permutations. There are 91 exact residue splittings of P.
In the tangent quotient no first carry is zero; 12 splittings admit a
simple rank-one residue, in 36 ways.

For three quadratic poles, a four-term linear relation consisting of
the three residues and minus P is completely covered by (i) all four
directions in some one mode coincide, or (ii) P itself plus a
canceling pair of proportional terms. For a proof, writing the
flattened relation as X diag(w)(Y⊙Z)^T=0 yields pairwise mode-rank
sums at most four, since the rank of the pair columns is at least
either individual rank. If one mode has rank ≥3 another has rank one.
If all three ranks equal two, each pair span has rank two and contains
only two projective rank-one rays: in a basis of its two rank-one
columns the two directions of each factor are independent, and a
combination with both coefficients nonzero has rank two as a matrix.
The four columns split into two groups, each requiring at least two
columns to cancel, so the remaining mode is proportional within each
group; P is thus paired with itself. For the common-mode class,
pairwise matching in a finite rank-one matrix dictionary enumerates
all possible triples; in the cancellation class enumerate all
20,800 rank-one projective factors. Exactly 30 distinct residue cases
pass the first carry.

For two cubic poles, their leading residues must be identical up to
the sign that cancels, and the next nonzero residue P must lie in their
common Segre tangent. A rank-one tensor in such a tangent shares at
least two factor directions with its base, because its double
exterior contraction vanishes in every pair of modes. This gives
91 possible bases. The difference of the first factor increments is
therefore an exactly-aligned tangent lift. The common first
increments can enter the next carry through the mixed quadratic
contribution with this difference, while second increments can vary
in the usual tangent. This is purely linear over F3. No zero carry
is allowed; 12 bases admit a simple residue, likewise in 36 ways.

For (3,3,2), the first difference of the cubic pair is the difference
of the rank-one target P and the quadratic atom's leading residue R.
If this difference has rank two and belongs to a Segre tangent, its
two-term sum must share a mode. Indeed, a Segre tangent with all three
transverse increments nonzero has rank three: on the local 2×2×2
concise tensor, the matrix slice along the transverse third direction
becomes a nonzero nilpotent after normalizing by the invertible base
slice, inconsistent with a rank-two decomposition's simultaneous
diagonal form. If exactly one mode is shared, the difference is a
rank-two matrix along that mode. Its candidate tangent base pairs
are the rank-one pairs in its row and column spaces for which double
quotient contraction vanishes. If at least two modes are shared,
the difference is rank one or zero. The rank-one case shares two
modes with the cubic base; the zero case has the same first carry
as the already enclosed cancellation case of three quadratic poles.
This exhausts the 36,136 candidate base/leading-atom pairs; exactly
57 pass the first carry.

For two dirty terms of common highest order h≥4, nine times the
packet is W, and the two primitive cubic-or-higher numerators must
agree modulo 3^(h−2). After fixing a unit coordinate in each first
and second factor and absorbing scalars in the third, primitive-factor
agreement follows from equality of tensor coefficients: the C vector
is read from the two fixed coordinates, and a unit C coordinate
recovers A and B. Hence after division by 3^(h−2), W modulo nine
is a single tangent. Its first carry is the same linear envelope
used for (3,3), but without the quadratic term from dividing by 3.
That quadratic term lies in the same tangent: because the leading W
is rank one and shares two base directions, at most one transverse
increment is nonzero and the remaining possible increment is scalar.
Thus the exact exclusion of a zero simple carry in (3,3) applies
to all h≥4 as well. If the two highest pole orders were unequal,
cancellation would be impossible.

## Full modulus-27 test

After fixing a first residue decomposition, solve its affine
first-increment equations over F3. Higher increments contribute
only the usual tangent freedom (plus the same mixed term for the
common cubic-pole variation); no need to guess integral higher
factors. Project the modulus-27 carry by this envelope. Each of the
two remaining integral products reduces to a rank-one tensor, or zero.
A complete signed dictionary of 20,800 projective rank-one tensors,
with zero, is projected into the quotient, and a packed ternary test
checks all sums of two exactly.

- (2,1,1): all 36 first layers, zero.
- (2,2,1): all 2,430 second-increment choices, zero.
- (3,3,1): all 2,430 second-increment choices, zero.
- (3,3,2): all affine first increments of all 57 cases, 15,309 distinct projected carries, zero.
- (2,2,2): all affine first increments of all 30 cases. The projected
  carry is a degree-two polynomial on each affine family; enumerate
  its values and deduplicate only exact equal vectors. Among 29,808
  distinct targets (counted separately per residue family), zero.

The first-order exclusions apply without any further clean-term
restriction when only one or two terms have poles. All assertions are
small-scope exact arithmetic; no failed rational search or timeout
is used as an impossibility certificate.

Replays and artifacts: `packet_561_three_dirty.py`,
`packet_561_profile211_{result,mod27_result}.json`,
`packet_561_profile221_{mod9_result,mod27_result}.json`,
`packet_561_profile331_{mod9_result,mod27_result}.json`,
`packet_561_profile332_mod9_result.json`,
`packet_561_profile332_mod27_prepare.py` and `packet_561_profile332_mod27_find.log`,
`packet_561_profile222_mod9_result.json`,
`packet_561_profile222_mod27_prepare.py`,
`packet_561_profile222_mod27_find.cpp`,
`packet_561_profile222_mod27_find.log`.
