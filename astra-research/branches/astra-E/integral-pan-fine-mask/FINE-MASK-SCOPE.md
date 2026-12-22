# Independent fine half-banks cannot cut the leading cubic coefficient

Allow each ordinary pair-label to retain its entire two-coordinate
bank or no bank independently on each of the six physical
(axis, fine phase) pairs. Thus its nonempty membership is a
six-bit mask, not just one of the seven coarse memberships.
Keep arbitrary nonnegative multiplicities of the 63 types.

A term on three distinct ordinary pair-labels only meets those
labels in its actual physical factors, since the base chart is
support-two at each ordinary row/column and neither anchor is
present. Enumerate the eight lifts to signed macro labels, all 16
terms (four symmetric and twelve mixed), and cancel every pair
of opposite identical physical rank-one terms, normalizing the
three factor signs. Such a surviving term must involve all
three pair-labels: if a label is absent from all three physical
factor supports, every vanishing arc incident on it is zero
independently of its choice of sign. This independence holds
because each ordinary E or P support on an allowed full pair
is nonempty for either sign. Flipping that label gives an
identical physical atom with opposite weight. Consequently,
different triples cannot have the same normalized surviving
product. Tuples involving an anchor or repeated pair-label
contribute only O(h²); combining any of those down to zero
cannot remove a leading cubic number of products.

For each of the C(65,3)=43,680 triples of membership types with
repetition, let K be the signed-coalesced count above. Let d be
the sum over all orderings of the three type slots of the
product of their coordinate dimensions on axis1/2/3 (even
identical types still have distinct slots at this step). The
exact check is 3K≥d in every triple: 2,659 equalities, 41,021
strict. The type multiplicity denominators match on both sides.
Thus the leading cubic coefficient of this entire coordinate
model, even with arbitrary unequal sides and any proportions
of membership types, is at least one third of the actual
dimension product. No bound on genuinely recomposed masks,
unimodular bases, or on all algorithms follows. The checker
is complete.py, and its coefficient ledger is leading63.csv.

Whole fine-bank projections therefore do not supply a better
leading constant here. Keeping a single u/v coordinate rather
than the whole pair changes the support proof; half.py is only
a separate finite scout and must not be used as a general lemma.
