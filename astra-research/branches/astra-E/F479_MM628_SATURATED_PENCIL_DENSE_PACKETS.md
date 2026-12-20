# Intrinsic constant-support restriction on every saturated rank-68 chart

A short consequence of F471, still conditional on l=6 and H=26, over characteristic zero. It does not impose any genericity on the lower-dimensional packet itself.

By F471 there is a subset S of at least five original slots whose first-column evaluation poles have projective span at most a plane at generic t. Indeed choose such a component over the algebraic closure of Q(t); at its generic pivot the vanishing group vectors have linear span at most three, and the rank-drop inequality says there are at least five slots. Hence one can choose **five fixed term labels**, independent of t, with rank over Q(t) at most three for the 6×5 left pencil A_0+t A_1. No choice of a moving pivot is used in the next assertion.

For those five full left matrices write
  s = dim(span of their physical row covectors across both columns),
  d = dim(span of the five full left matrices).
These are the horizontal and vertical coefficient-block flattening ranks respectively, computed from the concatenations [A_0 A_1] and [A_0;A_1]. Let r≤3 be the pencil's normal rank. Remove the common constant left and right kernels of the pencil by independent constant transformations. Its dimensions are then s×d; its Kronecker decomposition has s−r left minimal indices and d−r right minimal indices, none zero. The normal rank is the sum of all minimal indices and of the regular-part size, so
  (s−r)+(d−r)≤r, or s+d≤3r≤9.
Equivalently either the packet's five full left factors have a constant dependence, or its entire physical two-column row span is ≤4. If its row span is full (s=6), its full left span is at most three-dimensional. This is a fixed-subspace restriction over the original coefficient field, not just incidence after projecting onto a moving first column.

This excludes any chart where for every five distinct physical slots the two coefficient-block flattening ranks sum to at least ten, even if some individual left evaluation rays coincide after projection. This is not a classification of the remaining lower-span packets or a global 69 proof.

Pencil reference: De Terán–Dopico, normal rank and minimal indices, https://epubs.siam.org/doi/abs/10.1137/060662538. The implication can also be checked block-by-block on Kronecker form.
