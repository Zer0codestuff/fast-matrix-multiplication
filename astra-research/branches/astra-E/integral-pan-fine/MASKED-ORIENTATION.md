# Local rigidity after forgetting all repeated edges

On a macro triangle, keep only the tensor coefficients for which the
three factor coordinates use all three distinct *undirected* edges.
The edge direction, fine 2×2 entry, and ordered assignment to tensor
legs are otherwise arbitrary. The native oriented Pan tape has eight
clockwise and eight counterclockwise terms. Its 3,072 retained
coefficients are verified by masked_triangle.py exactly. The six
forward cycles each realize the full fine MM₂ tensor (48 unit
coefficients total) and every other retained coefficient vanishes.

Fix one orientation, one leg, and the undirected edge in that leg.
On the other two legs use the two remaining undirected edges in the
chosen orientation, in either order. The resulting 8 masked dyad
columns of the eight native terms are independent over Q, for all 18
choices. The replay is exact and records all ranks. This is stronger
than checking the unconstrained pairspan: the degrees of freedom
discarded from the objective are not silently included in the rank.

Consequently any first-order off-orientation factor coordinates must
vanish. A retained coefficient with exactly one opposite-arrow
factor coordinate can get a linear contribution only from the eight
terms on the majority side, varying the minority leg. The masked
dyad computation forces every such variable to vanish. Moreover
this is a local component obstruction, even without any smoothness
claim: write these mixed-arrow equations as M(x,y)y, where y is all
off-orientation coordinates and x the allowed coordinates. Their
Jacobian in y has full column rank at the native point by the
preceding computation. Select a square minor. On its nonvanishing
open the corresponding equations force y=0 identically. Hence
every irreducible component through the native point lies in the
closed orientation-separated subspace. The within-orientation
gauge-fixed tangent dimension is 39 for each eight-term sector
(272 variables, rank233 over Q, mask_tangent.py); no inference of
smoothness or integrability is made from that count.

Even with entirely arbitrary repeated-edge coefficients, an
orientation-separated tape cannot lose an atom. If a sector used
at most seven, the three allowed same-orientation cyclic blocks,
each a rank-7 copy of MM₂, would all have seven active
terms, using every atom in every factor-arc slot. Thus at any
forbidden reverse permutation, all seven factors on each
leg would be nonzero and span dimension 4 (each slot lies in
some required cyclic block). The seven pair dyads on any two
legs span at least four: contract one leg by a generic covector
nonzero on all its factors. So the kernel on seven coefficients
has dimension at most three. A rank-four collection on the last
leg cannot lie in that kernel, contradicting the zero block.
This implication is valid over an infinite field, and over
finite fields via extension whenever the fine lower is known.

This kills a finite affine path to 15 starting at the native
masked stencil, even if all repeated-edge coefficients are allowed
to change independently. It does NOT prove that every completion
of the retained tensor needs 16 atoms, nor exclude isolated
coupled completions, poles, or other physical projections.
