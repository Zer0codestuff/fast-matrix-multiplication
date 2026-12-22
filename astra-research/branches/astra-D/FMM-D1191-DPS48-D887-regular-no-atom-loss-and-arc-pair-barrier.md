# D1191 — regular D887 channel specializations cannot lose a product

For the specific independent-vertex five-parameter DPS48 chart
D887, all 48 scalar products have nonzero factors at **every**
regular point over characteristic zero. The same holds for
arbitrary finite-dimensional unital local coefficient-algebra
evaluations in the D1054 construction with all denominators units:
the 48 block products remain faithful on the inner inputs/output.
This excludes direct term disappearance by a regular specialization
of this entire family, not a smaller replacement, nor an extension
through its forbidden denominator divisors.

The local chart has exactly the displayed polynomial channel blocks
L_(a,h) of shape 4×r_h and R_(a,h) of shape r_h×4, with r_h equal to
one or two. Both sides share the fixed scalar times the local
denominator d_a. For **284 of 288** local blocks, a single maximal
minor divides d_a^8 over Q[u,v]; its displayed quotient ensures
the minor becomes a unit when d_a is inverted. For the other four
middle-vertex L blocks, exact univariate Bézout coefficients show
d_a^8 is a polynomial linear combination of the maximal minors.
The proof verifier uses only exact arithmetic and re-expands those
four combinations, not a numerical rank screen or a bare
pointwise Gröbner claim.

Multiplying each selected square minor's adjugate by the
appropriate coordinate projection gives a partial left inverse
whose composition with L is that determinant times I.
The Bézout combination (or the unit minor alone) then gives
an actual one-sided left inverse over Q[u,v,1/d_a].
The transposed proof applies to right inverses for R. Dividing
the channel matrices by the local scalar and d_a only changes
these inverses by units. The certificate therefore holds at
singular/nonreduced local parameter algebras as well, provided
these precise denominators remain invertible.

Under D1054, each physical leg of a block atom at adjacent
vertices factors as a full split-injective channel matrix, then
a diagonal copy of the proposed nonzero inner matrix (one copy
per channel), then a split-surjective channel matrix. Apply the
one-sided inverses from their respective vertices. They recover
the diagonal inner matrix, so no nonzero inner factor can have
been lost. This argument never commutes coefficient-algebra
elements across vertices. For matrices over a field it also
certifies the precise rank r_h in the scalar case. It does not
estimate the minimum number of products for a tensor represented
by some other parameter family.

Complete exact minor/Bézout receipt:
`verify-D1191-DPS48-D887-regular-channel-inverses.json`
SHA256 `64309f783e898e1fa41e1622b07babd33a002afbebd2c6969e4ffad9088115e1`.

The related D1187 check on the specific Q(t) 24-leaf D1173 arc
goes further in one restricted direction: primitive opposite
dyad lists of all 336 displayed terms are independent for every
finite rational t. Modulo 2 the finite residues t=0,1 have
full rank in all three modes. For the remaining rational
parameters use tau=1/t, which reduces to zero. A single exact
column balance (subtract the exact leading coefficient
dependencies and divide those columns by tau) finds full rank
modulo 2 there, with steps 298→336, 320→336, 320→336.
Everything before the division has unit denominators at 2; since
tau is nonzero for the original finite t, this preserves
independence. Thus no one-axis absorption anywhere along that
arc, but the result permits general nonlinear refactors.
The matrix balancing receipt is SHA256
`f7864ae120921e905323926cb2e8381d6f346b9c0f30848db75bb0027e0317ad`.
