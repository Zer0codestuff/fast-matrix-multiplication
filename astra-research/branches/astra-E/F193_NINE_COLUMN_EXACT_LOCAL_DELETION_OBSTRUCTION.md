# F193: exact tangent dimensions and direct deletion obstruction for one rank-63 witness

This is about the pinned integer-source tensor decomposition
`Z/3x3x9_m63_Z.json`. It is not a general rank lower bound for
`<3,3,9>`; there may be other, lower-rank decompositions.

The 63-term coefficient archive has 3,969 factor coordinates and its
tensor has 6,561 coefficients. The coefficient-wise first derivative
[
J(\delta)=\sum_j(\delta A_j\otimes B_j\otimes C_j+
 A_j\otimes\delta B_j\otimes C_j+A_j\otimes B_j\otimes\delta C_j)
]
has rank 3,683 modulo 65,521, and every one of the 286 independently
supported modular kernel vectors lifts to an exact rational vector.
All 872,707 touched coefficient rows were replayed with rational
arithmetic. Independence over Q follows from independence at the
prime, since the lifted denominators are prime-coprime.
Thus over Q the tangent dimension is exactly 286.

The standard global `GL_3 × GL_3 × GL_9` isotropy and 126 local product
rescalings generate a space of dimension 222. The three scalar global
directions are already in the term rescalings: on the first, second
and third spaces they are respectively the sums of term A-rescalings,
B-minus-A-rescalings, and negative B-rescalings. These give three
independent relations among 225 listed vectors. In the first anchored
leg are 27 projective pairs and nine singletons; the other two legs
have no projective pairs. Each pair allows two elementary off-diagonal
mixes preserving the common first factor, so there are at most 54
additional independent directions. The extended list has modular
rank 276 at 251 and 65,521, attaining this upper bound. Hence there
are exactly **ten extra first-order directions** beyond these gauges.
Nothing asserts all ten integrate to exact deformations.

For every term i, project the complete rational kernel basis into its
three factor coordinate blocks. None of the 63 projections contains
`(-A_i, 0, 0)`. The other two choices are equivalent by adding the
term's internal rescaling kernels. Consequently no direct move can
delete one term and replace at most one factor in every other term,
even if the choice of edited factor is independent for all 62 terms.
Indeed the straight interpolation from the old to any purported new
decomposition is termwise affine in tensor coefficient space (one
varying leg per term); if both endpoints give the same tensor,
the interpolation is exact throughout, and its derivative is exactly
a tangent vector with the prohibited projection. The projection
exclusion is stronger than searching any finite menu of masks.

The exact proof uses F193_nine_column_exact_tangent_lift.py,
F193-3x3x9-3x3x9_m63_Z-EXACT-TANGENT-LIFT.json and the modular gauge
witnesses in F190/F192. The complete raw dyad maps are also rank 63
on each leg. These are local facts about this decomposition only.
