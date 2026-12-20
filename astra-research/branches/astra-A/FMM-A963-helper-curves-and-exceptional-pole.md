# A963: exact helper-moving curves, their poles, and a kernel obstruction

A951 finds 29 width-five local integer/rational seeds obtained from
exact affine motions that change actual helper terms. Each seed
replayed the full 7×7×9 tensor. A952 checks all rational pair-coincidence
and zero-factor parameters of 124 exact sampled affine lines, finding
no length-18 local scheme. A955 composes a bounded set of these affine
motions; it is an exploratory search, not an obstruction.

A954 integrates eight selected non-affine jets through degree seven
and proves each fitted rational curve identically by degree-bounded
evaluation on rational points. Seven are, after projective gauges,
two-product matrix rebases with a shared W line. The one in
[55,113,162,172,180] genuinely changes eight atoms. Thus the results
are not eight distinct nonlinear mechanisms. A960 separately verifies
transverse helper motions after regular specialization.

A956 and A957 examine the eight original curves. They enumerate
one- and two-factor coincidence/vanishing parameters, rank-drop
points of groups whose common factor persists identically, rational
poles and infinity. No resulting exact presentation has ≤18 terms.
For the exceptional packet the finite pole and infinity reevaluate
as exact Laurent constants with 21 total terms after direct
group simplification. The singular part at infinity has eight
displayed products and intrinsic dimensions 4×5×5.

## Exceptional singular constant at infinity has rank >= 7

A959 independently obtains its four-parameter matrix space M(x).
Its determinant is identically zero but one 4×4 minor is nonzero.
The primitive right kernel vector over Q(x) has entries

  (−x0*x2 + x1*x3, 0, 0, −x0*x2, x0*x1).

Its coefficient span has dimension 3; its quadratic coordinate
forms depend essentially on all four variables. For instance a
constant directional derivative annihilating the last two entries
forces its x0,x1,x2 coefficients zero, and the first then forces the
remaining x3 coefficient zero.

Rank 5 would give M=A diag(ell_i) B^t with both A,B square
invertible, hence a generic invertible slice, a contradiction.
For rank 6 the two 5×6 factors have full row rank. Let a be a
nonzero generator of ker A. Generically, the image of the right
matrix kernel under B^t is the line of diag(ell_i)^(-1) a.
Group the six ell_i by proportionality, absorbing scale factors.
The nonzero vectors of a within the groups have disjoint support
and are independent. Distinct inverse linear forms are linearly
independent, as seen by clearing poles and specializing to each
hyperplane generically. Therefore there are exactly three active
linear forms, because the right matrix kernel span is 3.
Multiplying by their product yields a primitive polynomial right
kernel whose entries depend on at most those three linear forms:
the three pairwise products have gcd one, and independence of the
disjoint group vectors and injectivity of B^t preserve primitivity.
Primitive kernel polynomial vectors on the same line differ only
by a scalar. This contradicts the required four essential
variables found above. Thus rank is at least 7.

This excludes compressing the infinity singular block to five
terms while leaving its thirteen regular products untouched.
It does not exclude using those regular terms jointly with the
singular part, or rank 18 before or after a different deformation.
