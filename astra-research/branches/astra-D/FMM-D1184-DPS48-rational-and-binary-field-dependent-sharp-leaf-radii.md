# D1184 — exact 24-versus-12 field dichotomy for the first continuous native-leaf mixing

Fix the D1046 integral 8×8/336 formula and its 48 native MM₂ subtotals.
Start from **any separated strain**: each native subtotal may use an
arbitrary exact seven-product decomposition over the base field.
A regular formal move is an exact ordered family over K[[u]] on
a fixed selected packet, keeping its exterior frozen. Measure its
size by the number of native leaves originally supplying a selected
product. A crossing changes a native subtotal or removes native
support (not merely reparametrizes products internal to a leaf).

Over characteristic zero **and** over characteristic two, the
minimum such size, allowing the separated starting strain to vary,
is **24 in a nonsplit field and 12 in a split field**, where split
means K has a root of z²−z+1. For example Q, R and F₂ have threshold
24; C and F₄ have threshold 12. The field-specific minimum is over
the allowed separated starting states, not a claim that every
starting state has a move at that size. The precise original D1046
strain has threshold 24 in every characteristic-zero field by D1174;
the split upper of size 12 uses a different, separated strain.
Nothing here decreases the product count or covers arbitrary
nonlocal discrete replacements.

## Uniform reduction of possible mixed derivatives

D1143's full-plane tangent codes over F₄ have no word of occupied
weight at most 11. The complete D1170 covering through weight 23
allows words only inside core16, and only in the following 16
triple-sector blocks. Write the sectors of A,B,C as
(ab), (b'c), (a'c'); then a'=a and c'=c. No condition b'=b is
imposed at this first-order stage. Directness of every other sector
at a given small support lifts from F₄ to characteristic zero.
The matching chart applies in characteristic two by field extension
from the actual F₄ coefficient table.

For nonsplit K, consider a putative subtotal deformation
supported on at most 23 leaves. After projecting a home A leg
outside its home plane, each fixed A sector (ab) can interact
only with C's output-row stripe a. Similarly a projected B sector
(b'c) can interact only with C's output-column stripe c. These
are two-dimensional subspaces of the 4-dimensional C plane.
D1180 checks all 192 such stripes directly against the physical
coefficient maps: under native MM₂ coordinates they are exactly
row or column physical stripes of non-K slope. The slope
coefficients of the Eisenstein generator are nonzero and odd
units, so the same holds after reduction to F₄ when K lacks it.

## The necessary stripe constraints do not depend on the strain

By [de Groote's uniqueness theorem](https://doi.org/10.1016/0304-3975(78)90045-2),
a seven-product native formula over K is a Strassen isotope.
The continuous physical gauges on the three two-dimensional
vertices are defined over K projectively. Alternatively one can
descend each gauge explicitly by observing that the displayed
Strassen terms supply three distinct K-rational rank-one lines on
each vertex, so the uniquely determined projectivity is over K.
Permuting the factor roles and transposing physical matrices just
interchanges the two following stripe tests. A non-K slope stays
non-K under such projectivities.

In canonical Strassen, take its seven opposite dyads in B⊗C
for the A-outside test, and project C through contraction by a
row functional (1,t). One displayed 5×5 minor of the resulting
7×8 matrix equals t(t+1)^3. For the B-outside test project C
by a corresponding column functional; a displayed 5-minor is
−t(t−1)^2 (D1177, including explicit selected rows/columns).
They are nonzero at every non-K slope, including in char2.
The kernel of the quotient restriction on the seven-dimensional
opposite-pair span has dimension at most two.

It has dimension exactly two. Indeed the native MM₂ subtotal's
opposite slice span already has a two-dimensional intersection
with that stripe, independent of any chosen algorithm. In an
aligned eigensector chart with matching coefficients w_abc,
the row-a intersection is spanned by the two slices

    sum_c w_abc (B_bc ⊗ C_ac), one for each b,

and similarly for fixed output column c in A⊗C. These slices
lie in the opposite-pair span of every exact decomposition, and
are independent by their unique sector coordinates and nonzero
weights. They therefore give the requested intersection exactly,
with no dependence on the strain. D1180 checks all 48 exact
native sector subtotals, and checks their eight nonzero weights
are 2-adic units.

Apply these **fixed intrinsic** row/column stripe constraints to
the full-plane derivative code. D1179 verifies that on the
entire core-supported F₄ kernel (16 sectors times four
dimensions), the A/B outside-quotient conditions already have
full column rank 64. There is no need to test C's constraint in
this proof. The intrinsic matched slice subspaces have explicit
unit pivots, so their annihilators commute with reduction.
Combining them with the zero-sum tangent equations cuts out no
nonzero vector on any support of size at most 23 over F₄.
Therefore the same exact combined equations have no nonzero
vector over characteristic zero either. This uses a full-rank
transfer, not inferring exact support of a dependency merely
from mod-2 support.

## Why this excludes arbitrary regular formal departures

If an exact selected path first produces an outside-native
factor coefficient at order n, every coefficient below n was
inside its own native plane. The order-n change per subtotal
is its ordinary derivative in the first outside coordinates
plus an arbitrary native three-factor component from lower-order
coefficients. In particular it lies in the same full-plane
tangent space. Projecting one factor leg outside its plane kills
all native components and gives the same necessary opposite-dyad
constraints at the initial displayed state. Independence of the
unchanged opposite dyads ensures a nonzero outside coordinate
would give a nonzero projected subtotal. The preceding rank
certificate makes this impossible. The split-field ≤11 case
uses the stronger full-plane directness with no stripe
constraints. If all factor series stay inside their home
planes, the native opposite pair spans are direct by D1121, so
the native subtotals themselves stay fixed. This argument makes
no positive-characteristic smoothness assumption.

## Matching arcs, including the characteristic-two cases

D1173 gives the 24-leaf arc from the unaltered strain with integer
cleared coefficients, denominator t²−t+1 in each of A and B, and
all three rational clearing scales exactly one. Reduce that
explicit proof to F₂: the denominator is a unit at the origin,
all initial products remain nonzero by the integral tape witness,
and D1181 finds outside tangent rank-eight witnesses on each
of the 24 leaves, in the specified residue field.

D1158 gives the 12-leaf arc over the characteristic-zero split
field. For its F₄ version one must first use **primitive**
specialization, not simply substitute 2u for its parameter.
For each factor function remove the maximum common 2-adic
powers of its numerator and denominator separately, then
reduce their primitive polynomials. For every complete atom the
three resulting valuation differences sum to zero. At the
parameter origin similarly remove the leading parameter powers
of numerator and denominator; those valuation differences again
sum to zero per term. Thus neither normalization changes any
complete atom. All normalized starts match the designated
native pure terms, including the product of their scale ratios.
D1183 checks all 4,096 full cleared coefficient-polynomial
identities over F₄, maximum denominator degree 22, and 20
moving factor lines (one or more in each of the 12 leaves).
The pure native terms are realized by the same matched-coordinate
Strassen rebase from D1158, whose physical matrices are
unimodular already over the integers and whose native weights
are residue units. These constructions extend to any base
field with the indicated characteristic and splitting behavior.

## Receipt pins

* Threshold-23 covering `D1170-all-supports-up-to23.log`:
  `20d8c1f75fe3a2c82fe91d9aedde02f610b8a7e68a968ddc5eec09efa2942f81`.
* Stripe rank `verify-D1177-Strassen-pair-stripe-nonrational-quotients.json`:
  `fcc3ae71b37911ecb1315c787cf53c2e3de80c0725c41dd75f52baed935180c4`.
* Stripe lifts `verify-D1180-DPS48-all-native-nonrational-stripes.json`:
  `453d1170334bd13d1a1d79f8b7cea8290d95554648d263bfac85190a306ab058`.
* Intrinsic F₄ constraints `verify-D1179-DPS48-intrinsic-stripe-compatibility-F4.json`:
  `60cd381f96f3a628bf460270f600e11787e487cc4458d8335b43cc3ae4264561`.
* Exact F₄ split arc `verify-D1183-DPS48-exact-split-12-product-arc-F4.json`:
  `e806915f62efc28a258f56c749ee953dcf38f658c90caec781f6686ab6d3bfc3`.
