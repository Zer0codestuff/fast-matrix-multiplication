# Exact three-bank geometry of the stock 153-product six-square

This is ordinary split bilinear matrix multiplication over Q/Z.
The six-square upper bound remains 153. For comparison see the
[Moosbauer–Poole 153 product certificate in the Lille collection](https://fmm.univ-lille.fr/6x6x6.html)
and the [Leaps in Bounds exact certificate](https://leapsinbounds.org/constants/matmul-rank-6-6-6/).
This report makes no total rank lower bound or historical novelty
claim. All research and artifacts are confined to the Mac.

## Tangent and deformation bounds

Normalize one nonzero entry in each second and third gate factor;
weight is absorbed into the first factor. The parameter space
for the 153 labeled gates then has dimension 153(36+35+35)
=16,218. The Jacobian of the 46,656 Brent coefficients has
exact rank 16,059 at the stock source. Sparse row and column
operations reduce its integer-rational coefficient matrix modulo
primes; nonzero minors give lower bounds over Q. Rational
reconstruction plus literal exact derivative verification gives
159 independent kernel vectors, hence equality without assuming
that an arbitrary modular kernel vector lifts. The same proof
with one bank fixed gives dimension 53 in every cyclic orientation.
It contains 51 known infinitesimal gauge directions (35 physical
and 16 from common-ray refactorizations), plus two further
directions in each orientation. The full stock kernel has
105 physical and 48 common-ray gauge dimensions (153) plus six.

Two other pinned, independently exact 153-product sources have
higher tangent dimensions 196 and 195 (verified over Q by the
same proof scheme). In three cyclic fixed-bank orientations
their dimensions are (64,68,64) and (69,59,67), respectively.
These are different rational solution-space profiles, not
evidence of rank 152 by themselves. A 29-witness modular scout
also observed dimensions 158,159,179,181,185,186,187,189,191,
195 and 196. Only runs with a matching rational kernel
certificate establish equality over Q.

## Stock singularity and quadratic obstruction

The six actual rational curves change pairwise disjoint sets of
labels. They are recovered from exact formal linear solves and
guessed common denominators, but then verified by clearing those
denominators and checking *every polynomial coefficient*.
For the three orientations the affected five-term and six-term
sets are:

    [4,7,82,110,115]          [1,10,79,106,113,118]
    [5,8,83,108,116]          [2,11,80,107,111,119]
    [3,6,81,109,114]          [0,9,78,105,112,117]

Since each changes its own packet identity and the 33 labels are
all distinct, they combine independently as a six-parameter
exact chart. A second replay directly multiplies all rational
polynomial factors in each packet and compares against its
old tensor times the common denominator cubed. It also checks
one simultaneous six-parameter point on all 46,656 Brent
coefficients. The isolated compressed packets have shapes
4×4×3 and 5×5×3 in their active orientation, and exact ranks 5
and 6: the [1,1,1] reference slice is invertible and a normalized
commutator has rank 2, forcing rank at least square dimension+1.

The complete second-order obstruction modulo the Jacobian image
has **12 independent quadrics** on the 54 nonphysical tangent
directions (48 common-ray gauge and six curve directions).
For each nonzero quadratic coordinate monomial we verify a
rational vector equality D=Jx+R in the full ambient tensor.
The residuals R span a 12-dimensional rational space; modular
rank directly in the quotient by the Jacobian image is also 12,
certifying that no further rational cancellation is hidden.
There are 118 nonzero preprojection polynomial coefficients,
of which 15 survive in this quotient. Physical-orbit
directions have no mixed obstruction with any tangent direction:
differentiate equivariance of the target identity by a physical
isotopy and any first-order solution.

The saved equation ledger uses zero-based coordinates indexed
by its own semantic gauge/curve basis. Three linear coordinates
can be replaced by x0+x51, x16-x53, and x32-x49 respectively.
The 12 quadrics then become the six disjoint two-arm stars:

    46--{0,23}; 44--{2,21}; 28--{5,34};
    30--{7,32}; 12--{18,37}; 14--{16,39}.

Each star requires that its center vanish or that both leaves
vanish. Therefore the exact tangent cone is contained in the
union of 64 coordinate subspaces determined by those choices,
with maximal dimension 159-6=153. To see the dimension bound
formally, eliminate 16,059 dependent coordinates with the
implicit function theorem for the independent Jacobian rows.
The initial forms of the remaining equations contain precisely
these *necessary* quadratic classes; their common zero set
has dimension at most 153. The stock point is therefore
singular (tangent dimension 159, local dimension at most 153).
No assertion is made that every one of the 64 spaces integrates
or that these equations generate the whole tangent-cone ideal.

## Global exclusions within the six-curve chart

In each paired orientation, the 120 unmodified dyads are independent.
Modulo them, the six polynomial dyad envelopes form a direct sum of
dimensions 6,7,7,10,6,7 in one orientation, and the same numbers
permuted in the others. Over Q[t], maximal minors of the
individual envelope coordinate maps all have a nonzero selected
determinant whose only roots are the chart's stated poles.
Thus all 153 paired dyads remain independent over every
characteristic-zero field throughout the six-parameter regular
chart, not just at sampled rational points. This rules out
pair-span compression there, not a more general alteration
of the native factors or arbitrary reductions of the whole tensor.
An independent projective test evaluated 1,359 cross-patch
pair-and-mode combinations. 1,098 were excluded by linear spans,
and the remaining 261 reduce to exact univariate equations;
there is no literal two-factor merger in these cases. Finite
poles and the point at infinity were also evaluated by exact
Laurent constant extraction. All 12 endpoint constructions
still require 154 as evaluated, not 152.

## Direct alternate searches

The higher-nullity fixed- and three-bank tangent families supplied
235 sampled directions; 178 led to exact globally verified
rational curves. Individual rational samples did not lower 153.
An independent exact ledger checks 49 distinct coefficient files,
17 integral, with all 2,286,144 Brent equations verified.
Separate affine tests on both alternate seeds solve every
possible rational root of a nonzero selected determinant minor
per trial, along with literal ray collisions, and still do not
reduce the bound.

A different route holds one factor bank fixed and changes a
second along an affine tangent direction, leaving every encoder
in the third bank free. At each rational singular dictionary
root, an exact linear span test asks whether the shortened
dictionary spans the target even when no generic pencil
integrates. The procedure can also complete residual slices:
the rank of the residual projection onto the paired-dictionary
quotient is an exact lower bound on additional products if all
retained calls stay, but it does not prevent deleting more
retained calls simultaneously. The detailed exact ledger tracks
which retention depths were reached and whether a further repair
exists. Mod-p-only targeted screens are proposal/rejection
heuristics and are not asserted as all-Q obstructions.

All paths, sources, exact arithmetic code, and replay checksums
are recorded in the accompanying local manifest.
