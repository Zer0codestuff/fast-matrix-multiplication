# Roots of unity change the exact optimum at fixed coordinate symmetries

Keep the three independent regular affine actions on the three indices
from [the three-index theorem](three-index.md). Let the affine group on
each index be AGL(1,ℓ), where ℓ is an **odd prime**. Set s=ℓ−1 and
n=ℓs. Let K have characteristic other than ℓ, and suppose K does
**not** contain a primitive ℓth root of unity. If R is ordinary rank
of square s×s multiplication over an algebraic closure of K, the
symmetry-constrained rank over K is at least

    3 ℓ² s³ + (ℓ³−3ℓ²) R.                                               (1)

Over the algebraic closure its exact value is
s³ R + (ℓ³−s³)s³. The difference between (1) and that value is
(3ℓ−1)(s³−R)>0. To check strictness use the elementary 2×2
Strassen algorithm on each 2×2×2 tile of the even size s.

For ℓ=3 the same fixed group action therefore has a complete answer:
**216 products over Q, R and F2, and 208 over C and F4**. More
generally the finite optimum at the six-coordinate S3 action is
216 in characteristic three and over other fields with no
nontrivial cube root; it is 208 wherever the primitive cube root
exists. The characteristic-three proof uses the normal-Sylow
argument, not the proof below. This is a finite **symmetry-constrained**
rank gap across field extensions, with no assertion about ordinary
unrestricted rank, or about any algebraic-closure notion of border
rank over a nonsplitting base field.

## Why the stabilizer forces actual trivial weights

Let A=(C_ℓ)^3 be the three normal additive subgroups. Each stabilizer
H of a projective simple term over K fixes each of its factor lines
over K. Its scalar on such a line is an ℓth root of unity in K, so
the scalar must equal 1. Extension to the algebraic closure does
not change which permutations fix the projective line: proportional
nonzero K-vectors have proportionality scalar in K. Thus in the
character group Γ=(F_ℓ)^3, all actual weights in each factor lie in
D=ann(H) itself, not just an affine translate of it. The orbit has
|D| distinct lines.

In the notation of [the three-index theorem](three-index.md), an active
triangle (x,y,z) therefore satisfies

    (x,−y,0), (0,y,−z), (−x,0,z) ∈ D.

Assign a weight ℓ²/s² to each triangle with exactly two nonzero
characters, and weight (ℓ³−3ℓ²)/s³ to each triangle with three
nonzero characters. All other triangles have weight zero. These
are just nonnegative charges in a counting proof, not tensor
coefficients.

Every orbit's active triangles have total charge at most |D|:

* If dim D≤1 it supports neither kind of charged triangle, since the
  three required edge weights span dimension two whenever at least
  two vertex characters are nonzero.
* If D is a coordinate plane, its only charged triangles have two
  nonzero characters and there are s² of them. Their total charge
  is ℓ²=|D|.
* Another plane can cover a triangle with three nonzero characters
  only if its normal has all three entries nonzero. Its allowable
  triangles then satisfy one common scaled value for x,y,z; exactly
  s such triples are nonzero. Their charge is no more than ℓ²
  since ℓ−3≤s². Such a plane cannot contain a triangle with exactly
  two nonzero characters: the two necessary coordinates would
  already span their coordinate plane.
* For D=Γ, the total charge is 3ℓ²+(ℓ³−3ℓ²)=ℓ³=|D|.

In a fixed charged triangle with two nonzero characters, the remaining
trivial character retains a full cyclic regular permutation of its
s-dimensional multiplicity coordinates. Its projected formal
support therefore needs s³ products. With three nonzero characters
it needs at least R. Across the 3s² triangles of the first kind
and the s³ of the second, the total charge requirement is (1).
The bound counts terms over K even though the projections are
taken after scalar extension.

## Replay

The standard-library program `nonsplit_test.py` enumerates **every**
subspace in (F_ℓ)^3 for ℓ=3,5,7,11,13 and all character triangles. It
checks every rational charge against orbit length, independently of
the plane taxonomy. For ℓ=3 it reproduces the exact lower bound 216;
`three_index_test.py` separately verifies the 208-term F4 formula.
