# Additional necessary balance in the osculating rank-two output case

Conditional continuation of F410, over characteristic zero (with the
numerical scalar prerequisite used over Q). Call two active pole
hyperplanes different colors if their generic images on the
Grassmannian curve V(a) differ. Every projective line in the left
evaluation vectors containing a bichromatic pair is balanced:
  Σ_(G on line) S_G(t) ⊗ λ_G(t) = 0 .
This is an output-and-right-input tensor identity, not merely a
particular scalar comparison.

## Proof at a generic codimension-two base flat
Fix generic t and a line with distinct colors. At a generic point of
the corresponding dual codimension-two intersection, take a transverse
2-plane; only the pole hyperplanes belonging to this line pass through
its origin. The rational map to the image curve contracts each pole
line, with two distinct values. Resolve this map locally by point
blowups; equivalently take a resolution of the indeterminacy of the
rational map on the transverse plane. At the generic point of any
exceptional divisor above the tangent of an *active* pole on the first
blowup, that pole has strictly greater valuation than the other active
linear forms through the origin. This is because all other linear
forms have their strict-transform tangent at other points on the
first exceptional line. Consequently the highest-order pole residue
comes from one unique active λ. A nonconstant map from such an
exceptional divisor to the image curve would force every image plane
to contain that fixed residue direction, impossible by F410.
Thus all exceptional divisors over each active tangent are contracted.

If the first exceptional line itself mapped to a constant point,
choose an active pole with generic image different from that constant
(at least one exists by the bichromatic hypothesis). The exceptional
chain from the first line to the strict transform of this pole would
have to contain a nonconstant exceptional component: adjacent
contracted components of a resolved morphism have the same value at
their common point. All these components beyond the first are over
the active tangent, contradiction. Thus the first exceptional line
has nonconstant map.

At a generic directional coordinate b on the first exceptional line,
the leading moment coefficient is
  H_L(b) = Σ_(G on line) S_G(t) ⊗ λ_G(t)^2/(b·λ_G(t)).
Its image is contained in the associated osculating plane (whether or
not the leading coefficient vanishes at some directions). The image
of H_L(b) contracted with b is the constant tensor
Σ_(G on line) S_G(t)⊗λ_G(t). Since the planes vary dominantly and have no
common line, this constant tensor is zero. Every operation depends only
on the generic algebraic t; for a fixed subset of group labels the
identity therefore holds identically in t by clearing denominators.

## Rank 68 is impossible also for rank-two left pivot factors

Choose any active group i. Its original left pencils are either all
constant projective rank-one factors with a common constant row u,
or rank-two pencils proportional via constant scalars. In the first
case restrict both left matrix columns to u^⊥. In the second case
write the common pencil λ_i(t)=u+t v with u,v independent, and
restrict the *first* left matrix column to X₀=u^⊥ and the *second*
to X₁=v^⊥. The original terms of i vanish identically in either
case; this is a linear restriction of the original tensor (it need
not be a standard smaller matrix multiplication when X₀≠X₁).
The two diagonal contracted slots of the restricted target are still
individually injective on their corresponding 5×8 coordinates.

Distinct bichromatic lines through i intersect only at i. After
this restriction their original term groups are disjoint, and the
restricted contribution for each is the restriction of I₂⊗S_L by
line balance before removing i. The left coefficient support of S_L
is a fixed subspace contained in each generic 2D span
U_L(t)=span(λ_i(t),λ_j(t)); this follows by evaluating the first
diagonal slice with left contracted direction (1,t), since the
off-diagonal slice is zero. If this fixed support has dimension ≤1,
each column restriction preserves that upper. If it has dimension 2,
it equals U_L(t) generically. For a rank-two pivot it then contains
both u,v, so restriction to u^⊥ or v^⊥ takes its support to ≤1. For
a rank-one pivot it contains u, also giving ≤1 after both restrictions.

Each of the two left contracted columns of the restricted group now
has at most one left linear form. The right-input flattening of the
group therefore has rank r₀+r₁, the sum of ranks of its two restricted
diagonal maps: the two right input rows have disjoint domains, and
their images are paired with left linear forms on the two disjoint
left input columns. A zero left map simply contributes rank zero.
The number of original nonpivot terms in this restricted group is at
least r₀+r₁.

Every remaining active group is of the same color as i; otherwise
its line through i would have been included. At generic t the
residue outputs of these groups lie in a 2-plane. Choose one or two
residue output polynomials (at fixed generic right inputs) spanning
their actual aggregate output space within that plane. Their degrees
are at most two, so project by the fixed span U of their coefficient
vectors, dim U≤6. All remainder residues, and all originally inactive
residues, now vanish identically. For each such group separately the
F350 coefficient argument applies to the *unrestricted* projected
output: a rank-two pencil group contributes zero, and each balanced
rank-one group contributes identical diagonal maps with at most one
left coefficient direction. Perform the two column restrictions
afterwards. Each still costs at least the sum of the two restricted
diagonal-map ranks, by precisely the same flattening argument.
Projection does not hurt the already-established support assertions
for the bichromatic line groups.

The two diagonal maps of the full restricted projected target each
have rank at least 5·8−6=34 because their outputs before quotient were
individually injective. For each fixed contracted slot, rank of the
sum is at most the sum of the group ranks. Hence the number of terms
**outside** group i is at least 34+34=68. Group i contained at least
one original term, giving R≥69.

Combining F350/F377, F410, and this result: any hypothetical rational
rank-68 6×2×8 decomposition must have generic output moment rank
at least 3. In the F350 normal-chart inequality it implies
d·dim W₀−rank H≥3, equivalently in the ρ=l=5 branch rank H ≤22.
It does not by itself rule out rank 68 globally.
