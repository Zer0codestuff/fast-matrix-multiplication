# Exact three-index additivity under independent abelian symmetries

Use the trace form for ordinary matrix multiplication with three vertex
spaces X,Y,Z (row, inner, column). Let three finite abelian groups
A_X,A_Y,A_Z act **independently** on them, with the dual action at the
other occurrence of each vertex. Their product acts on the three input
spaces. The field is a splitting field for these actions and its
characteristic does not divide the orders of the groups. Write a_x for
the dimension of character x on X, and b_y,c_z for the other two
character multiplicities.

Among formulas whose projective set of simple terms is preserved by
A_X×A_Y×A_Z, the minimum exact rank is

    Σ_(x,y,z) R(a_x,b_y,c_z),                                            (1)

summing over nonempty characters. Scalar weights need not be permuted.
This is **not** unrestricted direct-sum additivity; the three
independent actions on the projective term set are essential.
For symmetry-preserving border families, (1) holds with border ranks.
The actions need not be permutations in the starting coordinate bases.

## Why an orbit cannot cover more triangles than its length

Use additive notation for character groups and put
Γ=Γ_X×Γ_Y×Γ_Z, the full character group. A trace triangle of characters
(x,y,z) projects the three factors to weights
(x,−y,0), (0,y,−z), (−x,0,z), respectively. The projected target is the
ordinary trace tensor of sizes a_x,b_y,c_z.

Take one orbit O of projective simple terms with stabilizer H in
A=A_X×A_Y×A_Z. Write D=ann(H)⊆Γ; |D|=[A:H]=|O|. The stabilizer fixes
each of the three factor lines separately, so each factor draws weights
from a single coset of D. Consequently if (x,y,z) and (x′,y′,z′) are two
triangles on which this orbit has all three factors nonzero, their
difference (u,v,w) satisfies

    (u,−v,0), (0,v,−w), (−u,0,w) ∈ D.

Let Q=Γ/D and Q_X,Q_Y,Q_Z be the images of the three coordinate
subgroups. The displayed condition means that u,v,w have the same
image in J=Q_X∩Q_Y∩Q_Z. Let κ_i be the sizes of the three map kernels.
The number of possible difference triples is (∏κ_i)|J|. On the other
hand

    |D| = (∏κ_i) |Q_X||Q_Y||Q_Z| / |Q_X+Q_Y+Q_Z|
        ≥ (∏κ_i)|J|².

The inequality follows by adding the subgroups one at a time: both
intersections have size at least |J|. Thus there are at most |O|
active triangles for this orbit (translate by any one active triangle).
The proof uses orders of finite groups, not division by two in their
character groups.

In a fixed triangle every group element just rescales the three
projected factors. Therefore the whole orbit contributes at most one
simple term, regardless of its original weights. This gives
R(a_x,b_y,c_z) at most the number of active orbits for this triangle.
Sum these inequalities and charge at most |O| to every orbit. For
the upper bound, compute each character-sector product separately.
Every term then lies in a fixed projective line under the three
abelian actions.

For border rank take the fixed projections on the finitely many
triangles. For a budget r, the weighted cost inequality is a finite
union of intersections of their closed border-rank sublevels. This
proves the border lower bound, even if individual terms do not have
limits. The sum of independent optimal degenerations yields the
upper bound in the same model.

### Retain the stabilizer after projection

If the three A groups are normal in larger vertex groups G_i, then
the projective formal support in one triangle, including allowed
zero scalar weights, is invariant under the product of its three
character stabilizers in G_i. Indeed the stabilizer permutes
A-orbits and commutes with the triangle projection, each projected
orbit supplying one line. The proof of (1) therefore works with any
valid **stabilizer-constrained** lower bound in each triangle.
Use this fact even when some weighted sums in the projected orbits
vanish: the formal lines still give a permitted expansion using
possibly zero weights.

## Exact optimum for three independent regular affine groups

At vertex i take the regular permutation action of AGL(1,q_i) on its
n_i=q_i(q_i−1) elements. Write s_i=q_i−1. Assume the field contains
the additive character values and its characteristic does not divide
any q_i. This still permits characteristic dividing one or more s_i.

The minimum exact rank for the *fixed three-way independent regular
action*, not just its additive subgroup, is

    s_X s_Y s_Z [ R(s_X,s_Y,s_Z) + q_X q_Y q_Z − s_X s_Y s_Z ].         (2)

To prove the lower bound, use the three additive normal subgroups.
Their regular Fourier character spaces have dimension s_i each.
There are s_X s_Y s_Z triangles with all three characters nontrivial;
on each we need at least R(s_X,s_Y,s_Z). In every other triangle
a trivial character at some vertex retains its full multiplicative
group, cyclic of order s_i acting by regular permutations of that
character's s_i coordinates. One full cyclic shift of just that
vertex forces the full naive count s_X s_Y s_Z for the projected
multiplication by [the cyclic theorem](README.md), **also when
characteristic divides s_i**. Charge these bounds to the original
projective orbits using the stabilizer rule.

For the matching upper bound, use the [direct additive bases](semidirect.md)
separately on each of the three vertices. Each vertex has two additive
character orbits, of dimensions 1 and s_i, and the number of copies
of each orbit-width space is s_i. The affine action permutes the
copies and rescales their coordinates by a scalar independent of
the within-orbit coordinate. Evaluate multiplies between the triple
of orbit-width spaces, once for every triple of copies. Across the
two occurrences of a vertex the scalar and its inverse cancel,
so the actual weighted terms are permuted. Only the all-large
triple uses an ordinary rank-optimal formula; every other triple
has a vertex of width 1 and uses exactly its naive volume. The sum
of all eight volumes is q_X q_Y q_Z, giving (2).

The proof also gives the border analogue with the ordinary central rank
replaced by border rank. For q_X=q_Y=q_Z=q→∞ through powers of any fixed
prime not equal to the characteristic and over a splitting field, (2)
has exponent (3+ω)/2 as a function of n=q(q−1), for this **fixed**
regular affine symmetry family. No bound is asserted here for the
best possible choice of three arbitrary transitive groups. Over fields
without all additive character values the lower holds over the
algebraic closure; this theorem does not claim matching finite
field descent for these independent actions.

## Exact 208 versus 216 at the same six-coordinate actions

Take q_X=q_Y=q_Z=3. The groups are S3, each acting regularly on its
own six coordinates. Over F4 the ordinary rank of the central
2×2 multiplication is seven, by the classical lower bound and
Strassen's algorithm. Thus the exact constrained count from (2) is
**208**. For characteristic three the same action forces **216**:
already one regular action has a normal Sylow three-subgroup and a
multiplicity-free order-two quotient, so [the mixed-degree theorem](normal-sylow.md)
gives the complete naive count. No comparison to unrestricted
6×6 rank is made.

The explicit F4 formula multiplies ordinary 6×6 matrices, not six
smaller outputs. It has been checked at every one of the 46,656
tensor coefficients and all 216 independent triples of left
translations. Arithmetic is in F2[z]/(z²+z+1). The independent
subgroup inequality replay tests the active-triangle count for
several small additive character group triples, including 2-torsion.
