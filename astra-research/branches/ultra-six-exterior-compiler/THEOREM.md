# Exact exterior completion and its sharp capacity

Let a full matrix-product trace have physical index sets X,Y,Z, with
core subsets X0,Y0,Z0. The target is their ordinary rectangular
matrix-product trace. In each mode an encoder places its input on the
core edges and may independently fill a chosen space of exterior
entries, using arbitrary linear forms in that mode's core input.
Exterior entries are those not having both endpoints in the core.
The question here is how much **independent** filler freedom preserves
the target for every choice of linear forms, not how large a correlated
family of encoders might be.

## Triangle-free compiler

For coordinate filler spaces, include the complete core tripartite
graph and the allowed exterior edges. The compiler is exact if this
graph has no triangle outside the core. Expanding the physical trace
leaves exactly the core triangles; the linear forms on the exterior
edges are completely arbitrary. Conversely, if independent filler
values are allowed at every chosen exterior coordinate, any extra
triangle violates universal exactness. To see the coefficient directly,
vary just the three participating coordinates, with their core
counterparts fixed or set to test values as appropriate, and unpack the
corresponding multilinear coefficient. The argument also applies if the
ambient trace is itself a coordinate mask: only its retained triangles
matter.

A simple feasible palette orients each reserve vertex toward only one
adjacent part. Include its core edges on that side, and include an
exterior-exterior edge only if both endpoint permissions allow it.
No noncore triangle can use a reserve vertex in both directions. A
subsequent edge can be added if its two opposite sides have no already
allowed common neighbour. The implementation always checks the three
edge tables directly.

## Maximum freedom, allowing noncoordinate subspaces

Consider any three exterior filler subspaces (not necessarily
coordinate) satisfying all separate mixed trace-zero conditions. These
conditions are necessary for arbitrary independent filler encoders:
pointwise filler values can be prescribed by an independent linear map
on each nonzero input direction. Inclusion-exclusion over whether the
three filler maps are enabled isolates each mixed restriction. They
are also sufficient by trilinearity. This works over finite fields as
well by using just the enable/disable values 0 and 1.

Apply a physical diagonal one-parameter action, multiplying an entry
on an oriented edge x→y by t^(c_x-c_y), and similarly on y→z, z→x.
The trace is invariant. Assign distinct powers of 2 to all physical
vertices for the integer exponents c_x. Each within-mode coordinate
weight is different: equality of two ordered differences of powers of
2 forces equality of the ordered pairs. Both the core spaces and
exterior ambient spaces remain fixed.

Each filled space can now be put in echelon order of the coordinate
weights. In a formal t-adic limit, after rescaling its basis vectors
individually, the leading coordinates are distinct standard basis
vectors. This produces a coordinate space of exactly the same
dimension. The mixed restrictions remain zero: modulo t, use the
limiting basis of each exterior space and the unchanged core basis.
Thus **every attainable dimension triple is attainable by a coordinate
triangle-free palette**. This is a dimension reduction, not a claim
that every choice of noncoordinate linear map is mechanically monomial.

Suppose the core is square of side k and the reserve counts are a,b,c.
A reserve vertex cannot have core neighbours in both adjacent parts,
because those core parts are completely joined. Thus at most
k(a+b+c) core--reserve edges are available. The subgraph on reserve
vertices is triangle-free, and has at most the sum of the two largest
of ab,bc,ca reserve--reserve edges. To see the latter, in each reserve
part replace every vertex by a twin of a maximum-degree vertex of
that part. This never introduces a triangle and never decreases the
edge count. Any previously cloned part stays a class of twins. At
the end each pair of parts is complete or empty, and all three pairs
cannot be complete.

Both bounds are attained simultaneously. If the smallest omitted pair
is between the reserves of X and Y, orient each X reserve toward
Z-core and each Y reserve toward Z-core. This blocks only the reserve
X--Y pair from the core-plus-two-reserve triangles. Orient the Z
reserves all toward Y-core or all toward X-core; one can now retain
both other reserve pairs without any triangle. More explicitly, on
cyclic edge directions X→Y→Z→X, choose X reserves as incoming-only
toward core and Y reserves as outgoing-only toward core. Choose Z
reserves incoming-only (or outgoing-only). The sole forbidden
reserve edge type due to a core neighbour is then X→Y. Drop it. Hence
the exact total maximum is

    k(a+b+c) + ab+bc+ca - min(ab,bc,ca).

For unequal core sizes, and also for a nonnegative weighted sum of the
three filler dimensions, there is a finite six-class calculation.
Clone inside each core/reserve class of each axis, taking maximum
weighted degree (incident edges use the weight of their coefficient
mode). The prescribed complete core triangles remain fixed and no
exterior triangle is created. Earlier twin classes remain twins.
Therefore the optimum is realized by making each of the nine
exterior class-pairs either complete or empty. The resulting at most
512 patterns can be enumerated exactly; empty classes are harmless.
The enumeration gives the support function of the convex hull of
attainable dimension triples. It is not a classification of all
individual coordinate supports.

Lane 3 independently inspected the degeneration, the maximal
capacity construction and the need for separate, independent
vanishing conditions.

## Exact constructive deletion guarantee

Fix a feasible palette and a source rank-one term list. In each mode,
write a term's coefficient vector as its core row b and its
exterior evaluations e. Every admissible filler on that mode acts
on these rows as b+Me, with a completely arbitrary common linear map M.
A set of labels can be killed on a fixed mode iff their specified
relations e→−b are compatible; equivalently the augmented rows
(e,−b) have the same rank as their e projections. After splitting
labels among modes, the three consistency checks are independent.

There is an exact deterministic subproblem. Assign each label
already dead on the literal coordinate crop to one mode at which its
core row vanishes. On mode h protect these deaths by requiring M_h
to vanish on their exterior row span P_h. For the surviving labels,
take the projected exterior vectors e mod P_h. Their linear matroids
on the common label set form a three-matroid union. Any disjoint
assignment, independent on each respective mode, can be killed by
extending the prescription e→−b on those independent rows. The
selected compatible list is converted to actual rational filler
coefficients and independently checked as an ordinary formula.

The augmenting-path solver verifies its own optimum certificate in
this subproblem. At a maximal state let U be the labels reachable from
all unassigned labels in the exchange graph. There is no reachable
addition into a mode, so in each mode h every exterior vector of U
is generated by its current selected labels in U. Thus the exact
rank r_h(U) equals the present number assigned there. Any independent
assignment has total size at most

    |labels outside U| + r_0(U)+r_1(U)+r_2(U),

which equals the returned size since every label outside U is
assigned. The certificate is recomputed arithmetically. It certifies
optimality under the selected responsibility assignment and the
independence condition. Dependent but compatible erasures can
improve on it; the modular scout explores those separately and
reconstructs each winning candidate over Q.

## Conditional completion beyond independent supports

After choosing actual encoders on two modes, one need not retain the
same exterior palette on the third. Compute the linear contraction
map from every parent cell on the third leg into bilinear forms in
the other two target inputs. Its exact kernel consists precisely of
the changes that can be added to each third-leg output of the
encoder without affecting any target coefficient. In particular this
kernel may combine exterior and core cells and may strictly exceed
the original coordinate filler. Optimize deletion equations in
that full kernel, fix a resulting encoder, then rotate the open leg.
This is no longer an independently free three-leg chart. Every
step is exact by annihilation of the contraction map. It need not
converge to a minimum-rank presentation.
