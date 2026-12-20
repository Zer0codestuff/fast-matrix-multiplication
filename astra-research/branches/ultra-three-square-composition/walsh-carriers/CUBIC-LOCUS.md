# A characteristic-free cubic obstruction for three-wide carriers

The sparse Walsh and majority constructions are not generic first encodings: every exact three-wide sector forces a nonzero cubic relation among the parity columns. More generally, if their vanishing cubic space of dimension s is a projective complete intersection, the number of independent three-wide target sectors is at most 3^s−s−1. This is a fixed-carrier geometry statement over **every** field, including Q, not a global copy-count lower over Q.

## A projected rank-one matrix has a cubic test in all characteristics

Let B be a 3×3 matrix with B_11=0 (a fixed linear complement to the scalars). Define

    Q(B) = B²−tr(B) B−(B²)_11 I₃.

Then B is the projection of a rank-at-most-one matrix modulo scalars if and only if B and Q(B) are linearly dependent as vectors. Thus the projected rank-one cone is cut out set-theoretically by the cubic polynomials B_ij Q(B)_kl−B_kl Q(B)_ij. The unique d for which B+d I has rank at most one is a rational expression Q(B)_ij/B_ij on any nonzero entry chart, with d=0 at B=0.

For necessity write T=B+d I with rank at most one; T²=tr(T)T. Expanding, and reading the (1,1) entry separately, gives Q(B)=d B directly (no denominators or restrictions on characteristic). For sufficiency, B=0 is trivial. Otherwise Q(B)=d B gives

    B²−(tr(B)+d) B−(B²)_11 I=0.

Over an algebraic closure, if the polynomial has distinct roots, either B is scalar or its eigenvalues are α twice and β once, α≠β. Its coefficient of t is −(α+β), so d=−α and B+d I has rank one. If the polynomial has a double root α, B is scalar or has nilpotent part of square zero and d=−α; dimension three gives rank at most one. These rank conditions descend to the original field. Uniqueness follows because a nonzero scalar matrix of rank three is not the difference of two rank-one matrices.

## Apply the cubic test to the common parity locus

Use the scalar-fixture notation E,H and parity-column vectors p_i of exact-carriers. For a required width-three sector h, choose d_i=(T_i)_11 and normalize B_i=T_i−d_i I. Its entry vectors belong to H, so B(p) is a linear pencil on the r-dimensional parity parameter space. All its cubic tests vanish at all p_i. If there are no vanishing cubics, they vanish identically, giving a rank-one lift with scalar d on the whole parameter space. This alone does not force additivity (a sum of three rank-one matrices can have full rank three), so use either the next direct argument or the projective one.

Directly, over an algebraic closure, for nonzero B(p) the cubic test gives the unique scalar d(p). It is linear as a function of p if the B entry span has dimension at most one, by homogeneity and uniqueness on its one-dimensional image. Otherwise take two independent entries f,g. Their cubic identity f Q_g=g Q_f and coprimality give Q_f=f ℓ, Q_g=g ℓ for one linear polynomial ℓ. The other cubic identities then give Q(B)=ℓ(p) B(p) identically. If y is in ker B, comparing p and p+y for B(p)≠0 forces ℓ(y)=0. Thus ℓ(p_i)=d_i even at a zero B_i. It follows d∈H, contradicting Eᵀd=e_h.

In general let X be the projective common zero locus of the cubic evaluation kernel. By the cubic test every targeted sector has the unique scalar d(x) for all x on X. As with the [width-four quadratic locus](../exact-carriers/TWO-WIDE.md), on each irreducible component its rational degree-one section on the normalization extends by the monic eigenvalue equation of B (−d is an eigenvalue). Over all branches above the same projective point, the values agree by uniqueness and density of the rank-one identities. At zero parity columns take value zero.

If the s cubics form a complete intersection, its projective dimension is k=r−1−s; its reduced support has total degree at most 3^s and is connected in codimension one for k≥1. On a component of degree δ the section dimension is at most δ+k by the nondegenerate-image degree inequality. Glue along a spanning tree of the codimension-one intersection graph: at each edge, k projectively independent points give k independent equality constraints by leaf elimination. Thus total evaluation dimension is at most 3^s+k, also valid for k=0 by the cardinality bound. Ambient linear forms already contribute the full H (parity columns span). The possible new classes have dimension at most 3^s−s−1. Each three-wide target contributes an independent class d modulo H, proving the bound. In particular with one vanishing cubic there can be at most one three-wide direction in every characteristic.

The argument uses the classical degree bound and [Hartshorne connectedness](https://arxiv.org/abs/1403.3241) as in TWO-WIDE. No claim concerns arbitrary incomplete intersections or the optimum redundancy of all rational carriers.

## Exact adversarial check

The script `python3 -B cubic_replay.py | cmp - cubic-replay.json` exhausts normalized 3×3 B over fields of orders 2 and 3, and checks deterministic samples over 5,7,11,101. It compares all cubic tests to all scalar shifts and verifies explicit reconstruction and uniqueness.

## A universal logarithmic redundancy bound over every field

In the uniform width-at-least-three case one can drop the complete-intersection assumption and still obtain

    L=M+r ≤ r · 3^(r−1).

For uniform width at least four, replace 3 by 2 using the quadratic two-plane test in TWO-WIDE. In particular exact redundancy is Ω(log M) even over Q. This is weaker than the native characteristic-specific bounds where those apply.

Indeed the reduced projective support of the common locus of any collection of homogeneous equations of degree D has cumulative degree (sum over its irreducible components) at most D^(r−1) in projective P^(r−1). To see this here, start with the whole projective space and choose a generic linear combination of the given equations that does not vanish identically on any current component not contained in the common locus. A component already contained is left alone. Every other positive-dimensional component is cut down one dimension, with sum of new component degrees at most D times the old degree by hypersurface Bézout. After at most r−1 such steps any remaining unwanted components are isolated points; another generic combination deletes them without increasing degree. Keep previously contained components in the bookkeeping. Thus the bound holds even when dimension or reducedness is mixed.

For a component of dimension k and degree δ, sections on its normalization have dimension ≤δ+k≤rδ, as before. Without even imposing any compatibility between components, the evaluations of all possible rank-one scalar lifts therefore span a space of dimension at most r D^(r−1). Here evaluation at a parity point on more than one component can use any single fixed branch, because the lifts agree by uniqueness. The r-dimensional H is also in the image. Uniform three-wide feasibility supplies M independent directions modulo H; hence the image contains all L coordinates and the stated upper follows. The argument works after algebraic closure, so is a native lower over the original field.
