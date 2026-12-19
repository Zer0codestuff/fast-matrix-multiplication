# Packet-count rigidity under arbitrary border catalysis

Let S and T be nonempty finite direct sums of ordinary rectangular matrix-multiplication tensors. Assume **all three variable-space dimensions agree**. Let k be the number of source packets and l the number of target packets.

If there is any nonzero arbitrary tensor catalyst C for the border restriction

    S⊗C → T⊗C,

then l≥k. If l=k, the packet multisets of S and T must already agree, including all three ordered sizes. The conclusion allows arbitrary nonmonomial linear maps and arbitrary radicals or unequal dimensions in C. No third-mode inequalities are replaced by outside saturation alone.

This closes the earlier six-product ±1 case completely: the six cubic source packets and the six varied target packets have equal all-mode dimensions and different multisets. Thus **no catalyst of any size exists**, even though every nonconstant aspect-moment test strictly favors the target in all orientations, and all three pair-commutant sum-of-squares gains are positive. The older quantitative lower bound remains valid conditional on existence but is superseded for that particular family. The one-square to three cyclic packets example has unequal packet counts and is not settled by this theorem.

## The full centroid isolates matrix-product packet labels

Work over an algebraic closure and trim unused variables of C. For a concise tensor, its three-mode centroid is the algebra of triples of endomorphisms whose actions on the three modes give the same common image tensor. It is commutative: two such actions commute in any given mode after moving them to different other modes. Concision makes the representations in individual modes faithful.

For every ordinary matrix product `P=MM(a,b,c)`,

    Centroid(P⊗C) = Centroid(C)

canonically, with each action repeated on every base variable in the corresponding mode. To see it, inspect one mode with base variable shape a by b. By the [pair matrix-unit equations](CATALYST-COMMUTANT.md), its pair commutant against one other mode acts identically on the a axis, and can mix the b axis with operators from the corresponding pair commutant of C. The other pair commutant acts identically on the b axis, and can mix the a axis with the other operators of C. The intersection therefore acts identically on both base axes and uses a common operator on the C factor. The corresponding two other-mode actions on C are uniquely determined by concision. Their combination is precisely a centroid action of C. The same equations across different direct-sum labels force off-block entries zero. Hence the centroid of S⊗C is the product of k copies of Z=Centroid(C), and the target has l copies.

Let `e_h` be the primitive idempotents of Z over the algebraic closure. Their three represented ranks `d_h1,d_h2,d_h3` are all positive. In a product packet, the centroid idempotent labelled by that packet and h has rank triple

    (a b d_h1, b c d_h2, c a d_h3).

The identity decomposition is independent of basis and persists even when Z has a radical.

## Follow the whole centroid through a border family

Use the algebraic curve criterion in the orbit closure, passing to a field or ramified extension and completion if necessary. Over the resulting complete discrete valuation trait the generic tensor is an actual restriction, and all three outside changes of coordinates are invertible by full saturation and concision. Consequently its full centroid has the source type. Intersect the transferred centroid with the ambient three-mode endomorphism lattice. As in the [radical-budget proof](CATALYST-RADICAL.md), this is a saturated finite free algebra lattice, and its reduction injects into the target centroid. Thus `k dim Z ≤ l dim Z` and l≥k.

If l=k, its reduction is the entire target centroid. Lift a complete orthogonal set of primitive idempotents of that algebra into the lattice. Lift an idempotent by Newton correction and continue in the complementary corner; this works in any characteristic because the correction denominator squares to the identity modulo the parameter. Lifts are nonzero and orthogonal, and sum to the identity. The number of lifted idempotents is exactly the number of primitive idempotents of the generic source algebra, namely k times the primitive count of Z. Therefore each lifted idempotent is itself primitive in the generic fiber. Indeed each is a nonempty sum of source primitive idempotents and they partition a set of exactly the same cardinality.

Its rank on each of the three variable spaces is constant along the trait: the image of an idempotent on a free module is a free direct summand. Thus the multiset of rank triples of source centroid pieces equals that of target centroid pieces. This conclusion uses the radicals only for lifting; no factorization of C into ordinary matrix products is required.

## Cancel the catalyst's rank triples

Encode each triple of positive integers as a monomial whose exponents are its prime valuations in three separate sets of variables. Componentwise product of triples becomes multiplication; a finite multiset becomes a polynomial with nonnegative integer coefficients. By the rank formula above, equality of the source and target centroid rank multisets becomes

    M(S) D(C) = M(T) D(C),

where M records the packet mode dimensions (ab,bc,ca) and D(C) records the positive centroid primitive rank triples of C. The integer polynomial ring is an integral domain and D(C) is nonzero. Cancel it. The ordered mode dimensions (ab,bc,ca) determine (a,b,c) uniquely among positive integer triples. Thus the original packet multisets agree. ∎

## Replay

Run `python3 -B catalyst_packet_count.py | cmp - catalyst_packet_count.json` and `shasum -a 256 -c CATALYST-PACKET-COUNT.sha256`. The finite replay solves literal three-way common-action equations for ordinary products tensored with W, a diagonal tensor, the nonsemisimple cyclic catalyst, and a mixed direct sum. It separately checks rank-multiset cancellation fixtures and the equal-count fully saturated six-packet family. The geometric proof, not sampling, gives the arbitrary-catalyst result.
