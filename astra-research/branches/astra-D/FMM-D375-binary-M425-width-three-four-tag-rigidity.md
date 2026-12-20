# A four-tag palette of column width three must use each tag twice

Assume a binary M425 high geometry with eight highs whose two diagonal representatives agree modulo a common 12-dimensional physical strip L', and those eight classes are independent. This holds in D367 and also for every eight-high basis selected in D373 s=1. Take a color's rank-one-generated T of dimension four, with all eight clean wrong tags therein; normalize it to `u⊗v` and write the two adjacent raw diagonal cells `a⊗v`, `u⊗b`. Suppose its B-support V0 has dimension three. Since the eight classes `a⊗v` all lie in `N=U⊗V0` and are independent modulo L', and dim N=12, one has

    L' ∩ N = T.

**A single-A-line exit is impossible.** For any nonzero φ∈V0*, suppose all nonzero rank-one tags u⊗v∈T with φ(v)=1 use the same u. Apply `id⊗φ` on N. The image of T is exactly span(u) if there is any exit tag; because the eight diagonals span N/T, at least three exit highs have independent images in U/span(u). Take three such highs. Their three b vectors in V/V0, which has dimension two, have a nonempty subfamily whose sum d lies in V0. The sum of `a_h⊗v_h + u⊗b_h` on that subfamily lies in L', hence is in T since both sums now belong to N. Application of `id⊗φ` puts the sum of the selected a's into span(u), contrary to independence. Thus no such φ exists.

Choose any rank-one basis of T. Its four B factors have exactly one binary dependence. Its weight is at least two, and cannot be two or three: if any index has coefficient zero in that dependence, there exists φ taking value one on just that basis index, and the matrix image `(id⊗φ)T` is one-dimensional. Every exiting rank-one tag then uses its unique A line, contradicting the preceding test. Consequently the relation has weight four. The four A factors are pairwise distinct: if two were equal, replace one corresponding basis dyad by its sum with the other, still rank one. The new basis of T would have a B dependence of weight three.

These four basis dyads are all nonzero rank-one rays in T. A proper subset of the four has independent B factors, and a subset of size≥2 therefore has rank ≥2 by distinct A factors. The sum of all four, rewritten in three independent B factors by the weight-four relation, has A columns `u_j+u_4` for j=1,2,3; these are all distinct nonzero, again rank≥2.

For any given basis tag `u_i⊗v_i`, one has the exact cross intersection

    T ∩ (U⊗v_i + u_i⊗V0) = span(u_i⊗v_i).

Indeed, project onto `(U/span(u_i))⊗(V0/span(v_i))`. The three other B classes are distinct nonzero and add to zero by the weight-four relation. Their three projected dyads are independent: a relation of size one or two would need a vanishing A projection or equal B projections, respectively; a relation of size three would force all three projected A directions equal, impossible because the original A factors are distinct and a coset of a binary line has only two elements. This proves the claimed cross intersection.

For any high group with a fixed clean tag i, if a nonempty subfamily has total b in V0, its diagonal identity relation says that the sum of its `a_h⊗v_i` plus `u_i⊗sum b_h` lies both in T and in this cross. Projecting on U/span(u_i) contradicts independence of the selected diagonal classes. Thus within each of the four groups the b projections on V/V0 are independent. Every group has at most two highs, so exactly two each, and their two high b projections are distinct nonzero. No search or structural assumption about the other two palettes was invoked.

The B-support cannot have dimension ≤2 (`4·2−4<8`), so this gives the precise rigidity at B width three. It leaves the width-four and weight-four/B-width-three regimes open in general; it does not claim to close d19.
