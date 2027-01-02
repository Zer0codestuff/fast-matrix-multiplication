# Light parametrizations and separated degree witnesses

Internal proof draft. No claim of a solution or of priority. The metric-sphere input is [Fujioka and Gu, §§2-4](https://arxiv.org/html/2609.21357v1). The quantitative conclusion in §4 uses the separate [small point-inverse criterion, §6](../../astra/result.md). Sections 1-3 and the qualitative alternative in §5 do not depend on that criterion.

Let X be a classical Busemann G-space of dimension n at least 5. Take a normal sphere L = S(c,r) with 8r < rho(c) and write m = n-1. It is a compact ANR homology m-manifold homotopy equivalent to the standard m-sphere. Orient it. A map is light if all fibers are totally disconnected.

**Reduction.** There exist light maps F from the standard m-sphere to L of degree one. If X is not a manifold, then for every such F:

* Over a residual set in L the fiber is a Cantor set, and its clopen partitions have unbounded total absolute degree.
* In every parametrized source disk there is a stable overlap at a fixed fraction of its scale, as specified in §4. One of the two sheets can lie outside the disk. After further restriction the two degrees can be chosen with opposite signs and arbitrarily large absolute value (§6).

Consequently it suffices to prevent separated degree witnesses for one parametrization on one source disk. A bound on the total absolute degree on a nonmeager set of targets also suffices. Neither bound is obtained here.

## 1. Cutting fibers by parallel slices

First, for p in L and 0 < b < 2r the punctured cap

    P_b = {z in L : 0 < d(p,z) < b}

is (m-2)-connected. Here is the detail needed for approximation. Put h = d(p,-) and let p* be the opposite pole. The inclusion into L minus {p,p*} induces isomorphisms on homotopy groups, including components. Indeed any compact diagram of spheres, paths and filling disks in the twice-punctured space lies below some level B < 2r. Use the downward deformation of Fujioka and Gu, Lemma 3.1, to push to level <= a < b. Its cutoff vanishes below a/2 and step sizes can be chosen with displacement < a/4. Thus no intermediate point hits p, and the deformation preserves P_b. Concatenate the boundary homotopy for a relative filling.

Each pole lies in an embedded arc in an intermediate level for a different choice of distance center on L. Choose a center distinct from the pole and its antipode. Lemma 3.4 and Proposition 3.3 give a locally path connected, connected, nontrivial level, hence an arc starting at the pole. By Theorem 4.7 the arc, and thus the point, is a homotopical Z_2-set in L. Avoid the two poles successively on a filling disk in L, taking the homotopies small enough on its boundary to stay in the complement. This proves simple connectivity of the complement. Its reduced integral homology vanishes through m-2 by excision, local homology at the two poles, and the exact sequence of the pair. Hurewicz now gives the assertion.

Fix 0 < a < b < 2r. Any map from a finite polyhedron of dimension at most m-1 to L may be changed inside {h < a} in the source (meaning its inverse image), by at most 2b, to miss a **fixed neighborhood** of p independent of the map. To see this, take a fine subdivision and the closed union K of simplices meeting the inverse image of {h <= a/2}, with K mapped into {h < a}. Its relative frontier lies over {h >= a/2}. Keep that frontier fixed and extend into P_b over K, cell by cell, using (m-2)-connectivity. The new image is compact and misses p. Push its low part above a/4 by Lemma 3.1 with positive times, cutoff zero at and above a/2 and displacement per step < a/4. Only the number of steps depends on the new minimum. The map now misses {h < a/4}. In particular the change is small in the target even if the inverse image had many components.

For a fixed source coordinate on the unit sphere in R^(m+1) and an open interval J strictly inside (-1,1), require that no fiber of F project onto a set containing J. This condition is open: a violating sequence has a convergent subsequence of target points and, for each fixed coordinate value in J, compactness gives a preimage at that value for the limiting map. It is dense: choose b sufficiently small for the desired approximation, and finitely many p_i whose a/4-balls cover L. Choose distinct coordinate levels t_i in J. On each disjoint slice at t_i, an (m-1)-sphere, apply the preceding construction to miss the corresponding ball. Extend the small change on the finite closed union to a uniformly small change on the whole source. For example embed L in Euclidean space as a neighborhood retract, extend the coordinate differences by Tietze and retract. The size needed on the slices depends only on the retract and the required error, not on their number or spacing. No target point remains represented at every t_i.

Intersect these open dense sets for all coordinates and rational intervals. A connected fiber subset with two distinct points would project onto a nontrivial interval in some coordinate. Baire therefore gives dense light maps, including maps arbitrarily close to an oriented homotopy equivalence. Sufficiently close maps are homotopic since L is a compact ANR. This proves existence, without any multiplicity bound. Radially coning F gives a light map of a closed n-ball onto the corresponding metric ball, with a singleton over the center.

## 2. Degree witnesses without a sheaf comparison

Let f: M -> Y be light between compact connected oriented ANR homology m-manifolds of covering dimension m. A block over a connected open W in Y is a clopen part A of f^{-1}(W). The restriction A -> W is proper. Its degree is defined by pushing the locally finite orientation class to W, equivalently by pullback on top compactly supported cohomology followed by integration on A. It is additive and constant under restriction to connected open subsets. A nonzero block maps onto W.

For y in Y every clopen subset of its compact fiber extends to a block over a neighborhood: use disjoint open neighborhoods of the two compact parts, then shrink the target by properness. Two extensions agree after shrinking, again by properness. Thus each fiber carries a finitely additive integral degree on clopens, of total mass deg f. The **support** consists of points all of whose relative neighborhoods contain a clopen of nonzero degree. Every nonzero clopen meets the support, by compactness and a finite disjoint clopen refinement. No countable additivity is assumed.

**Density lemma.** Every nonempty open source set O contains a nonzero block over some nonempty open target set. In particular the union of the fiber supports is dense in M. We use integral compactly supported Čech cohomology throughout, including on closed images that need not be ANRs.

Choose a map g: M -> S^m of nonzero degree constant off O. For the standard sphere just collapse the complement of a coordinate ball. In general, the generator of H_c^m(O') for a connected open O' inside O maps to a generator on M by orientation. Represent it on the one-point compactification of O' by a finite nerve of dimension <= m (the compactification has dimension <= m by the countable closed sum theorem). On that nerve represent a top cocycle by a map to S^m: collapse the (m-1)-skeleton and use the prescribed degrees on the m-cells. Compose with the partition map and collapse M outside O'. If O is all of M choose O' proper.

By lightness and compactness each y has an open neighborhood whose full inverse image splits into finitely many clopen pieces of arbitrarily small g-oscillation. Take a finite refinement of these neighborhoods of order <= m+1 in Y and a subordinate partition of unity with supports inside the respective sets. Split each pulled-back partition function according to its clopen pieces, extending by zero. Form G by averaging a sample g-value per piece with these weights in R^(m+1), then normalizing. The average is bounded away from zero, G is homotopic and uniformly close to g, and at most m+1 weights are positive at any point.

Choose v in S^m away from the constant value and off all proper linear spans of subsets of the finite sample list. Take the approximation so close that all preimages of v are in O (one can choose v in the opposite hemisphere). Over v exactly m+1 weights are positive, from distinct base sets, with linearly independent samples. Each such tuple determines unique weights, since the coefficients of the vector v in this basis are proportional to the weights, whose sum is one. The corresponding parts of G^{-1}(v) are disjoint compact sets: the weights for each tuple are fixed and positive.

## 3. Why empty fibers outside the projected sheet cause no problem

For each contributing tuple, let W be the base region where its m+1 base weights are positive. No other index can occur there. The tuple specifies a clopen sheet A over W by intersecting its chosen pieces. On A we have G = H f, where H is the normalized combination of the tuple samples with the base weights. It is defined on W: for a contributing tuple the samples are linearly independent. Delete from W the relatively closed projection of A minus O (properness), and restrict A accordingly. This loses no contributing point since the whole sheet over a given base point has the same G-value. The resulting A is open in M and contained in O. These A are pairwise disjoint. They cover the compact fiber of v, and each meets it in a compact set. By excision and additivity some A contributes nonzero degree at v. We may restrict to a connected component of W with nonzero contribution: only finitely many components meet the projected compact fiber, since they are open.

Put Z = f(A), closed in W by properness. The inverse image of v under H restricted to Z is compact, even if H^{-1}(v) in W is not. Pull back the local orientation class at v to Z with that compact support. Its pullback by the proper surjection A -> Z integrates to the nonzero contribution just obtained. In particular H_c^m(Z) is nonzero. But any proper closed subset of W has zero top compact-support cohomology: in the exact sequence

    H_c^m(W minus Z) -> H_c^m(W) -> H_c^m(Z) -> H_c^(m+1)(W minus Z),

the first arrow is onto if the complement is nonempty, by orientation and connectedness, and the last group vanishes by dimension. Thus Z = W. The nonzero contribution now factors through pullback from H_c^m(W), so A -> W has nonzero degree. This proves the lemma without a sheaf trace comparison.

## 4. A separated, stable obstruction

Suppose X is not a manifold. Fix any embedded closed m-disk in the standard sphere, parametrized by i: D^m -> S^m. Give the disk its Euclidean coordinates. Put

    a = min(1/8, d_n/4),

where d_n is the threshold in the small point-inverse criterion. In the disk of radius 1/2 there are u,v with |u-v| >= a and F i(u) = F i(v) = y. Otherwise the map on the Euclidean unit n-disk sending (w,t) to the direction F i(w/2) at radius r(1+t/2) has fibers of diameter at most 2a < d_n in the normal ball, a contradiction.

Choose z in the degree support over y, nonempty since deg F = 1. For at least one of u,v, say u, z lies outside i(B(u,a/3)); the two open balls are disjoint. Choose a nonzero clopen witnessing z in the open complement of i(closed B(u,a/4)), and extend to a nonzero block there over a neighborhood W of y. The density lemma applied inside i(B(u,a/16)) intersect F^{-1}(W) supplies a second nonzero block, over a smaller open set. Restrict both to a common connected target neighborhood. Thus one lies inside a/16 of u and the other outside a/4, with u in the half-disk. This separation is in source coordinates; it is not a lower metric bound in X.

The overlap is stable under small uniform perturbations. At a point of the common target neighborhood isolate the two compact fiber pieces in disjoint open source sets with closures inside the specified regions and boundary images missing the point. Local degree persists by a uniformly small homotopy, available in the compact ANR target. Shrink the common target neighborhood if needed. This proves the quantitative claim.

## 5. Qualitative alternative and its limits

For any light degree-one F as above let V(y) be the supremum of the sums of absolute degrees over finite clopen partitions of its fiber. It is lower semicontinuous because each finite partition extends locally. If some nonempty open set has V bounded, maximize the **number** of nonzero parts of a partition over that set, an integer bounded by V. Extend a maximizing partition near its base point. None of its nonzero blocks can have two disjoint nonzero subblocks over any smaller neighborhood: refine that part and retain the remainder as a separate part. Thus at each target point each such block has a singleton degree support, since two support points admit disjoint clopen neighborhoods containing nonzero clopens. The selected point varies continuously: a clopen neighborhood of it in the block has the full nonzero degree and extends in any prescribed ambient neighborhood. This gives a section on a nonempty connected open W in L.

A section on W is closed in F^{-1}(W), and its image is homeomorphic to W. If the image had empty interior, its top compact-support cohomology would vanish by the same exact sequence as in §3 applied componentwise. But H_c^m(W) is infinite cyclic. Thus L has a Euclidean patch, and the radial product and homogeneity make X a manifold.

If X is not a manifold, each closed set {V <= k} is therefore nowhere dense. In fact **every** nonzero block admits two disjoint nonzero subblocks over a smaller neighborhood, by the same section argument if it never does. To see that the whole fiber is generically perfect, take a countable source basis. For each basis set O let U be the union of all target open sets carrying two disjoint nonzero blocks inside O. Every neighborhood of a point of F(O) meets U: apply the density lemma in O over the neighborhood and then split the resulting block. Targets with just one preimage in O therefore lie in the nowhere dense frontier of U. Remove those frontiers for all O. Remaining fibers have no isolated points; they are nonempty compact metrizable zero-dimensional spaces, hence Cantor sets.

This is a category assertion, not a measure assertion. Even a full-measure set of finite fibers need not be nonmeager. A degree-one map may also have arbitrarily many canceling sheets. The construction in §1 controls connected subsets of fibers, not distances between different components or their degrees. That missing control is the unresolved step.

## 6. A test via degree sums on prescribed subdivisions

The argument of §5 works inside any nonzero block, over any nonempty open part of its base. If X is not a manifold, variation within that block is infinite on a residual subset of its base. In a finite partition of a block of degree d, write P for the sum of the positive degrees and N for the sum of absolute values of the negative ones. Then P-N = d, so unbounded variation forces both P and N unbounded. Apply this to both separated blocks from §4 at a common target point of infinite variation in each. In one take the union of the positive parts, in the other the union of the negative parts. Extend the two clopens locally. This gives the claimed opposite signs with arbitrary prescribed lower bounds on magnitude. These unions can be disconnected, and their common target neighborhood may shrink with the bound.

Fix in advance nested finite triangulations of the standard sphere with mesh tending to zero. In §1 we may also insist that the images of **all** their codimension-one skeleta miss a fixed countable dense set in L. For each skeleton and each target point this is open and dense, by the same avoidance and small extension argument. Call y regular here if it misses all those images. This is a dense G_delta, with no differential meaning.

For each such y let

    V_j(y) = sum over top cells Q at level j of |deg(F, int Q, y)|.

The signed sum is 1. Each cell cuts out a clopen part of the fiber and subdivision is additive, so V_j is nondecreasing. Every finite clopen partition of that fiber has a positive separation between distinct parts. Cells of sufficiently small mesh refine the partition on the fiber. Hence V_j(y) increases to V(y).

In particular **one fixed nonempty open target patch W, one constant K, and arbitrarily fine levels j with V_j <= K on a dense subset of W of regular targets suffice**. Those dense subsets may vary with j: the finite degree sums are locally constant off the corresponding skeleton image, so the bound holds at every regular point of W at the selected levels. Now apply §5. Equivalently, for a counterexample, in each W and for each K there must eventually be a nonempty open subset of W off the level-j skeleton image with V_j > K, at every sufficiently fine level. The open subset can depend on j.

**Checks on the quantifiers.** With affine geodesics and the usual topology, parametrize L along affine rays from c. This is a homeomorphism by the radial coordinates and compactness, and every regular degree sum is 1. In contrast, on the ordinary unit sphere use the suspension coordinates (direction, height), keep direction fixed, and send height piecewise linearly through the values -1, 1/2, -1/2, 1 at -1, -1/3, 1/3, 1. Only the endpoints map to poles. This is light, with total degree 1 by homotopy to the identity. For heights strictly between -1/2 and 1/2 there are three sheets of degrees +1, -1, +1. For each regular target there, fine enough subdivisions separate the sheets and give V_j = 3. Thus a signed degree computation alone misses the multiplicity, even on a round sphere.

The proof gives no uniform K in arbitrary curved G-spaces. Nor does the existence of an individual badly folded parametrization imply that its target is exotic.
