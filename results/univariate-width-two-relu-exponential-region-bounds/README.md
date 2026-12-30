# Width-two univariate ReLU networks have more than \(2^L\) regions: corrected exponential bounds

Status: complete standalone mathematical proof and exact finite fixtures; not an exact determination of the limiting base and not a hardware result.

## 1. Statement

Use ordinary feedforward ReLU networks with one real input, exactly \(L\) hidden layers of width two, arbitrary real affine parameters, and a scalar affine output. No skips, extra units, or extra hidden layers. A region is a maximal interval on which the resulting function is affine; counting full-dimensional activation regions instead gives the same upper bound below.

Let \(R_L\) be the maximum number of regions. Put
\[
 b=(1+\sqrt{17})/2=2.56155\ldots,\qquad b^2=b+4.
\]
Then for all \(L\ge1\),
\[
 5^{\lfloor L/2\rfloor}\ \le R_L\ \le 1+2\frac{b^L-1}{b-1}. \tag{1}
\]
In particular the lower exponential base is at least \(\sqrt{5}>2\), and the upper base is at most \(b<3\). The upper bound applies also to the common partition into affine pieces of the hidden layers and to their full-dimensional activation regions.

This contradicts Theorem 1.8 of Holstermann, [On the Expressive Power of Neural Networks](https://arxiv.org/abs/2306.00145), v1 (2023), pp. 5, 14, which states in this architecture that the maximum is \(1+2\sum_{j=0}^{L-1}2^j=2^{L+1}-1\). That theorem's upper-bound argument after its scalar one-layer monotonicity bound does not justify applying the same bound to the next layer's two independent scalar coordinates. The counterexample below is a literal ordinary width-two network, rather than a disagreement over degeneracies in the definition of regions.

## 2. Five complete branches in two hidden layers

Write \(r(t)=\max(0,t)\). Define
\[
 h_1=r(x),\quad h_2=r(1-x),\quad
 p=4-2h_1-h_2,\quad q=\tfrac12+h_1-2h_2,\quad
 G(x)=14[r(p)+r(q)]-38.
\]
This is two width-two hidden layers followed by one scalar affine output. On \(J=[-3,4]\), the function \(r(p)+r(q)\) has respective values \(0,3,5/2,7/2,5/2,9/2\) at \(-3,0,1/2,1,2,4\). It is affine between these consecutive points. Its five slopes on those intervals are \(1,-1,2,-1,1\).

Consequently each of the five intervals
\[
 I_1=[-1/2,0],\ I_2=[0,1/2],\ I_3=[1/2,3/4],\ I_4=[3/2,2],\ I_5=[2,5/2]
\]
is mapped affinely and bijectively onto \(J\) by \(G\). Their interiors are disjoint. The endpoint images alternate between \(-3\) and \(4\). For every \(k\), repeated inverse-image selection within these intervals gives \(5^k\) intervals with disjoint interiors on which \(G^{\circ k}\) is an affine bijection onto \(J\). Each interval has a distinct strict zero crossing in its interior. An affine region has at most one strict zero crossing, so there are at least \(5^k\) affine regions, even restricted to \(J\).

Composition uses precisely \(2k\) hidden layers, because the affine output of one copy of \(G\) is absorbed into the first affine map of the next. In particular that next map applied to the two outputs \((u,v)=(r(p),r(q))\) has rows \((14,14,-38)\) and \((-14,-14,39)\), where the last entries are biases. No extra scalar activation occurs. For odd depths append one width-two identity ReLU hidden layer on the nonnegative last hidden coordinates before the affine output. At \(L=8\), the lower count is 625, already strictly greater than the claimed 511. The exponential separation grows without bound.

## 3. Geometry of zero sets read backwards

The upper bound is based on the inverse images of a scalar output's zero line, not on treating an intermediate two-vector as a single monotone scalar.

A proper polygonal chain is an embedded copy of the real line with finitely many straight pieces and two unbounded ends. A single straight line is allowed. Under generic affine choices the zero sets below consist of finitely many disjoint such chains. Keep track of straight pieces in a chain; collinear adjacent pieces can be merged, but leaving a subdivision in place only enlarges the bounds we use.

Put \(Q=(0,\infty)^2\). Suppose a chain collection \(C\) misses the origin and meets each coordinate axis transversely away from its vertices. The preimage of \(C\) by coordinatewise ReLU consists of the portions within \(Q\), with each finite endpoint on a positive coordinate axis extended into the other half-plane by the negative-coordinate half-ray perpendicular to that axis. For example, a crossing of the axis at \((a,0)\), \(a>0\), creates the ray \(\{(a,y):y\le0\}\). This statement follows directly from the four possible coordinate sign patterns. No preimage comes from the strictly negative quadrant because \((0,0)\notin C\).

Each clipped component, including the added rays, is again a proper chain. They are disjoint: inside \(Q\) this holds by assumption; the added rays at different positive-axis crossings are disjoint parallel rays on each side, and the two families of rays lie in disjoint half-strips. The finite ends of bounded clipped arcs cannot coincide. An invertible affine inverse then takes this collection to another collection of proper chains.

We use the following weight for an individual chain:
- a line has weight 1;
- a one-bend chain has weight 2;
- a three-piece (two-bend) chain lying on the boundary of a convex set has weight \(b\);
- every remaining chain has weight equal to its number of straight pieces.

Call the third type convex. A line in general position meets a convex chain at at most two points, so the assigned weight bounds the number of transverse intersections with any generic test line. It also bounds them for each other type. All weights are preserved by invertible affine transformations.

There is one useful geometric fact about clipping. If a resulting component uses exactly one old straight piece and has two finite new endpoints, those endpoints must lie on different positive axes: a straight piece cannot enter and leave the open quadrant through the same coordinate line. After adding its two rays, the resulting three-piece chain is convex. Indeed if its endpoints are \((a,0)\) and \((0,c)\), the chain is part of the boundary of the intersection of \(x\le a,\ y\le c,\ x/a+y/c\le1\). The same one-piece argument yields a one-bend chain if precisely one finite endpoint is created, and a line if neither is created.

## 4. A single inverse layer multiplies weight by at most \(b\)

First let the incoming chain have weight equal to its ordinary number \(e\) of pieces. This covers all chains except the discounted convex type. Intersect each old straight piece with \(Q\). Convexity of the quadrant means it can appear in at most one clipped component. If a clipped component uses \(s\) old pieces it contains at most \(s-1\) old bends and may gain at most two new bends from the axis extensions. For \(s\ge2\) its resulting weight is at most \(s+2\le b s\). For \(s=1\) the preceding geometric fact gives resulting weight at most \(b\), since \(b>2\). Summing over the disjoint sets of contributing old pieces bounds the total child weight by \(be\).

Now let the incoming chain be a convex three-piece chain, of weight \(b\). At most three nonempty components appear on clipping to \(Q\), and there are at most four positive-axis crossings altogether: each coordinate line meets the convex chain at at most two points under the genericity assumption. If there are three components, each must use exactly one old piece. Each component has two ends. At most four finite boundary ends can have been created, so the two original unbounded ends must both survive. They belong to the two outer components in chain order; both are one-bend chains, while the central component is a convex three-piece chain. Total weight is at most \(2+2+b=b^2\).

If there are two components, either each uses one old piece (weight at most \(2b\)), or one uses two old pieces and the other one old piece (weight at most \(4+b=b^2\)). They cannot both use two old pieces. If there is one component, its number of pieces after extension is at most five, also less than \(b^2\). Empty intersections contribute zero. This proves the claimed weight multiplication for the discounted type and hence for any finite collection.

Consider now any scalar affine output after \(l\) width-two hidden layers. Starting with its zero line in the last hidden coordinate plane, apply the preceding inverse operation \(l\) times, inverting each intervening affine map between planar hidden layers. At the final step the actual first-layer affine map is an affine map from the scalar input into the plane, so it traces a line instead of requiring a planar affine inverse. Starting weight 1 and the weight bound show that the last collection has total weight at most \(b^l\). Intersecting with the line traced by the first-layer affine map gives at most \(b^l\) strict zero crossings.

The generic assumptions cause no loss for counting strict crossings. Choose the output affine line generically. Once the contour at a layer is fixed, an independently chosen generic invertible affine change of coordinates avoids its finitely many vertices on the axes, the origin on its pieces, axis-overlap, and parallelism of pieces with the axes. Such changes are dense, because each excluded equality is a nontrivial polynomial condition in the affine parameters (or in the inverse affine parameters). Proceed in backward order, then choose the first-layer affine input line generically to avoid vertices and overlaps. Any finite set of strict zero crossings of the original network can be witnessed by disjoint pairs of scalar inputs with opposite signs. The signs at all these finitely many inputs persist under sufficiently small perturbations by continuity in the parameters. Approximate the original parameters by the dense generic choices in this order, preserving those signs. The generic count therefore bounds the original count. For a constant or degenerate output there are no additional strict crossings to count. At \(l=0\) a scalar affine function has at most one.

Finally, at hidden layer \(j\), each of the two preactivations is a scalar affine output of the \(j-1\) preceding width-two hidden layers. A new partition point in the interior of a preceding nonconstant or constant affine interval arises only when a nonconstant affine preactivation crosses zero there. A preactivation identically zero there makes no new partition point. Zeros at existing endpoints do not create new ones either. Thus each hidden layer introduces at most \(2b^{j-1}\) new full-dimensional activation interval boundaries, even in a degenerate network. Summing from \(j=1\) to \(L\) gives (1). The actual scalar function may merge adjacent intervals, which only lowers its region count.

## 5. Prior work and scope

The named contradictory formula is in the directly checked [Holstermann, arXiv:2306.00145v1](https://arxiv.org/pdf/2306.00145v1), Theorem 1.8 and proof in Section 2.1. The arXiv abstract records v1 as the latest revision. Its one-layer width-two construction remains a valid lower construction; the invalid upper claim is what the five-branch example disproves. The older upper bound of [Serra, Tjandraatmadja, Ramalingam, ICML 2018](https://proceedings.mlr.press/v80/serra18b/serra18b.pdf), Theorem 1, specializes to \(3^L\); their Theorem 7 exact result assumes every hidden width is at least three. They should not be attributed the erroneous width-two claim. The direct [Goujon, Etemadi, Unser, J. Comput. Appl. Math. 441 (2024), 115667](https://bigwww.epfl.ch/publications/goujon2401.pdf), Theorem 2 and Eq. (18), gives the same \(3^L\) general upper specialization. [Nearly-tight bounds, arXiv:1810.13192](https://arxiv.org/pdf/1810.13192), Theorem 3 and Appendix E, uses one-layer zigzag grouping, not the general two-layer five-branch construction. Its width-two one-dimensional upper in Eq. (32)–(35) uses the usual capacity three per nonconstant interval; the paper's stated tightness of the lower construction in dimension one does not hold for width-two compositions.

Current search on 2026-12-30 covered exact width-two/scalar-input region counts, Holstermann Theorem 1.8 corrections, narrow architectures, and GitHub. Recent primary geometry papers study other dimensions, random weights or general upper bounds. The October 2026 [narrow-network fractal-gadget paper](https://arxiv.org/abs/2610.06092) studies a different question and an iterated two-branch construction; we make no verification-complexity claim. No equal corrected base or region-count bound was found in the accessible direct sources. This is a deliberately bounded novelty claim, not a proof of absence from all literature.

The rate in (1) is not matched exactly. Neither the five-branch construction nor the inverse-contour estimate measures learning ability, training, numerical implementation costs, or real GPU throughput.

## 6. Reproduction

Run `bash replay.sh` from this directory. The standard-library-only verifier checks actual rational branch endpoints, compositions and literal hidden-layer folding. It also checks the geometric weight budget on rational polygonal clipping cases, including affine images of the discounted convex three-piece chain and explicit extremal transition configurations. These finite controls supplement the all-depth proof; they do not replace it.
