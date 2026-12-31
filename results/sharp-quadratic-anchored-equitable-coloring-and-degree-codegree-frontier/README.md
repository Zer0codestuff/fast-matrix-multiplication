# Sharp quadratic anchored equitable coloring and the joint degeneracy/codegree frontier

## 1. Statements and current prior

All graphs below are finite and simple. An equitable q-coloring is a proper coloring with q (possibly empty) color classes of sizes floor(n/q) or ceil(n/q). Let chi_eq be the least q admitting such a coloring and chi_eq^* the least q such that every integer q' ≥ q admits one. Write alpha_v for the largest size of an independent set containing v, a=min_v alpha_v, and L=max{omega,ceil((n+1)/(a+1))}. Let the degeneracy be the minimum d for which every nonempty subgraph has a vertex of degree at most d. Let mu be the maximum cardinality of a common open neighborhood of two distinct vertices (zero if there is no pair).

**Theorem 1 (sharp exponent for the anchored problem).** For every integer d≥1 and q≥64(d+1)^2, let G be d-degenerate and let w_0,...,w_{d-1} be its d largest-degree vertices, with arbitrary tie breaking. If G has disjoint independent sets I_0,...,I_{d-1} of sizes floor((n+j)/q) for j=0,...,d-1 whose union contains those d vertices, then G is equitably q-colorable. If n<d the conclusion is trivial in this range. Conversely, for every d≥7 there is a connected chordal graph of degeneracy d with those exact independent-set witnesses at every q in the integer interval

    2d ≤ q ≤ floor((d+1)^2/4)−1

but with no equitable q-coloring at any such q. Consequently the least universally sufficient threshold as a function of d for this supplied-witness criterion has order Theta(d^2). In particular, polynomial is possible, linear is not. The claim is about the existence of the stated witnesses implying colorability, not an algorithm for finding them.

**Theorem 2 (all four parameter scales).** Fix positive integers d, ell, M, D with ell≥d+1. Over all graphs of degeneracy at most d, local independent-set parameter ceil((n+1)/(a+1))≤ell, pairwise codegree at most M, and maximum degree at most D, set

    E = min{D+1, d ell, ell+M}.

The supremum of chi_eq and the supremum of chi_eq^* both lie between E/16 and 64 E. The lower bound is realized by connected chordal graphs. The upper bound holds for every graph satisfying the four inequalities, and all q≥min{D+1,64 d ell,64(ell+M)} admit equitable colorings. If M=0, every graph under consideration has maximum degree at most one, so the two suprema are at most two and equal two when an edge is allowed. Edgeless graphs are trivial.

In particular, for every nonempty block graph,

    L ≤ chi_eq ≤ chi_eq^* ≤ 62 L.                                  (1)

Here a block graph is one whose blocks are cliques; forests and disconnected block graphs are included. Thus the absence of an absolute additive gap does not imply failure of an absolute multiplicative bound.

**Prior scope.** Cranston and Mahmoud, *Equitably Coloring Planar and Outerplanar Graphs*, [arXiv:2509.16123v3](https://arxiv.org/html/2509.16123v3), revised December 21, 2026, give exactly the supplied-witness hypothesis of Theorem 1 with threshold (2d+5)3^(d−1), d≥3. Their §2 Question 4 asks for a polynomial threshold, possibly linear. They also show that d−1 supplied witnesses do not suffice in general. Our upper stops considerably earlier than their exponential equitable-forest partition. The lower construction in §3 shows why no linear threshold for their original d-witness condition can work. This directly answers both alternatives of Question 4 up to an absolute factor, not the best leading constant. Their independent-set witness idea and the use of degree obstructions are credited as prior.

Lauri, *A disproof of a gap-one conjecture for the equitable chromatic number of block graphs*, [arXiv:2608.14517v1](https://arxiv.org/html/2608.14517v1), August 14, 2026, refutes the 2024 additive gap-one conjecture with an unbounded additive gap. The concluding question asks for an absolute multiplicative bound on connected block graphs (same L as above). Equation (1) gives a positive answer for the entire class. Their construction already proves that the ratio can exceed one, and their argument using distinct colors of adjacent anchors and limited independent-set support is a prior obstruction. The sharp leading ratio for block graphs is not asserted here. Cranston and Mahmoud prove stronger exact feasibility results for outerplanar graphs with q≥6; the present theorem neither replaces nor improves that special case.

We invoke as black boxes two classical results. Kostochka, Nakprasit and Pemmaraju, *On equitable coloring of d-degenerate graphs*, SIAM Journal on Discrete Mathematics 19(1), 83–95 (2005), [author copy](https://kostochk.web.illinois.edu/docs/2008/sidma05np.pdf), Corollary 1, p. 91, states that a d-degenerate N-vertex graph with maximum degree at most 1+N/2 admits an equitable k-coloring for every k≥62d. We use exactly that corollary; their Theorem 2 already gives an O(d)-factor approximation relative to an existing optimum. The new results here concern sharp sufficient *local parameters* and the specified witness threshold. We also use the Hajnal–Szemerédi theorem for the ordinary maximum degree plus one upper bound. These are ordinary proper equitable colorings, not list/DP colorings. The very recent Wu–Peng [Hexagon:2612.01698v1](https://hexagonmath.org/2612.01698v1) Ore-degree theorem addresses a different degree-sum promise. Marashdeh [arXiv:2609.25041v1](https://arxiv.org/abs/2609.25041), on the square-root law for large order relative to maximum degree and chromatic number, is likewise a different joint regime. Targeted current arXiv, Hexagon and GitHub searches for the exact anchored polynomial threshold, block multiplicative question and degree/codegree/local-independent-set profile found no equal-scope result.

## 2. Upper bound for the anchored criterion

Take q≥64(d+1)^2. If n≤q, distinct singleton colors (and empty colors if needed) finish. Otherwise n>q. Let b_j=floor((n+j)/q) for 0≤j<q. These are precisely a multiset of q equitable class sizes with sum n; every b_j≤ceil(n/q)≤2n/q.

Remove the d supplied independent sets, reserving their distinct colors. The union contains the d largest-degree vertices; there is no requirement that I_j contain exactly one specified anchor. A remaining vertex v has original degree at most the (d+1)-st largest original degree.

Here is a bound on this degree that uses d-degeneracy once. If H is any set of d+1 vertices, the common open neighborhood of all of H has size at most d. Otherwise H and d+1 vertices in that common neighborhood form a K_{d+1,d+1} subgraph, which has minimum degree d+1. The two sides are disjoint because open neighborhoods exclude the vertex itself. Equivalently, the union of the d+1 sets V(G) minus N(w), w∈H, has size at least n−d. Use H consisting of the d+1 highest-degree vertices. Each of these d+1 complement sets has size at most n−delta_{d+1}, where delta_{d+1} is the (d+1)-st largest degree. Hence

    n−delta_{d+1} ≥ (n−d)/(d+1).                                 (2)

Every vertex not removed in the supplied d classes has at least (n−d)/(d+1)−1 original nonneighbors other than itself. Continue removing classes, using the next b_j in order. As long as the remaining graph G_j has a vertex of degree greater than n/3 (threshold in terms of original n), take a maximum-degree vertex v. We show that it can be placed in an independent set of exactly b_j vertices in G_j.

Only 3d additional high-degree deletion steps could have occurred: each such step removes a vertex incident in its current graph to more than n/3 edges, and these charged edge sets are disjoint across the steps. A d-degenerate graph has at most dn edges. Therefore fewer than 3d such steps can occur. At every attempted next step the total number of preceding deleted classes is at most 4d. They removed at most 4d ceil(n/q)≤8dn/q≤n/(8(d+1)) vertices. By (2), and since n>64(d+1)^2≥2d, the number of nonneighbors of v other than itself in G_j is at least

    (n−d)/(d+1)−1−8dn/q
        ≥ 3n/(8(d+1))−1
        ≥ n/(4(d+1)).

Every induced subgraph of a d-degenerate graph is (d+1)-colorable by removing a minimum-degree vertex recursively and using a free color in reverse order. Thus the nonneighbors contain an independent set of cardinality at least n/[4(d+1)^2]. Adding v or truncating this independent set gives a class of size b_j, since b_j≤2n/q≤n/[32(d+1)^2]. This proves every greedy deletion is legitimate, including the first after the supplied classes. It also proves termination with maximum remaining degree at most n/3 by the disjoint edge charge.

At termination the remaining order n' is at least n−8dn/q≥2n/3. Its maximum degree is at most n/3≤n'/2, its degeneracy is at most d, and the number q' of unused colors satisfies q'≥q−4d≥62d. Kostochka–Nakprasit–Pemmaraju Corollary 1 supplies an equitable q'-coloring of the remaining graph. Its multiset of class sizes is exactly the unused part of the original multiset: the unused b_j still differ by at most one and sum to n'. Combining every reserved color with the residual coloring gives an equitable q-coloring of G. No divisibility adjustment or search for the first supplied classes is needed.

## 3. Quadratic lower bound for the same criterion

Fix d≥7. Define

    r=floor((d+1)/2), B=r(d−r+1)=floor((d+1)^2/4),
    R=d+1, m=r(d−r)R.

Start with a clique H={w,h_1,...,h_d} of size d+1. For each i, create a private independent set A_i of m vertices. Every vertex of A_i is joined to exactly H minus {h_i}. No other edges are incident to it.

Read h_1,...,h_d cyclically. For each of the d cyclic intervals J of r−1 anchors, create R disjoint r-cliques. Each of their vertices is adjacent to exactly H minus ({w} union J), besides the other vertices of its own clique. There are no edges between different external groups, including the A_i. Call the union of the r-cliques Z. It has drR vertices. Each h_i belongs to precisely r−1 of the cyclic intervals. The graph is connected, since every outside group has a nonempty neighborhood in H. Removing the outside vertices first, and then the clique H, is a perfect elimination ordering: each outside vertex initially has d neighbors (all pairwise adjacent, either in H or its own external clique), and later has no more. Thus the graph is chordal and has degeneracy exactly d because it contains H.

The full order is

    n=d+1+d m+d r R=d+1+d R B.                                  (3)

Among the other vertices, w has exactly drR nonneighbors, all of Z. Each h_i has exactly m+r(r−1)R=r(d−1)R nonneighbors, comprising its private bank and the r-cliques whose cyclic interval contains it. This is strictly fewer, by rR, than the number of nonneighbors of w. All outside vertices have degree exactly d. The degree of w is d+dm>d. It follows that the top d vertices by degree are exactly h_1,...,h_d, irrespective of how ties among them are broken.

For each i, the set {h_i} union A_i is independent, has size m+1, and is disjoint from the other d−1 such sets. From (3), n≤2d(m+1), since rR≤m and d+1≤2d. So for every integer q≥2d, ceil(n/q)≤m+1. One can choose inside each of these d independent sets the specified size b_j=floor((n+j)/q), keeping its anchor; these sizes are all positive for q within our asserted interval. This is the exact supplied-witness hypothesis, not a fractional certificate.

On the other hand, an independent set through w cannot include another vertex of H or any private bank vertex. It can include at most one vertex of each of the dR distinct external r-cliques. Their chosen representatives are pairwise nonadjacent and nonadjacent to w, so

    alpha_w=dR+1.                                                 (4)

For R=d+1, n−(B−1)(dR+2)=dR+d+3−2B≥0. Indeed B≤(d+1)^2/4, and d(d+1)+d+3 exceeds (d+1)^2/2. For every q≤B−1 we consequently have floor(n/q)≥dR+2. No equitable q-color-class containing w exists, by (4). Finally B−1≥2d for every d≥7 (check d=7 and 8, then both parity subsequences increase their difference). This proves the claimed nonempty interval of counterexamples and the quadratic lower bound. It also proves that the obstruction is possible for chordal graphs, not merely arbitrary degenerate graphs.

## 4. Upper bound from local independent-set size, degeneracy and codegree

Use d, ell, M, D as in Theorem 2 and a=min_v alpha_v. The Hajnal–Szemerédi theorem already handles any q≥D+1. We prove that every q satisfying either q≥64d ell or q≥64(ell+M) is sufficient. There is nothing to prove if n≤q.

Call a vertex large if its original degree is greater than n/3. Let h be their number. Since the total degree sum is at most 2dn,

    h<6d.                                                         (5)

There is a stronger second bound when n≥15M. If there are six large vertices, the union of their open neighborhoods has cardinality at least the sum of their six sizes minus the sum of their fifteen pair intersection sizes. This elementary inequality follows vertex by vertex: a vertex with membership multiplicity u contributes u−binom(u,2)≤1 for u≥1, and zero otherwise. The six sizes sum to more than 2n, and each intersection has size at most M. The union thus has size greater than 2n−15M≥n, which is impossible. Consequently,

    n≥15M implies h≤5.                                          (6)

If q≥64d ell, (5) gives q≥8h ell. If q≥64(ell+M) and n>q, then n>15M and (6) again gives q≥8h ell. In both cases q≥64ell, and q−h≥62d, from ell≥d+1 together with (5) or (6) respectively.

Reserve one color class per large vertex. Choose their required sizes as the first h sizes b_j=floor((n+j)/q), as in §2. For each of the h vertices, start with an independent set through that vertex of size at least a. Discard all other designated large vertices and all previously reserved vertices. The number discarded is at most (j−1)ceil(n/q)+h if this is the j-th such class, numbered from one. The bound ell on the local parameter gives a≥(n+1)/ell−1≥n/(2ell), because n>q≥64ell. Moreover,

    h ceil(n/q)+h ≤ 3hn/q ≤ 3n/(8ell) < n/(2ell) ≤ a.

There are therefore enough remaining vertices in the independent set to choose the exact required class, retaining its anchor. Distinct reserved sets are disjoint by construction. The total number of reserved vertices is at most 2hn/q≤n/4 (as q≥8h ell≥8h). The residual graph has order n'≥3n/4, maximum degree at most n/3≤n'/2 and q−h≥62d remaining colors. The same KNP corollary and the same exact class-size argument as in §2 finish the proof. This includes the h=0 case directly.

For a nonempty block graph with an edge, its degeneracy is exactly omega−1: successively removing a non-cut vertex of a leaf block gives the upper bound, and a maximum clique gives the lower bound. Pairwise codegrees are at most max{1,omega−2}≤omega. For adjacent vertices all common neighbors belong to their common block, otherwise a triangle would occur outside that block. For nonadjacent vertices two common neighbors would give a 4-cycle; every cycle of a block graph belongs to a single block and its vertices are then pairwise adjacent, a contradiction. Hence we may set d=omega−1, ell=L, and M=max{1,omega−2}. For any q≥62 L with n>q, we have n>15M, h≤5, q≥8h ell, q≥64ell is unnecessary (q≥2ell is sufficient for a≥n/(2ell)), and q−h≥62(omega−1)=62d. All other inequalities in the preceding construction remain valid, yielding (1). The edgeless case is immediate. The lower bound L is necessary for ordinary equitable coloring: the smallest class size cannot exceed a, so n≤q(a+1)−1 by choosing a vertex whose maximum independent set has size a; also q≥omega.

## 5. Matching worst-case lower bound for every four-parameter profile

The inequalities in Theorem 2 describe a supremum over all graph orders, with upper bounds on the displayed parameters, not a requirement that every upper bound be attained exactly. This distinction matters near small parameter values. We now construct one connected chordal graph for every allowed parameter profile, attaining at least E/16 colors.

If E≤8ell, take a star with t=min{D,2ell−2} leaves. It has degeneracy one, maximum degree t, codegree at most one, and its center has alpha=1. Hence its local parameter is ceil((t+2)/2)≤ell. The center must be alone in its color class, so an equitable coloring needs at least ceil((t+2)/2)≥(1/2)min{D+1,ell}≥E/16 colors.

Suppose E>8ell. Then d≥9, D≥E−1, M≥E−ell>7E/8, and ell≥d+1. Define

    p=d, a_0=floor(E/4),
    b=max{0,ceil((p+a_0+1−2ell)/(ell−1))}.

Create a p-clique Q, an independent set A of a_0 vertices all adjacent to every vertex of Q, and b leaves all attached solely to a distinguished vertex x of A. This is a connected chordal graph: remove leaves, then A vertices (each with neighborhood Q), then Q. Its degeneracy is exactly p, its maximum degree is max{p−1+a_0,p+b}, and its maximum common-neighbor count is at most max{p+a_0−2,p,1}. Here a_0≤d ell/4, so b≤d; explicitly the numerator p+a_0+1−2ell is at most d(ell−1), as ell≥10. Also p<ell<E/8 and a_0≤E/4, so the degree and codegree bounds are at most D and M. This verifies the actual parameter constraints rather than merely bounding the number of graph vertices.

The graph order is N=p+a_0+b. Every Q vertex is in an independent set of size precisely b+1 at most: the remaining Q and all of A are its neighbors, while all b leaves are nonneighbors. Every vertex of A can use all of A (size a_0≥b+1), and every leaf can use the leaves and any Q vertex. Thus min_v alpha_v=b+1. By the definition of b, N+1≤ell(b+2), proving the local parameter bound. In any proper coloring the p vertices of Q have pairwise distinct colors. The union of these p classes can contain no A vertex and therefore at most b further vertices. In an equitable q-coloring it follows that

    p(floor(N/q)−1) ≤ b,
    q > N/(floor(b/p)+2) ≥ N/3 ≥ a_0/3.

Since E>8ell≥80, a_0=floor(E/4)≥E/5. Thus q>E/15, stronger than E/16. This proves the full lower bound, including both the d ell and the ell+M mixed scales. This is a single connected chordal example; no disconnected padding or unbounded graph order is hidden in the argument. As chi_eq^*≥chi_eq, the threshold lower bound follows. Theorem 2 is complete.

Note the distinction between §§3 and 5. The latter forces a shortage shared by distinct colors; the former makes only the (d+1)-st highest-degree vertex short of independent-set room, even though its d slightly higher-degree neighbors each have a large, disjoint reserved class. The latter issue is invisible to the prescribed top-d certificate until the quadratic color scale.

## 6. Exact checks and limitations

The accompanying integer-only verifier checks literal finite graph degrees, codegrees, degeneracy and independent-set witnesses, including the actual cyclic-interval construction and strong lower obstruction for representative d, arithmetic profiles at substantially larger d, the four-parameter split-clique/leaf construction over all branches, and nontrivial reserved-class decompositions on large block graphs. Small graph enumeration computes exact independent-set maxima and equitable colorability directly. The large arithmetic controls test the displayed rounding, edge-debit and residual-degree inequalities, not a substitute for their proofs. No implementation-time, GPU, LLM or physical scheduling claim is made. The classical equitable-coloring theorems are cited as prior, not re-proved by finite checks.
