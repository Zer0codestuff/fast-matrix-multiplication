# Near-full vertex-deleted color-refinement decks cannot recognize connectedness

Immutable mathematical research checkpoint, 2026-12-30. Abstract finite simple graph invariant theorem only; no graph reconstruction software, actual graph data, GNN implementation/model extraction, or hardware claim.

## 1. Statement and current direct prior

For a finite simple graph K, let CR(K) denote the stable one-dimensional color-refinement invariant (the multiset of stable vertex colors, using consistent color names across graphs). Let

    D_CR(K) = multiset { CR(K-v) : v in V(K) }.

For two n-vertex graphs define b_CR(G,H) as the multiset intersection cardinality of D_CR(G) and D_CR(H), equivalently the maximum number of disjoint matching pairs of vertex-deleted cards that are CR-equivalent.

**Theorem.** For every odd prime power q>=3 there are finite simple graphs G,H of order

    n = q^3 + 2 q^2 + 2 q + 2

such that

* G is connected, in fact every vertex deletion of G is connected;
* H is disconnected, and every vertex deletion of H is disconnected;
* their exact common CR-card count is

      b_CR(G,H) = q^2(q-1) = n - (3q^2+2q+2).

Thus, on infinitely many orders, connectedness cannot be recognized even from an arbitrary collection of n-O(n^(2/3)) vertex-deleted color-refinement cards. In particular NO fixed fraction alpha<1 of the cards suffices in general, however close alpha is to one. The two graphs also have identical degree sequences and identical two-round color-refinement histograms, but their three-round color histograms differ. Hence such a near-full partial deck does not determine even the original three-round color invariant. We prove an exact overlap for our explicit family, NOT an optimal additive missing-card threshold for arbitrary graphs.

**Complementary universal bound.** For any connected n-vertex graph G and any disconnected H, n>=3, consider an arbitrary matching of CR-equivalent vertex-deleted cards. Let b be the number of these pairs whose deletion in G is not a cut vertex (so the G card is connected), and r=n-b. Then

    r >= sqrt((n-1)/2).

In particular for 2-connected G this bounds the entire multiset overlap by n-Omega(sqrt(n)). Our construction is in this 2-connected regime and has deficit O(n^(2/3)); the remaining exponent gap is explicitly open, even there. We do not claim a comparable universal bound with no restriction on the connectivity of matched cards.

**Direct primary prior and precise open question.** Bowler, Brown, Fenner and Myrvold, *Recognizing Connectedness From Vertex-Deleted Subgraphs*, J. Graph Theory 67 (2011) 285–299, DOI https://doi.org/10.1002/jgt.20531, prove for ISOMORPHISM cards that a connected and disconnected n-vertex graph have at most floor(n/2)+1 common cards. Arvind, Köbler and Verbitsky, *On the expressibility of the reconstructional color refinement*, Theoretical Computer Science 1047 (2025) 115321, https://doi.org/10.1016/j.tcs.2025.115321, full direct https://www.sciencedirect.com/science/article/pii/S0304397525002592, also arXiv https://arxiv.org/abs/2406.09351, prove full D_CR determines connectedness. Their Section 1 immediately following Corollary 3 explicitly leaves open whether the partial-card or smaller-card connectedness results extend when cards are only considered up to CR-equivalence. Our theorem disproves the fixed-linear-fraction direction in a strong asymptotic sense. It does not answer their distinct question about the entire D_CR determining the original CR, or their smaller-card (all k-subsets) question.

Current primary searches before and after the proof (arXiv, 2025–26, GitHub, aiXiv/Hexagon) for partial CR deck connectedness, CR-equivalent common cards, generalized-quadrangle switching, and reconstructional color refinement found the cited open question, but no equal-scope separation. A search negative is not proof of absence. We use only elementary symplectic projective geometry, not an external existence or classification theorem. The underlying symplectic graph is classical; the new mechanism is matching its vertex-deleted equitable quotient at a much smaller multiplicity and performing a single cross-component switch that is invisible on almost every deletion.

## 2. A symplectic projective graph with a two-cell deletion quotient

Let F be the field of order q. On F^4 write

    <x,y> = x_1 y_2 - x_2 y_1 + x_3 y_4 - x_4 y_3.

This is nondegenerate: if x pairs to zero with every basis vector then x=0. It is alternating, so every vector pairs to zero with itself. Let L have as vertices the one-dimensional subspaces of F^4. Distinct vertices are adjacent exactly when their representatives pair to zero, a rule independent of representatives. This is a finite simple undirected graph. Put

    m = (q^4-1)/(q-1) = q^3+q^2+q+1,
    d = q(q+1).

There are m vertices, by grouping all nonzero vectors into classes of q-1 scalar multiples. Each vertex p has an orthogonal three-dimensional subspace p^perp, with q^2+q+1 one-dimensional subspaces including p. Thus its degree is d.

For distinct p,r, their orthogonal subspaces intersect in dimension two, since the two independent linear functionals are given by nondegeneracy and the independence of their representing lines. This intersection has q+1 lines. If p,r are adjacent it contains p and r, giving q-1 common neighbors. If nonadjacent it contains neither, giving q+1 common neighbors. In particular L is connected (any nonadjacent pair has a common neighbor), every L-v is connected (at least q remaining common neighbors for any nonadjacent pair), and each edge has q-1>=2 common neighbors, at least one of which remains after a single vertex deletion not removing its endpoints.

For every v in L partition L-v into its former neighbors A_v and former nonneighbors B_v, with v removed from both. The sizes are

    |A_v| = q(q+1),     |B_v| = q^3.

A vertex in A_v has degree d-1 in L-v; q-1 neighbors in A_v by the adjacent-pair count, and hence q^2 in B_v. A vertex in B_v has degree d; q+1 neighbors in A_v by the nonadjacent-pair count, and hence q^2-1 in B_v. This is an equitable partition, with the same quotient at every deletion:

                 to A_v       to B_v
       A_v         q-1           q^2
       B_v         q+1           q^2-1 .                  (1)

Here equitable means that the indicated counts are literal for every individual vertex of the corresponding cell. It follows by induction from the definition of color refinement that CR(L-v) has exactly these two stable classes, since their degrees differ.

## 3. A much smaller graph with the identical quotient

Let S consist of a low cell A_0 of q+1 vertices and a high cell B_0 of q^2 vertices. Put a complete graph on B_0, put the complete graph minus a perfect matching on A_0 (the matching exists because q is odd), and put every possible cross edge. It is connected, as is every S-w. Each low vertex has q-1 low and q^2 high neighbors; each high vertex has q+1 low and q^2-1 high neighbors. Thus its equitable quotient is exactly (1), with class sizes divided by q compared with L-v.

Put H=L disjoint-union S, so

    |S| = q^2+q+1,          |H| = m+|S| = n.

Every H-v with v in L has the same stable CR invariant, call it tau: its two cells are A_v union A_0 and B_v union B_0, both with quotient (1). Their respective sizes are (q+1)^2 and q^2(q+1). Every H-w with w in S instead has the intact d-regular connected component L. In particular it has vertices of the stable CR color rho_d of a d-regular graph, the color that recursively sees only d-regular colors forever. For w in A_0 or B_0, there is also a vertex of degree d-2 in H-w: w has at least one low neighbor in S and deletion lowers that low vertex's degree by one. Thus such a card cannot have invariant tau (whose degrees are just d-1,d).

## 4. A switch invisible on almost all cards, and exact overlap

Choose any edge ab of L and any edge ce of the high clique B_0. In H remove the two edges ab,ce and add the two cross-component edges ac,be; call the resulting graph G. All choices of distinct endpoints are as stated (a,b in L; c,e in B_0). The switch is elementary and preserves every vertex degree. Since L-ab and S-ce are connected and the cross edges join them, G is connected.

In fact all vertex deletions of G are connected. If we delete a vertex v in L, then L-v with ab deleted if present remains connected: L-v is connected as above, and if ab survives it has a third common neighbor among the at least q-1 original common neighbors, so it is on a triangle in L-v. The other S-ce remains connected, and at least one cross edge survives. If we delete a vertex in S, then S-w with ce deleted if present is connected, since every remaining low vertex is joined to all remaining high vertices and both cells are nonempty; the exceptional missing edge ce is within the high cell. The other L-ab is connected and at least one cross edge survives. In contrast every H card is disconnected, because both components L,S are large and remain nonempty.

Call v in L safe if v is outside N_L(a) union N_L(b). In particular safe v is not a,b, because ab is an edge. For each safe v all four switch endpoints belonged to the high cell B_v union B_0 before the switch. Four literal per-vertex within-cell counts are preserved by deleting the two high-high edges and inserting the two high-high edges. Every other adjacency is unchanged. Hence G-v has exactly the same two-cell equitable quotient and sizes (1) as H-v. Since the cell degrees differ, uniform initialization distinguishes the two cells in one round; all further CR colors are determined by the common quotient. Thus CR(G-v)=tau=CR(H-v).

There are exactly

    m - |N_L(a) union N_L(b)| = m - (2d-(q-1))
      = q^3-q^2 = q^2(q-1)                               (2)

safe vertices, using the adjacent-pair common-neighbor count.

We now show this is the EXACT common-card count, not merely a sufficient collection of matched cards.

**No H card deleted in S can match any G card.** As proved above, every G card is connected. Every G card contains a vertex of degree at most d-1 (among its many low vertices or because of the removed vertex). In any connected finite graph K with a vertex of degree not d, no vertex can have the stable CR color rho_d: at a shortest distance t to a non-d vertex, the color after t+1 rounds records the deviation, by simple induction along that shortest path. Thus every G card lacks rho_d, which every H card deleted in S possesses. The claim follows. This argument uses only the definition of stable color refinement, not a reconstruction algorithm.

**No G card deleted in S has invariant tau.** The degrees are unchanged from H in the whole graph. Deleting a low or high vertex of S still lowers the degree of at least one other low vertex to d-2, since the switch changed only high-high edges in S and high-high cross edges. This is incompatible with tau.

**Unsafe deletions in L.** Fix v in L first distinct from a,b, and suppose v is adjacent to a in L. (The case where v is adjacent to b is symmetric.) Deleting v does not remove any of the switch edges. Relative to H-v, the low/high partition by degrees in G-v is literally unchanged, because the whole switch preserves degrees and v's neighborhood is unchanged. In that partition a is low, c is high, and e is high. The vertex c loses the high neighbor e and gains a low neighbor a, so c now has exactly q+2 low neighbors rather than q+1. If v is adjacent to b as well this does not change the conclusion. Thus already the two-round CR histogram differs from tau, where every high vertex has precisely q+1 low neighbors.

For v=a, the vertex c newly has degree d-1 in G-a because ac was added, whereas it was high in H-a. Every original low vertex of S still exists and has degree d-1 in G-a (a was never its neighbor). Each such low vertex has q-1 other original low neighbors and now c as one more low neighbor, a total of q, contrary to tau's q-1. Thus G-a is not of invariant tau. The case v=b is identical, replacing c by e. All unsafe cases are exhausted.

Thus tau is the only possible common CR invariant, it occurs on exactly the safe cards of G, and on all m cards of H deleted in L. Their multiset intersection has precisely the count (2). Since n=m+q^2+q+1, the missing-card count is 3q^2+2q+2<=4q^2<=4n^(2/3), q>=3. For any fixed alpha<1, along sufficiently large odd primes this count exceeds alpha n, disproving recognition from that fixed fraction of arbitrary partial CR cards. This does not claim that deleting, e.g., one card from the full CR deck suffices or fails; the optimal additive deficit remains open.

## 5. A universal square-root missing-card bound for connected matched cards

Here we use the elementary universal-cover relationship between stable colors of connected graphs, as established in Arvind–Köbler–Verbitsky 2025, Lemmas 6 and 8–9 (direct official primary link in Section 1). We restate precisely the needed facts:

* Write K ~ L (CR-similar) if their SETS of stable colors coincide, disregarding multiplicities. For connected graphs, sharing even one stable color implies CR-similarity: the rooted universal cover at that color determines the same set of rooted cover types everywhere in a connected graph.
* Neither a connected graph and its proper nonempty subgraph, nor two connected graphs simultaneously CR-similar to proper subgraphs of each other, can be CR-similar as just described. One can see the latter by choosing D greater than both diameters. The maximum number of vertices in any depth-D nonbacktracking-walk universal-cover tree of a connected graph strictly exceeds the corresponding maximum for a nonempty proper subgraph: choose a vertex maximizing the smaller maximum and a walk to an omitted edge in the larger graph. The walk can be chosen nonbacktracking and length at most D. Each smaller nonbacktracking cover tree embeds as a proper subtree of the larger one. Hence mutual strict decreases are impossible.
* If K is connected and CR-equivalent to a disjoint union of graphs H_i, every nonempty connected component H_i is CR-similar to K by the first fact.

There is also a simple multiplicity consequence that we give explicitly. For two CR-similar connected graphs, their normalized stable color-class sizes are identical. Indeed every stable color determines its neighbor multiplicities m_ij to every other stable color under the common color names. For an adjacent pair of distinct color classes these satisfy the exact balance |C_i|m_ij=|C_j|m_ji. Both multiplicities are positive for such classes. The graph on color classes joining adjacent distinct classes is connected (unless there is only one class, which is trivial), so all class-size ratios are forced by these balances up to one common scale. Normalizing total size proves the claim. It follows in particular that same-order connected CR-similar graphs are CR-equivalent, and the proportions of every ordinary degree value agree even for different orders.

Now let G connected and H disconnected, with an arbitrary matching of CR-equivalent cards, and denote by X the b deleted vertices in G whose cards in this matching are connected. If b=0 the bound is immediate.

**All their matched deletions in H lie in one component H_1.** Suppose instead there are matched deletions u,v in different connected components H_i,H_j of H. The card for u is equivalent to a connected graph, so all its nonempty connected components share one universal-cover type. In particular every component of H_i-u is CR-similar to H_j. Similarly every component of H_j-v is CR-similar to H_i. If H_i,H_j are both non-singletons, choose nonempty components of these two proper subgraphs; the mutual strict-decrease obstruction above gives a contradiction. If H_i is a singleton instead, the card H-v contains this isolated vertex as well as a nonempty connected graph equivalent by hypothesis to the entire connected (n-1)-vertex G card. For n>=3 this is impossible: a connected graph on at least 2 vertices has no isolated stable color. The singleton case for H_j is identical. This proves the claim.

Set r=n-b. Since H_1 has at least b vertices, any other (nonempty) connected component H_2 has size h<=r. Every matched connected card G-v, v in X, is CR-similar to H_2, since the corresponding H deletion leaves H_2 intact. In particular all these G cards (of identical order n-1) are CR-equivalent, so all v in X have the same ordinary degree d in G: the edge count of G-v is the same for all of them, and |E(G)|-|E(G-v)| is its deleted vertex's degree. Every vertex of each such card has degree <=h-1 because H_2 is simple and degree values are determined by stable colors. If b>=2, choose for each vertex one of the matched connected-card deletions different from it, deducing maximum degree Delta(G)<=h<=r and d<=r.

If b<=r+1 or b<2, then n=b+r<=2r+1 (the b=0 case is immediate), hence r>=sqrt((n-1)/2) for n>=3. Otherwise b>r+1, so b>n/2 and b>=2. Compare two cases.

1. If the set X is independent, its b vertices each have degree d>=1 (G connected) and all their neighbors are among the r other vertices. Hence bd<=r Delta(G)<=r h<=r^2, so r^2>=b>n/2.

2. Otherwise choose an edge vw with v,w in X. Since b>r+1>=d+1, there is also a vertex z in X other than v with no edge to v. The degree of w in G-v is d-1, and the degree of z is d. In particular the card has at least one vertex of degree different from d. Every such vertex must lie among the r unmatched vertices or the at most d neighbors of v (the other matched vertices each had the same original degree d). Their count is therefore <=r+d<=2r. By proportionality of degree counts to those of H_2, a nonzero count of this kind is at least (n-1)/h, because H_2 has at least one vertex of degree different from d. Hence 2r>=(n-1)/h>=(n-1)/r, giving r^2>=(n-1)/2.

This completes the universal bound. It uses no assumptions about equal original edge counts or degree histograms of G and H, which need not survive adversarially missing cards. In the first theorem's family G is 2-connected by the explicit proof, so the two estimates apply to the same regime. The remaining gap between sqrt(n) and n^(2/3) is not claimed closed.

## 6. Original graph invariants and exact finite checks

The full original graphs G,H have identical degrees, as the switch preserved them at each vertex. Their first-round low class is A_0 (degree d-1), and all other vertices are high (degree d). The second round splits high vertices into L (zero low neighbors) and B_0 (q+1 low neighbors), and keeps A_0 as a third class. These sizes and colors agree across G,H. At the third round, a and b in G each have a neighbor in B_0 (and c,e each gain one neighbor in L), whereas no vertex of L in H has any such neighbor. Hence the original three-round CR histogram differs. Our near-full overlap consequently hides even a third-round difference, not just connectedness, from arbitrarily chosen partial CR cards.

verify.py gives literal finite prime-field controls. It enumerates projective lines canonically, checks all pairwise common-neighbor counts and equitable deletion counts, constructs the actual two switched graphs, checks every relevant card's connectivity and the unsafe witnesses, and independently counts the exact multiset intersection of stable CR signatures on small complete instances. Additional integer asymptotic controls exercise the exact formula. Independent synthetic finite graph census controls verify the universal bound for all connected/disconnected CR decks on three through seven vertices, counting only connected G cards as in Section 5. All calculations are finite integer operations; the analytical proof above handles every odd prime power. replay.sh verifies the generated evidence byte-for-byte.

We do not claim a GNN architecture, a computational complexity or practical hardware improvement, or resolution of the original Kelly–Ulam graph reconstruction conjecture. This is an expressivity obstruction for a specified *abstract* partial-invariant model. It gives a strong negative answer to the fixed-fraction partial CR-card question in Arvind–Köbler–Verbitsky 2025, dramatically separating it from exact isomorphism cards, where half plus two suffices, with a complementary universal bound in the 2-connected regime.
