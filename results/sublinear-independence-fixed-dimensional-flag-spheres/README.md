# Sublinear independence in flag spheres of every fixed dimension at least three

**Status.** Original mathematical review candidate; no external publication, no practical computing benchmark or hardware claim. The dimensions below count the dimension of the simplicial sphere, rather than one plus that dimension.

For fixed (d\ge4), let (a_d(n)) be the minimum independence number of the graph of any flag PL ((d-1))-sphere on (n) vertices. Then
[
\boxed{\lim_{n\to\infty}a_d(n)/n=0.}
]
In fact, for every connected finite simple graph (H) of girth at least six and minimum degree at least two, there is an integer (c_H) such that, for every collection (m_v\ge1) of integers indexed by (V(H)), a flag PL 3-sphere has (c_H+\sum_v m_v) vertices, contains the induced graph obtained from (H) by replacing (v) by a path on (m_v) vertices and making adjacent clusters completely adjacent, and has independence number at most
[
c_H+\alpha(H)\max_v\lceil m_v/2\rceil .
]
The constant is finite and independent of all path lengths; we do not claim a quantitative bound on it or a power-law bound in (n). This removes the linear scale in the Chudnovsky–Nevo minimum problem even at fixed (d=4), strengthening the earlier fixed-dimensional coefficient obstruction qualitatively.

## 1. Combinatorial thickening

For each (v\in V(H)), take a disjoint path (P_v) with (m_v+2) vertices, endpoint labels (L_v,R_v), and (m_v) interior vertices. Equip it with its left-to-right orientation. Choose any cyclic ordering of the neighbors of each (v) (at least two neighbors). Define a simple graph (G) by:
* retain the path edges within every (P_v);
* join every vertex of (P_u) to every vertex of (P_v) when (uv\in E(H));
* for each cyclic consecutive pair (u,w) in the ordering of (N_H(v)), add the edge (R_u L_w).

Call edges of the last kind splices. A splice joins distinct clusters at distance two in (H); their common neighbor is uniquely its center, because (H) has no triangle or square. At a degree-two center both directed consecutive pairs occur, producing two distinct splice edges. These definitions are purely finite simplicial incidences.

Write (C_v) for the cycle obtained by concatenating, in the chosen cyclic order, the neighbor paths (P_u) from left to right with the splice edges (R_u L_w). The graph induced on these neighbor clusters is exactly (C_v): any edge of (H) between two neighbors gives a triangle, and any different splice center gives a square.

Let (B) be the clique complex of (G). Its maximal simplices are exactly the tetrahedra in
[
 B=\bigcup_{uv\in E(H)} (P_u*P_v)
 \ \cup\!
 \bigcup_{v\in V(H)}\ \bigcup_{u\to w\text{ consecutive in }N_H(v)}
             (P_v*\{R_u,L_w\}),
\tag{1}
]
where the brace in the second join denotes the edge, including its faces.

Here is the complete exclusion of unintended cliques. Take a clique meeting three distinct clusters. Of the three pairs of their indices, let (j) be the number of edges of (H). If (j=0), the clique must use only endpoints, with all three adjacencies splices; these connect left endpoints to right endpoints, so cannot form a triangle. If (j=3), there is a triangle of (H). If (j=1), write the sole edge (ab) and remaining cluster (c). The other two pairs have length-two paths in (H), say (a-x-c) and (b-y-c). Neither center can be another one of (a,b,c) because then there would be a second edge among these three. If (x=y), the edge (ab) gives a triangle; otherwise the five distinct vertices give a five-cycle. Thus (j=2), the clusters form a length-two path in (H) and the two ends are connected by a splice centered at its middle. A clique meeting four distinct clusters is impossible: each of the four triples would have exactly two edges in (H), hence the induced graph on four indices would have four edges, no triangle, and therefore a square. More clusters are impossible as well. In a three-cluster clique, both outer vertices must be splice endpoints, at most one from each outer cluster (the two endpoints of a path are nonadjacent), and the center contributes at most an edge. A two-cluster clique is contained in an edge join in (1), or in a sole splice, whose center join is in (1). Single-cluster faces also extend into (1). Each join in (1) is a union of tetrahedra. This establishes all assertions about the flag complex.

## 2. Vertex links and boundary

An interior vertex (x\) of (P_v) is adjacent to its two path neighbors (which are nonadjacent) and to all vertices of the neighbor paths. It has no splice edges. The link is precisely (S^0*C_v), a PL 2-sphere.

For the left endpoint (L_v), its neighbors are its own next interior path vertex (p), all the vertices of (C_v), and one vertex (z_u) for each (u\in N_H(v)). Namely, (z_u=R_w), where (w) precedes (v) in the cyclic ordering of (N_H(u)). These vertices lie outside (C_v\cup P_v), and are distinct by the absence of squares. Each (z_u) is adjacent to all of (P_u), and is not adjacent to (p).

There is no edge from (z_u) to another path (P_{u'}\subset C_v), (u'\ne u): an edge of (H) between (w,u') would make the square (w,u,v,u'); a splice would give a length-two path from (w) to (u'), which together with (w,u,v,u') makes a five-cycle, unless its center repeats one of (u,v). Repetition of (u) would give a triangle (u,v,u'), and repetition of (v) would give the triangle (v,u,w). All are excluded. There are no edges between distinct (z_u,z_{u'}): both are right endpoints, and an edge of (H) between their cluster indices would form a five-cycle with their distinct centers (u,u') and (v). Consequently the link of (L_v) is the disk (p*C_v) together with the wing disks (z_u*P_u), each glued along its boundary arc (P_u). These arcs are pairwise vertex-disjoint. Attaching disks along such arcs preserves a PL disk. The link of (R_v) is identical with the roles of predecessor/right and successor/left reversed.

Thus (B) is a compact connected PL 3-manifold with boundary: the interior vertices are the interior path vertices and the boundary vertices the endpoints. Every edge between endpoints is a boundary edge: a cross edge between neighbors of (H) corresponds to an endpoint on one of the boundary arcs of the endpoint link, and a splice endpoint is a wing vertex of that link. In the link of an endpoint, the boundary cycle consists exactly of the splice edges of (C_v) and the two edges from each wing vertex to the two endpoints of its attaching path. Precisely those link edges have both vertices endpoints. Hence the boundary complex is the *full* induced subcomplex on all endpoints. In particular it is flag. This also follows directly by checking the two kinds of tetrahedra in (1); no tetrahedron has all endpoint vertices.

The manifold is orientable. Orient each cycle (C_v) by its concatenation of the oriented paths. The 3-ball (P_v*C_v) inherits its join orientation. For adjacent (u,v), the overlap tetrahedra in (P_u*P_v) have the same orientation from either 3-ball, since interchanging two ordered pairs is an even permutation. Every interior ridge has an interior path vertex, and the two incident tetrahedra lie in the same oriented (P_v*C_v) for such a vertex. Thus every interior ridge has opposite induced orientations. This gives a global orientation.

## 3. Handlebody recognition and fixed boundary cap

First take (m_v=1) at every vertex, writing (B_1) for (1). The full subcomplex on the interior vertices is exactly the abstract graph (H), regarded as a 1-dimensional simplicial complex. Every tetrahedron meets this subcomplex. Its simplicial complement in (B_1) is precisely the boundary, by Section 2.

We use the classical Simplicial Neighborhood Theorem as stated in J. L. Bryant, *Piecewise Linear Topology*, Theorem 3.7, with the definitions of simplicial neighborhood and dotted boundary on pp. 9–11 (public author chapter: https://webhomes.maths.ed.ac.uk/~v1ranick/papers/pltop.pdf). For a compact subpolyhedron (X) inside a PL manifold, a PL manifold neighborhood (N) is a regular neighborhood if it has a triangulation (K) containing (X) as a full subcomplex (L), such that (K=N(L,K)) and its boundary is the disjoint-face complement in this neighborhood. Apply it in the ambient double of (B_1), to (X=|H|) and (N=|B_1|). All the hypotheses were just verified: (H) lies in the interior, every simplex is a face of a tetrahedron meeting (H), and the entire disjoint-face complex is the full endpoint boundary. Therefore (B_1) is a PL regular neighborhood of the connected graph (H). An orientable regular neighborhood of a finite connected graph in an orientable PL 3-manifold is a handlebody: take disjoint vertex balls and one ordinary 1-handle for each edge; this is a regular neighborhood, so uniqueness gives the same underlying manifold. Equivalently a spanning tree joins the vertex balls into one ball and the remaining edges are 1-handles. Its genus is (|E(H)|-|V(H)|+1).

The two handlebodies of the standard genus-(g) Heegaard splitting of (S^3) are abstractly homeomorphic to any oriented handlebody of genus (g). Use such a PL homeomorphism for (B_1) to choose a complementary PL handlebody whose gluing with (B_1) is (S^3). The complementary handlebody admits a finite triangulation extending the specified finite boundary triangulation (the standard PL relative triangulation theorem, or first take compatible subdivisions and use a boundary collar to interpolate them). We only use existence; we do not claim a size bound for this triangulation.

For completeness, the extension can be made flag while retaining the boundary exactly. Recursively subdivide every nonboundary simplex at an interior barycenter, by coning its recursively subdivided boundary, leaving simplices of the prescribed boundary untouched. The resulting complex has its original boundary vertices, one barycenter for each nonboundary face (including a nonboundary vertex), and faces precisely of the form a boundary simplex (possibly empty) together with a chain of nonboundary faces, each containing that boundary simplex. Pairwise adjacency of new vertices is comparability of the faces; pairwise adjacency of old boundary vertices gives a boundary simplex since the boundary is flag; adjacency between old and new means membership. Therefore every clique is a simplex. Also the boundary is now full. Glue this flag cap to (B_1) along the full boundary. A clique cannot mix interior vertices of both halves because there are no such edges. Every clique is therefore contained in one half, so the union is flag. It is a triangulation of (S^3).

Finally increasing any (m_v) does not change the boundary or the manifold: subdivide an edge of (P_v) at a new vertex. The link of that path edge is precisely (C_v) (also when the path edge meets an endpoint), so the stellar edge subdivision replaces (P_v*C_v) by the same join with a subdivided path. All other faces are unchanged. This is precisely (1) with the longer path; the endpoints and splices are unchanged. The fixed cap can thus be used for every choice of lengths. Let (c_H) be the number of endpoints together with the number of interior vertices of this one fixed cap.

## 4. Independence and all cardinalities

The interior paths have exactly (sum_v m_v) vertices. Their induced graph is the complete cross-join of the paths for each edge of (H), with no other cross edges. Thus an independent set uses interior vertices in a subset of clusters indexing an independent subset of (H) and has at most (lceil m_v/2ceil) vertices in cluster (v). Adding at most (c_H) remaining vertices proves the displayed finite bound.

For arbitrarily small (epsilon>0), the classical Erdős high-girth probabilistic existence theorem gives a finite simple graph of girth at least six with (alpha(H)/|V(H)|<epsilon) (equivalently arbitrarily large fractional independence ratio inverse). One can see existence directly: on (N) vertices use edge probability (N^{-9/10}); the expected total number of cycles of lengths 3 through 5 is (O(N^{1/2})), so deleting one vertex per short cycle costs (o(N)) for some choice. A fixed-size set of (k=lceil epsilon N/4ceil) vertices is independent with probability at most (exp(-N^{-9/10} k(k-1)/2)), and a union bound over at most (2^N) subsets tends to zero, giving the required small independence ratio after deleting short cycles. Delete vertices of degree at most one successively to obtain the 2-core; all deleted vertices induce a forest and hence at most twice the independence number of the original graph can be deleted. In particular a nonempty 2-core of near-full size remains, and some connected component has independence ratio no greater than the 2-core's ratio (independence and cardinality are additive over components). Taking the initial ratio sufficiently small gives the asserted graph (H) with minimum degree at least two, connected, and (alpha(H)/|H|<epsilon).

Fix such an (H). For every sufficiently large integer (n), choose the (m_v)'s equal up to at most one with sum (n-c_H). Then
[
\limsup_{n\to\infty} a_4(n)/n \le \alpha(H)/(2|H|)<\epsilon/2.
]
Let (epsilon\downarrow0). For (d>4), join with (d-4) copies of the 0-sphere; this adds (2(d-4)) vertices and raises dimension by (d-4), preserves flagness and PL sphere topology, and the independence number is the maximum of the old one and 2. This proves the claimed all-(n) limit for every fixed (d\ge4).

## 5. Prior scope and verification

* Chudnovsky–Nevo, *Stable sets in flag spheres*, arXiv:2110.14394v2 (2023 journal): Conjecture 1.1 and Theorem 1.2 respectively propose a linear minimum and establish only power lower / linear upper bounds. https://arxiv.org/abs/2110.14394 ; https://doi.org/10.1016/j.ejc.2023.103699 .
* Newman, *Chromatic numbers of flag 3-spheres*, arXiv:2311.08499v1 §§3–5: the upper/lower for chromatic number are (O(n^{1/2})) and (widetilde\Omega(n^{1/4})). Lemma 8 embeds triangle-free graphs in flag 3-spheres with quadratic overhead; §5 explicitly discusses why a high-chromatic subgraph does not by itself yield sublinear independence in the entire sphere. https://arxiv.org/html/2311.08499v1 .
* Shah, *Large Independent Sets in Flag Spheres*, arXiv:2606.16109v2, and De Loera–Fang–Lu–Zheng, *Sharp Bounds on the Independence Number of Simplicial Spheres*, arXiv:2608.05568v1, treat the **maximum** rather than minimum independence size; neither answers the present fixed-d minimum asymptotic. Direct current targeted December 2026 searches on fixed-dimensional flag-sphere minimum independence, including arXiv and primary GitHub, found no equal-scope asymptotic claim. Earlier team fixed-d coefficient obstruction is distinct: no sublinear claim there.
* Bryant, *Piecewise Linear Topology*, §3, Theorem 3.7, exact simplicial neighborhood recognition; Chapter at https://webhomes.maths.ed.ac.uk/~v1ranick/papers/pltop.pdf .

The exact finite controls verify the literal clique and orientation incidences, induced endpoint boundary, and vertex links on explicit finite high-girth base graphs with unequal path lengths. They do not replace the PL regular-neighborhood or extension theorems, and do not claim a computed cap or asymptotic exponent.
