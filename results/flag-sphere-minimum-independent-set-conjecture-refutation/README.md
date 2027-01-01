# Flag spheres with independence number two and superlinear vertex count

Frozen research source, 1 January 2027 UTC. Pure finite combinatorial topology; not a graph-solving or geometry algorithm, hardware or numerical result. Subject to independent prior-art and release review. Version 3 adds the fixed-dimension asymptotic coefficient theorem and literal prism controls; versions 1 and 2 are preserved unchanged.

## 1. Statement

Write $a(d,n)$ for the minimum of the independence number of the graph of a flag triangulation of the $(d-1)$-sphere on $n$ vertices. Chudnovsky and Nevo, *Stable sets in flag spheres*, European Journal of Combinatorics 110 (2023), 103699, Conjecture 1.1, predict

$$
 a(d,n)=\left\lceil\frac{n+d-3}{2(d-1)}\right\rceil \qquad(d\ge2,\ n\ge2d).
$$

We disprove the conjecture by an unbounded factor, in fact with independence number exactly two and with flag spheres obtained by edge subdivisions of the boundary of a cross-polytope.

**Theorem.** Let $H$ be an arbitrary simple $d$-vertex graph of girth at least six (forests are included), with $d\ge2$ and $m$ edges. There exists a flag $(d-1)$-sphere on $2d+m$ vertices whose complementary graph is triangle-free, contains an edge, and contains $H$ as an induced subgraph on $d$ designated vertices. Thus $a(d,2d+m)=2$.

More precisely, start from the boundary of the $d$-dimensional cross-polytope and subdivide edges between designated vertices corresponding to the edges of $H$. For any supplied total ordering of these edges, the complementary graph remains triangle-free at every step **if and only if** there is no six-cycle of $H$ in which three alternating edges are each later than both adjacent cycle edges. In particular every order works when the girth is at least seven. Ordering edges by their smaller endpoint, breaking ties arbitrarily, works for every girth-at-least-six $H$.

Let $z(d,C_4)$ be the classical maximum number of edges in a bipartite $d$-vertex graph with no four-cycle, with arbitrary part sizes. Taking a subgraph of an extremal witness gives the exact interval

$$
 a(d,n)=2\qquad(2d\le n\le 2d+z(d,C_4)).
$$

The classical bound $z(d,C_4)=(d/2)^{3/2}+o(d^{3/2})$ therefore gives an interval of superlinear length, and at its upper endpoint the conjectured lower bound exceeds the true value by a factor of order $\sqrt d$. The proof uses that cardinality theorem only as a cited black box; no incidence-design construction is required. The exact constructive theorem does not depend on the asymptotic result.

A finite witness already has $d=6,n=18,a=2$, whereas the conjecture predicts $\lceil21/10\rceil=3$: take $H=C_6$ and process the edges in the order $01,05,12,23,34,45$. Another witness has $d=8,n=25,a=2$: take the bipartite graph with parts $\{0,1,2,3\},\{4,5,6,7\}$ and edges

$$
 04,05,06,14,17,25,27,36,37.
$$

It is the union of three internally disjoint length-three paths between 0 and 7. Its girth is six, its edge count is nine, and the displayed order is by smaller endpoint. At $d=8,n=25$, the conjectured value is $\lceil30/14\rceil=3$.

**Fixed-dimension asymptotic theorem.** For every integer $d\ge2$, put $N_d=2d+z(d,C_4)$. Then for all $n\ge 2N_d+2$,

$$
 a(d+1,n)\le \frac{2n}{N_d}+N_d.
 \tag{2}
$$

In particular

$$
 \limsup_{n\to\infty}\frac{a(d+1,n)}n
 \le \frac{2}{N_d}=(2^{5/2}+o(1))d^{-3/2}
 \quad(d\to\infty).
$$

For every sufficiently large **fixed** $d$, the coefficient $2/N_d$ is strictly less than the conjectured coefficient $1/(2d)$ in dimension parameter $d+1$. The ratio of our coefficient to that conjectured tends to zero as $d\to\infty$. Thus the asymptotic coefficient version itself fails in every sufficiently large fixed dimension, not merely on sporadic vertex counts in growing dimension. This does not resolve whether, for each fixed dimension, there is some positive linear lower bound of a different coefficient.

## 2. A complement description of stellar edge subdivision

Let $K$ be a flag simplicial complex. For an edge $uv$ of $K$, replace its star $uv*\operatorname{lk}(uv,K)$ by $x*\partial(uv)*\operatorname{lk}(uv,K)$, where $x$ is a new vertex. Faces outside the removed star are retained. The stellar subdivision has the same underlying topological space: in a geometric realization, placing $x$ in the relative interior of the old edge yields exactly this subdivision simplex by simplex.

Its graph has all old edges except $uv$; $x$ is adjacent to $u,v$ and to every common neighbor of $u,v$ in the old graph. Flagness is preserved. Indeed, any clique not containing $x$ is an old face not containing the deleted edge. A clique containing $x$ contains at most one old endpoint, and the other vertices are a clique in the old common-neighbor set. By old flagness these other vertices form a face of the link of $uv$, so the entire new clique is a face of the replacement star.

Let $F$ be the complement of the old graph, with open neighborhoods $N_F$. The complement operation is exactly

$$
 F\longmapsto F+uv+x,\qquad
 N_{F'}(x)=N_F(u)\cup N_F(v).
 \tag{1}
$$

Here $uv$ is added between old vertices which were previously nonadjacent in $F$; there are no other changes to old pairs. In particular $x$ is not adjacent to $u$ or $v$.

If $F$ is triangle-free, then $F'$ is triangle-free precisely when no $F$-path of length two or three joins $u$ to $v$. In fact a length-two path becomes a triangle upon adding $uv$; otherwise the old neighborhoods are disjoint. Each old neighborhood is independent, and their union is independent exactly when there is no edge crossing between the two neighborhoods, equivalently no length-three path between the endpoints. Triangles using $x$ arise precisely from edges in this union. Conversely, if no such path exists then neither the new old-pair edge nor the new vertex can create a triangle.

## 3. The edge-order theorem

Begin with the boundary of the $d$-cross-polytope, i.e. the join of $d$ zero-spheres with vertices $s_i,p_i$, for each $i\in V(H)$. It is flag and triangulates the $(d-1)$-sphere. The complement initially consists of precisely the disjoint edges $s_ip_i$.

Process the ordered edges $e=ij$ of $H$, stellarly subdividing $s_is_j$ and calling the newly introduced vertex $x_e$. This subdivision always exists, regardless of earlier choices: among old designated vertices the only removed edges are the designated pairs already processed. The result remains a flag sphere by Section 2.

At each stage let $P$ denote the graph of already processed edges of $H$. Give every current vertex a support: $s_i,p_i$ have support $\{i\}$, and $x_{ij}$ has support $\{i,j\}$. Each support is nonempty, connected in $P$, of size at most two.

**Support invariant.** For any edge of the current complementary graph, the supports of its endpoints either intersect or are joined by an edge of $P$. This holds initially because $s_i,p_i$ share a support. The new edge $s_is_j$ at the $ij$ step has supports joined by the new $P$-edge $ij$. Every new edge from $x_{ij}$ has its other endpoint formerly adjacent to $s_i$ or $s_j$, by (1); the claimed relation to support $\{i,j\}$ follows from the invariant before the step. All old edges survive. This proves induction without assuming the graph is triangle-free.

**Time invariant.** The current complementary edges between designated vertices are exactly the processed edges of $H$. For $t\notin e=\{a,b\}$, the complementary edge $s_t x_e$ is present from the creation of $x_e$ onwards exactly if some edge $ta$ or $tb$ was processed before $e$. If two disjoint supports $e,f$ have already been processed, their two new vertices $x_e,x_f$ are adjacent exactly if some edge of $H$ joining an endpoint of $e$ to an endpoint of $f$ was processed before both $e$ and $f$. To see the first assertion use (1) at the creation of $x_e$ and the original-pair assertion; the resulting old pair involving $x_e$ never changes. For the second, suppose $e$ precedes $f$; then (1) at the creation of $x_f$ gives adjacency exactly if $x_e$ is already adjacent to a designated endpoint of $f$. Apply the first assertion.

Consider the step for edge $uv$. Assume all previous steps preserved triangle-freeness, and this one fails. Section 2 gives a path of length at most three in the old complement between $s_u$ and $s_v$. By the support invariant, concatenating consecutive support intersections or joining edges, and using at most one internal edge within each intervening support, gives a walk from $u$ to $v$ in $P$ of length at most five. But $uv$ is not yet in $P$, and every simple $P$-path from $u$ to $v$ has length at least five since together with $uv$ it forms a cycle of $H$ and the girth is at least six.

All bounds in the concatenation must therefore be equalities. There are exactly three complementary edges in the path with two intermediate auxiliary vertices. Their supports have size two, both internal support edges are traversed, all three inter-support transitions are single edges (not intersections), and the walk has no repetitions, since otherwise shortening it gives a path of length less than five. Thus it is exactly a five-edge simple path

$$
 u-a-b-c-d'-v
$$

whose two intermediate auxiliary vertices are $x_{ab},x_{cd'}$. The two singleton-to-auxiliary adjacencies give $ua<ab$ and $d'v<cd'$ in the processing order: by the time invariant a joining edge must precede the corresponding auxiliary support edge, and no alternative joining edge can occur in $P$ because it would shortcut this five-edge path. The auxiliary-to-auxiliary adjacency similarly gives $bc<ab$ and $bc<cd'$. The current edge $uv$ is later than $ua,d'v$. Consequently in the six-cycle

$$
 u-a-b-c-d'-v-u
$$

the alternating edges $ab,cd',uv$ are each later than the two cycle edges immediately beside them.

Conversely, suppose $H$ has a six-cycle with alternating edges each later than both adjacent cycle edges. Let $uv$ be the last of these three alternating edges, and name the cycle as above. All five other cycle edges have already been processed when $uv$ is processed. The time invariant gives the complementary path $s_u,x_{ab},x_{cd'},s_v$, since the three joining edges precede the appropriate auxiliary edges. If the preceding complement was triangle-free, then this path forces a triangle at the step by Section 2. If it was not triangle-free the failure has already occurred. Triangles cannot disappear because operation (1) only adds edges and vertices. This proves the claimed exact equivalence for every supplied order.

Fix any total order on the vertices of $H$. Now order edges by their smaller endpoint, with arbitrary tie-breaking. In any six-cycle, let $w$ be the smallest vertex. If alternating edges were all local peaks of the edge order, exactly one of the two edges through $w$ would be a peak. Its other endpoint lies on another cycle edge not incident with $w$, and that other cycle edge has strictly larger smaller endpoint. Hence it is later than the supposed peak, contradiction. No forbidden pattern occurs, completing the proof.

The final complement still contains every edge $s_ip_i$, and no triangles, so its clique number is exactly two; this is the independence number of the constructed sphere graph. It contains $H$ induced on the designated vertices by the time invariant. A graph of a flag sphere cannot be complete, since its clique complex would then be a simplex, which is not a sphere. Thus two is also the absolute minimum and the equality in Section 1 follows.

## 4. An abstract capped-prism amplification and every large vertex count

Let $K$ be any flag $(d-1)$-sphere on $N$ vertices with independence number at most two. Fix a total order on its vertices. For an integer $t\ge2$, triangulate the abstract product $K\times[0,t-1]$ in $t$ layers as follows. For each face $\sigma=\{v_0<\cdots<v_k\}$ of $K$ and each $0\le i<t-1$, triangulate the prism over $\sigma$ using the simplices

$$
 \{(v_0,i),\ldots,(v_j,i),(v_j,i+1),\ldots,(v_k,i+1)\},
 \qquad 0\le j\le k,
 \tag{3}
$$

and their faces. This is the ordinary ordered triangulation of a simplex prism. To check explicitly, a point has barycentric coordinates $\lambda_0,\ldots,\lambda_k$ in the simplex and height $q$ above level $i$ (with $0\le q\le1$). Choose an index $j$ such that

$$
 \sum_{h>j}\lambda_h\le q\le\sum_{h\ge j}\lambda_h.
$$

Put all $\lambda_h$ for $h<j$ at level $i$, all $\lambda_h$ for $h>j$ at level $i+1$, and split $\lambda_j$ between the levels to give height $q$. This produces nonnegative barycentric coordinates in the indicated simplex of (3), and they are unique there. Overlap between two such simplices occurs when the segment weights between their pivots are zero or split weights are zero, hence precisely in the shared face. Restricting to a face of $\sigma$ sets the omitted coordinates to zero and gives exactly the same ordered triangulation on that face. Thus the abstract lists glue to a triangulation of the whole cylinder, including both boundary layers. No geometric realization need be computed.

Attach a cone over each boundary copy of $K$, using two different new vertices. The capped cylinder is homeomorphic to the suspension of $|K|$, so it is a triangulation of the $d$-sphere. The cap vertices are not adjacent, and each is adjacent exactly to its boundary layer. Within a layer the graph is precisely the graph of $K$. Two vertices $(v,i)$ and $(w,i+1)$ in consecutive layers are adjacent exactly when $v\le w$ and either $v=w$ or $vw$ is an edge of $K$. There are no edges between layers whose indices differ by at least two.

The capped triangulation is flag. A clique containing a cap vertex has all other vertices in its boundary layer and is a face by flagness of $K$. A clique without either cap has vertices in at most two consecutive layers. Their projections to $K$ are pairwise adjacent whenever distinct, even across layers, and hence form a single face $\sigma$ of $K$. In the two-layer case every lower-layer projection is at most every upper-layer projection. A vertex occurring in both layers is permissible and forces precisely the common pivot, since no other distinct vertex can occur in both. Choose a pivot in $\sigma$ between the largest lower and smallest upper projection (for example the largest lower projection). Formula (3) then contains the entire clique. The one-layer case is simply a face of that layer. This proves flagness without an additional condition on $K$.

There are exactly $tN+2$ vertices. Each layer contributes at most two vertices to any independent set. Selecting either cap excludes its entire adjacent layer, and the two boundary layers are distinct since $t\ge2$. If an independent set contains $c\in\{0,1,2\}$ caps, its size is therefore at most $c+2(t-c)=2t-c\le2t$. Consequently

$$
 a(d+1,tN+2)\le 2t.
$$

To fill a gap of fewer than $N$ vertices, stellarly subdivide that many arbitrary edges, one at a time. The resulting complex remains a flag sphere by Section 2; at least one edge always exists. Each edge subdivision increases the independence number by at most one. For an independent set of the new graph containing the new vertex, neither endpoint of the old edge is present, and deleting the new vertex leaves an independent set of the old graph. For an independent set not containing the new vertex, the sole old adjacency that was removed is the subdivided edge, so deleting at most one endpoint leaves an old independent set. Both cases give the claimed bound.

Now take the sphere in Section 1 with $N=N_d$. For any $n\ge2N_d+2$, let $t=\lfloor(n-2)/N_d\rfloor\ge2$ and $q=n-2-tN_d$, so $0\le q<N_d$. The capped prism and then $q$ subdivisions give

$$
 a(d+1,n)\le2t+q\le 2n/N_d+N_d,
$$

proving (2). The bound on the asymptotic coefficient follows from the cited cardinality asymptotic, with $n\to\infty$ taken for each fixed $d$ before $d\to\infty$.

## 5. Prior-art gate and scope

- M. Chudnovsky and E. Nevo, *Stable sets in flag spheres*, Eur. J. Combin. 110 (2023), 103699. [Author PDF, pp.1–2, Conj.1.1](https://web.math.princeton.edu/~mchudnov/flagstable.pdf); [published article](https://doi.org/10.1016/j.ejc.2023.103699); [arXiv:2110.14394](https://arxiv.org/abs/2110.14394). This is the exact minimum conjecture addressed here. Their main general upper result is different, of roughly $2n/(3d)$ as $d$ grows.
- A. Newman, [*Chromatic numbers of flag 3-spheres*, arXiv:2311.08499](https://arxiv.org/html/2311.08499), explicitly restates the minimum conjecture (Conjecture 1) and addresses unbounded chromatic number in fixed dimension, not the minimum independence conjecture. Section 4 discusses the distinction.
- V. Shah, [*Large independent sets in flag spheres*, arXiv:2606.16109v2](https://arxiv.org/html/2606.16109v2), supplies counterexamples for **Conjecture 4.1**, the maximum-independent-set upper bound of Chudnovsky–Nevo. This is the opposite extremum and is not the conjecture addressed here.
- J. A. De Loera, E. X. Fang, J. Lu, T. Wei and H. Zheng, [*Sharp Bounds on the Independence Number of Simplicial Spheres*, arXiv:2608.05568](https://arxiv.org/pdf/2608.05568), Problem 1.1 defines a **maximum** over sphere graphs. Section 4.1 explicitly uses edge subdivisions (the standard construction) to produce large independent sets; the minimum conjecture is distinct.
- [*On extremal numbers of the triangle plus the four-cycle*, Forum of Mathematics, Sigma 13 (2025), e154, DOI 10.1017/fms.2025.10100](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-extremal-numbers-of-the-triangle-plus-the-fourcycle/ED3AF154970DCE68C1EF742401F0A919), equation (1.1), states the classical bipartite four-cycle-free extremal cardinality asymptotic used in Section 1. No particular construction underlying that known asymptotic is needed here.

Direct current primary searches through 1 January 2027 UTC, including arXiv, GitHub, aiXiv, Hexagon and recent flag-sphere literature, did not identify this minimum-conjecture refutation or the six-cycle edge-order characterization. This is a provisional novelty assessment pending independent release review.

## 6. Exact controls

The standard-library Python companion performs finite incidence checks on all small eligible graphs, all orders of six-cycle edges, and explicit larger sparse bipartite examples. The literal abstract facets of both finite counterexamples and representative smaller examples are independently subdivided and checked against the complement model. Additional capped-prism controls compare the literal facet graph with the asserted consecutive-layer edge rule, test every ridge for incidence in exactly two facets, and check all subsets in tiny capped-square examples for the flag identity. These controls are reproducible and do not replace the universal proof. No practical speed or complexity claim is made.
