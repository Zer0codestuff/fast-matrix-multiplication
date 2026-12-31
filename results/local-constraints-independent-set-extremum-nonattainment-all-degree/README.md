# Finite local forbidden constraints do not ensure an attained independent-set extremum

## 1. The theorem and the named conjecture

**Theorem.** For every integer $d\ge3$ there exists a finite nonempty family $\mathcal F_d$ of connected finite simple graphs such that the class $\mathcal G_d(\mathcal F_d)$ of nonempty finite $d$-regular simple graphs avoiding all members as induced subgraphs is nonempty and contains connected graphs of arbitrarily large order. For every real $\lambda>0$, set

$$Z_G(\lambda)=\sum_{I\text{ independent in }G}\lambda^{|I|},\qquad u=1+(d+1)\lambda+(d-2)\lambda^2,\quad v=\lambda(1+3\lambda),$$
$$a=\frac{u+2v+\sqrt{u^2+4uv}}2,\qquad b=\frac{u+2v-\sqrt{u^2+4uv}}2.$$

Then

$$\inf_{G\in\mathcal G_d(\mathcal F_d)} Z_G(\lambda)^{1/|V(G)|}=a^{1/(d+3)},$$

and the infimum is **strictly below the value at every finite permitted graph**, even if disconnected graphs are allowed. The same forbidden family works for all positive fugacities. In particular at $\lambda=1$ the unattained infimum is

$$\big(d+4+\sqrt{d(d+8)}\big)^{1/(d+3)}.$$

This disproves the minimizer half of Yufei Zhao's Conjecture 9.6 ("Local constraints imply bounded extrema"), in *Extremal regular graphs: independent sets and graph homomorphisms*, Amer. Math. Monthly 124 (2017), 827–843, https://arxiv.org/abs/1610.09210 (PDF p.17) and https://yufeizhao.com/research/extremal-regular-graphs.pdf (journal p.842). The stated conjecture concerns arbitrary finite induced-forbidden families and $i(G)=Z_G(1)$. The theorem refutes it for every integer regular degree at least three. It does not assert nonattainment of the supremum or impose the special restriction of forbidding only cycles. No computational or hardware improvement is claimed.

## 2. A symmetric block with two adjacent deficient vertices

Let the core have $d+1$ vertices. If $3\le d\le5$, take disjoint sets $A,B$ of size $d-2$ and delete the $d-2$ pairs of any bijection between them from the complete core graph. There are $5-d$ remaining core vertices outside $A\cup B$.

If $d\ge6$, let the core consist of disjoint sets $U,A_0,B_0$ of respective sizes $d-5,3,3$, and set $A=U\cup A_0$, $B=U\cup B_0$. Delete the edges of a simple path from a specified vertex of $A_0$, through all vertices of $U$ in arbitrary fixed order, to a specified vertex of $B_0$. Also delete two disjoint pairs, bijecting the remaining two vertices of $A_0$ to the remaining two of $B_0$. The deleted graph is a forest of paths, having $(d-4)+2=d-2$ edges. In either construction the deleted degree of a core vertex is exactly $\boldsymbol1_A+\boldsymbol1_B$.

Introduce two extra vertices $a_0,b_0$, adjacent to each other, with $a_0$ adjacent to all of $A$ and $b_0$ to all of $B$. Call the resulting block $D_d$. Each core vertex has degree $d$; $a_0,b_0$ each have degree $1+d-2=d-1$. There is an automorphism interchanging the ports $a_0,b_0$: for $d\le5$, interchange the ends of each deleted pair and fix unused core vertices; for $d\ge6$, reverse the deleted path and interchange the ends of the two remaining deleted pairs. In particular the two missing degrees are indistinguishable as ports of the block.

For every integer $k\ge2$, take $k$ disjoint copies labelled in cyclic order and add one edge from port $b_0$ of copy $j$ to port $a_0$ of copy $j+1$ (indices mod $k$); write the resulting graph $N_{d,k}$. This is a connected simple $d$-regular graph with $k(d+3)$ vertices. Even at $k=2$ the two external edges have different endpoints. There is no graph loop, repeated edge, or identification of vertices in this construction.

## 3. A finite ordinary induced-forbidden family and its full class

For a rooted graph $(H,x)$ write $B_R(H,x)$ for the induced graph on all vertices at distance at most $R$ from $x$, keeping the root. Fix $R=6$ and let $\mathcal A_d$ be the set of rooted isomorphism types of the balls $B_6(N_{d,20},x)$. For every $k\ge20$, the rooted ball around a vertex at a given block position in $N_{d,k}$ is isomorphic to that around the corresponding position in $N_{d,20}$. Indeed a walk of length at most six crosses at most six external edges, so only copies at offsets $-6,\ldots,6$ can be encountered; these offsets are distinct and there is no wraparound adjacency between their extremes when $k\ge20$. The same local walks and induced adjacencies thus determine the ball, independently of $k$.

Define $\mathcal F_d$ as follows, without using rooted forbidden-subgraph conventions in the final class. Consider all rooted connected finite simple graphs $(H,x)$ of maximum degree at most $d$, having every vertex at distance at most six from $x$ and every vertex at distance **less than** six of degree exactly $d$ in $H$. For those whose rooted type is not in $\mathcal A_d$, put the underlying unrooted graph $H$ into $\mathcal F_d$ (discard duplicates). This is finite: the order of every such $H$ is bounded by $1+d\sum_{j=0}^5(d-1)^j$. It is nonempty, since the rooted complete graph $K_{d+1}$ satisfies the degree and distance conditions but is not an allowed ball. All forbidden graphs are connected.

In a finite $d$-regular graph $G$, an induced copy of such an $H$ is necessarily the entire radius-six ball at the image of $x$. To see this, every vertex of depth less than six has all its $d$ neighbors already in the copy, so induction on path length from the image of $x$ shows that every ambient vertex of distance at most six belongs to the copy. Conversely every vertex of the copy has a path of length at most six from the root, and all adjacencies agree by inducedness. This proves that $G$ is $\mathcal F_d$-free **if and only if** every one of its rooted radius-six balls belongs to $\mathcal A_d$. In particular no underlying unrooted graph forbidden due to one rooting can accidentally occur as an induced subgraph of an allowed $N_{d,k}$, and all $k\ge20$ are allowed.

We next establish that every connected component of a permitted graph is isomorphic to some $N_{d,k}$, $k\ge2$ (whether each short length is allowed is immaterial).

**Case $d\ge4$.** Call an edge triangular if it lies in a triangle, and retain just the triangular edges. In a long ring every external edge is nontriangular. Within a core every remaining edge is triangular: when $d\le5$ each vertex loses at most one core neighbor, leaving at least $d-3>0$ common core neighbors for an edge; when $d\ge6$ at most two neighbors are lost, leaving at least $d-5>0$. The core is connected and has diameter at most two, by the same count for nonadjacent pairs (or because each vertex loses at most two core neighbors). Every port-to-core edge is triangular: for $d=4,5$ its attachment set is a clique of size at least two; for $d\ge6$ this set has size at least four and each member misses at most two others. Thus a port lies in the same triangular-edge component as its core, irrespective of whether the edge joining the two ports is triangular. The triangular-edge components in the long ring are the individual block vertex sets. Their *induced* graphs, restoring also the nontriangular edges inside each, are exactly $D_d$.

The diameter in the original block is at most three (core diameter at most two, both ports attached, and the ports adjacent). For any vertex in a permitted graph, take the image of the root block in its allowed radius-six ball. It contains the entire block, all its outside neighbors, and all neighbors needed to decide whether an edge incident to this block lies in a triangle: these vertices have distance at most five from the root. Accordingly that image is an induced $D_d$, connected by triangular edges with no outgoing triangular edge in the *ambient* graph. It is the entire triangular-edge component containing the root. This is a canonical disjoint partition of the graph into induced blocks, not merely a local cover. Each block has exactly two edges leaving it, one at each port. Each of these has a port of another block as its other endpoint, because all other vertices of that other block have internal degree $d$. No loop in the quotient is possible as the block is induced. The quotient by these disjoint blocks is a finite loopless degree-two multigraph, hence a disjoint union of cycles of length at least two (two parallel edges are a cycle of length two). On each component choose a cyclic orientation, and use the port-interchange automorphism independently in its blocks to identify the incoming port as $a_0$ and outgoing port as $b_0$. This gives exactly $N_{d,k}$.

**Case $d=3$.** A core is a diamond (a complete graph on four vertices minus one edge): the endpoints of its deleted edge are its two tips, each joined to a distinct port. In a long ring the triangular-edge components are exactly the core diamonds, and the isolated port vertices. Every tip has exactly one neighbor outside its diamond, a port, and the two tip neighbors of a given diamond are distinct adjacent ports. Each port has exactly one neighbor in a diamond (a tip of that diamond), its paired port, and one remaining port neighbor outside that block. All these assertions hold within distance five of any vertex concerned and their truth in the ambient graph is determined by the appropriate full radius-six ball. More explicitly, from a core root the allowed ball exhibits its whole diamond and all its incident edges with all possible triangle witnesses; hence its triangular-edge component is exactly that diamond. From a port root the ball exhibits the same diamond with that port attached to one tip, the other tip's distinct adjacent port, and the external port neighbors. Consequently attach to each diamond the unique outside neighbors of its two tips. Diamonds are disjoint triangular-edge components, and a port cannot be attached to two diamonds since it has exactly one diamond neighbor. These augmented diamond sets are therefore a disjoint partition into induced $D_3$ blocks. Their two outgoing edges connect only to ports of other blocks, and the same degree-two quotient and port symmetry argument applies. This completes the classification needed for both cases.

## 4. Exact enumeration with scalar inclusion-exclusion

The complement inside the core is the deleted forest of paths, so the core has no independent set of size three. Its independent sets have counts $1,d+1,d-2$ at sizes zero, one, two. If one port is occupied, the remaining possible core vertices are the complement of its attachment set, exactly three vertices, forming a clique: no deleted edge is entirely outside $A$ or entirely outside $B$. Thus a block with neither port occupied has weight $u$, and with exactly its left or right port occupied has weight $v$ for each of the two choices. Both ports cannot be occupied. Write the three states as $0,L,R$.

Before imposing the external edges, total weight of $k$ blocks is $(u+2v)^k$. Each external edge forbids just the simultaneous states $R,L$ in its consecutive blocks. Two such forbidden events that share a block are mutually exclusive, since that block would need both states. If $j$ distinct events use disjoint pairs of blocks, their intersection has weight $v^{2j}(u+2v)^{k-2j}$.

Let $M(k,j)$ denote the number of ways to select $j$ nonconsecutive edges on the cyclic list of $k$ events. For $0\le j\le\lfloor k/2\rfloor$, the count is

$$M(k,j)=\frac{k}{k-j}\binom{k-j}{j}.$$

Indeed, for $j>0$, mark one selected edge, choose its $k$ possible positions, and count the $j$ positive gaps of unselected edges, totalling $k-j$, between selected edges: $\binom{k-j-1}{j-1}$. Unmarking divides by $j$, giving the displayed identity. The formula includes $j=0$ and the two parallel quotient edges at $k=2$, whose forbidden events are mutually exclusive. Inclusion-exclusion over this actual finite event family gives

$$Z_{N_{d,k}}(\lambda)=\sum_{j=0}^{\lfloor k/2\rfloor} (-v^2)^j (u+2v)^{k-2j}\frac{k}{k-j}\binom{k-j}{j}.\tag{1}$$

For completeness, this scalar expression equals $a^k+b^k$. Use the formal power series

$$-\log(1-(u+2v)z+v^2z^2)=-\log(1-az)-\log(1-bz)=\sum_{k\ge1}\frac{a^k+b^k}{k}z^k,$$

where $a+b=u+2v$, $ab=v^2$. Expanding the left side instead as $\sum_{\ell\ge1}((u+2v)z-v^2z^2)^\ell/\ell$ and comparing the coefficient of $z^k$ proves the identity in (1). This does not use a matrix transfer formalism.

When $\lambda>0$, both $u$ and $v$ are strictly positive. The discriminant $u^2+4uv$ is strictly positive and strictly less than $(u+2v)^2$; hence $0<b<a$. Thus every finite ring has

$$Z_{N_{d,k}}(\lambda)^{1/(k(d+3))}=a^{1/(d+3)}\big(1+(b/a)^k\big)^{1/(k(d+3))}>a^{1/(d+3)}.$$

The right side tends to $a^{1/(d+3)}$ as $k\to\infty$; all $k\ge20$ are permitted. Independent-set weights multiply over disjoint connected components, so the normalized count of a nonempty permitted graph is the vertex-weighted geometric mean of the corresponding ring values, still strictly above the limit. This proves the theorem, with exact finite-size normalized value on each permitted component, simultaneously for every $\lambda>0$. At $\lambda=1$, $u=2d$, $v=4$, yielding the stated explicit value.

## 5. Prior-art gate and reproducibility scope

The primary source above directly states the conjecture, not just a related occupancy conjecture. The known Kahn–Zhao normalized independent-set upper extremum and clique lower extremum (unconstrained regular graphs) do not cover the induced-forbidden setting. See Sah–Sawhney–Stoner–Zhao, *The number of independent sets in an irregular graph*, JCTB 138 (2019), 172–195, https://doi.org/10.1016/j.jctb.2019.01.007. Cambie–Jooken, *Counterexamples to conjectures on the occupancy fraction of graphs*, https://arxiv.org/abs/2311.05542v2, directly states disproofs of specific proposed extremizers for fixed girth classes (Introduction, §§3–5, and their Appendix); these are different from proving nonattainment of the normalized partition-function infimum by every finite graph under finite induced constraints. Current searches through 2026-12-31 for the exact conjecture title, numbered conjecture, Zhao nonattainment, induced-forbidden normalized independent-set extrema, and Hexagon/arXiv/GitHub variants found no equal-scope disproof. This is a mathematically proved counterexample, not an assertion that all current literature is exhaustively indexed.

The standalone integer-arithmetic verifier checks physical graphs, degrees, actual rooted neighborhoods in long rings under explicit block translations, triangle-edge components and cubic block witnesses, literal independent-set coefficients of small physical rings, local core-polynomial coefficients, and exact cyclic event counts/identity (1). The replay does not claim that finite tests prove the theorem; the complete all-parameter proof is above.
