# Local density does not determine hypergraph saturation even at the level of the exponent

**Theorem (all uniformities r >= 3).** There is an explicit finite simple r-uniform hypergraph F_r of local density 1 such that, for every n >= r,

    sat(n,F_r) >= c_r n^(1+1/(r(r+1)-2)),    c_r = 1/(1000 r^6).

In particular a nine-vertex, eighteen-edge 3-graph of local density 1 has saturation number Omega(n^(11/10)). This disproves the long-standing **weakened** local-density conjecture sat(n,F)=O_F(n^d(F)), not just the more precise affine-asymptotic conjecture or convergence of normalized saturation. The construction and proof use only ordinary finite unordered set systems and incidence counting; no weak-saturation result, algorithmic solver, or computation-dependent proof is needed. The exact limiting exponent of these examples is not claimed.

## 1. Statement and priority

For an r-uniform family F on a finite ground set, H is F-saturated if H contains no (not necessarily induced) isomorphic copy of F and H+e contains one for every missing r-set e. The local density is

    d(F) = min_{E in F} max_{E' in F, E' != E} |E intersect E'|.

Tuza's weakened ordinary saturation conjecture is stated literally as equation (14) on p. 16 of Oleg Pikhurko, *Results and open problems on minimum saturated hypergraphs*, https://opikhurko.warwick.ac.uk/E/Pikhurko04ac.pdf; the stronger version is Conjecture 6 in Section 5.2 of the 2021 updated *Survey of Minimum Saturated Graphs*, https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS19/pdf/ . The exact special case for 3-graphs of local density 1 is also explicitly Conjecture 2 in Douglas West's problem collection https://dwest.web.illinois.edu/regs/fsaturated.html . The terminology of Tuza's original 1992 paper differs: Pikhurko's thesis, Section 2.1, equations (5)-(6), https://opikhurko.warwick.ac.uk/E/Pikhurko00thesis.pdf , distinguishes monotone saturation without the forbidden-subgraph-free requirement, for which the local-density exponent is known, from ordinary saturation. This paper is only about the latter. The ordinary general upper bound O_F(n^(r-1)) is Pikhurko's 1999 theorem, https://pikhurko.github.io/E/Pikhurko99cpc.pdf .

Current primary comparisons, checked December 31, 2026: Lu, Pan and Zhang arXiv:2612.41430 (Dec 24) disproves convergence of sat(n,F)/n for ordinary graphs, and Hexagon 2612.09077v1, https://hexagonmath.org/2612.09077v1 , strengthens this to failure along every period; neither invalidates the weaker linear growth in ordinary graphs. Hexagon 2612.11029v1, https://hexagonmath.org/2612.11029v1 , gives nonconvergent normalized saturation for r-uniform F with growth Theta(n^(r-1)); it is not the local-density-one/superlinear result. Terekhov arXiv:2504.03816 and Shapira--Tyomkyn arXiv:2111.02373 concern weak saturation. Targeted current arXiv, GitHub, journal and Hexagon searches for Tuza's local-density exponent, a loose-edge superlinear ordinary hypergraph example, and the 3-uniform special case found no equal-scope ordinary-saturation disproof. These comparisons do not assume the truth of unrefereed later claims. All proof steps below are independent.

## 2. The finite obstruction

Fix r >= 3. Let A_i be disjoint sets of size i, i=1,...,r, and let a_i be a distinguished new vertex for each. The r partition classes are P_i=A_i union {a_i}, of sizes 2,3,...,r+1. Define F_r to consist of every transversal r-set of these classes containing at most one distinguished vertex, together with the special edge E={a_1,...,a_r}. In particular, when r=3, its part sizes are 2,3,4, the number of vertices is 9, and the edge count is 6+6+3+2+1=18.

Three properties will be used.

1. E meets every other edge in at most one vertex, and it meets some other edge in exactly one. Every other edge contains at least r-1 ordinary vertices, so at least one of these is in a class A_i with i>=2. Replacing that vertex by a different ordinary vertex of its class produces another edge with intersection size r-1>=2. Hence E is the unique edge having no intersection of size at least 2 with another edge, and d(F_r)=1.
2. In F_r-E, every ordinary vertex x in A_i shares an edge with each distinguished vertex a_j, j!=i: select a_j, x and one ordinary vertex from each remaining class. Thus every ordinary vertex in F_r is coadjacent to at least two distinct distinguished vertices even without E.
3. The link of a_1 in F_r-E includes *every* transversal of A_2,...,A_r. Meanwhile F_r is a subgraph of the complete r-partite r-graph with part sizes 2,3,...,r+1.

Write L=sum_{i=2}^r i=r(r+1)/2-1, and epsilon=1/(2L).

## 3. A saturation witness must enter a small core

Suppose H is F_r-saturated on n>=r vertices with m edges. Necessarily m>0, since F_r has more than one edge and adding a single edge to an empty H cannot create it. Define its ordinary two-shadow graph J by adjacency of distinct vertices sharing an H-edge. For u write d_J(u)=deg_J(u), so

    sum_u d_J(u) = 2 e(J) <= r(r-1)m <= r^2 m.

For any real D>0 define C={u:d_J(u)>D}. Then |C|<=r^2 m/D.

Consider disjoint subsets B_i of C with |B_i|=i for i=2,...,r. Define the support S(B_2,...,B_r) to be the vertices outside their union which, when appended to every transversal of B_2,...,B_r, give an edge of H. Because H is F_r-free, this support has size at most r: otherwise choose r+1 members of the support and obtain the complete r-partite r-graph with part sizes 2,...,r+1, which contains F_r. The complete multipartite graph is a subgraph, not necessarily induced, so additional host edges cause no issue.

The union Q of these supports over all ordered tuples of such core subsets therefore satisfies

    |Q| <= r |C|^L.

The number |C|^L overcounts all tuples by ordering their distinct elements, including the case in which none exist.

We now prove a purely finite structural assertion: every r-tuple of distinct vertices v_1,...,v_r satisfies at least one of the following.

  (A) Some pair is adjacent in J.
  (B) Some pair has a common J-neighbor of degree <=D.
  (C) Some v_i belongs to Q.

Indeed, if (A) fails, the r-set is absent in H. By saturation a copy of F_r appears on adding this one edge. In every such copy the new edge must be the image of E: otherwise property 1 gives another edge sharing at least two vertices with it, contradicting (A) because that other edge already belonged to H. Each ordinary vertex in this copy lies outside {v_1,...,v_r}. By property 2, it is a common J-neighbor of two distinct members of the tuple, with both adjacencies witnessed by old edges (not the added E). Hence if (B) fails, every ordinary vertex of this copy lies in C. The images B_2,...,B_r of A_2,...,A_r are disjoint core subsets of their specified sizes. The image of a_1 lies in their support by property 3, since all its edges used there were old edges. This forces (C).

This implication is valid for *all* missing tuples and does not assume that H is multipartite or that saturation witnesses are unique. In particular all bad sets are defined from H before testing any tuple.

## 4. Counting exclusion: a power greater than one

Let c_r=1/(1000 r^6). Assume for contradiction that

    m < c_r n^(1+epsilon).

Choose D=n^2/(100 r^4 m). This is a fixed positive real threshold for the finite graph. Then

    |C| <= 100 r^6 (m/n)^2.

Count a uniformly chosen ordered tuple of r distinct vertices, used only as shorthand for a fraction of all such tuples. For a fixed two positions, their ordered pair is uniform over the n(n-1) ordered distinct pairs; for a single position it is uniform over n vertices. We use only the union bound for finite sets.

For event (A), the fraction is at most

    binom(r,2) (sum_u d_J(u))/(n(n-1))
    <= r^4 m/n^2
    < 1/(1000 r^2),

using n/(n-1)<=2, epsilon<=1, and n>=r>=3.

For event (B), a fixed potential common neighbor x with d_J(x)<=D accounts for d_J(x)(d_J(x)-1) ordered pairs. Summing over the possible common neighbor and position pair gives a fraction at most

    binom(r,2) sum_{x : d_J(x)<=D} (d_J(x)(d_J(x)-1))/(n(n-1))
    <= r^4 m D/n^2 = 1/100.

Here d_J(x)(d_J(x)-1)<=D d_J(x), also when d_J(x)=0, and counting a pair multiple times can only increase the upper bound.

For event (C), the fraction is at most

    r |Q|/n <= r^2 |C|^L/n
    <= r^2 (100 r^6)^L (m/n)^(2L)/n
    < r^2 (100 r^6 c_r^2)^L
    = r^2 (1/(10000 r^6))^L <= 1/10000.

The cancellation in the strict inequality is precisely 2L epsilon=1. The final inequality uses L>=1. The three upper bounds sum to less than one for every r>=3. Thus there must exist a tuple satisfying none of (A),(B),(C), contradicting the universal structural assertion in Section 3.

We conclude m>=c_r n^(1+1/(r(r+1)-2)). The same bound holds for the minimum over all F_r-saturated H. In particular the ratio sat(n,F_3)/n diverges at least as a positive multiple of n^(1/10). This is an exponent-level obstruction, with fixed arity and fixed forbidden pattern; it is not an irregularity of a leading coefficient. It disproves equation (14) of Pikhurko's exposition for every r>=3. It does not assert a fractional *exact* exponent for F_r, disprove the separate integer-exponent dichotomy, or change the classic universal upper O_F(n^(r-1)).

## 5. Exact controls and interpretation

The accompanying Python verifier constructs the incidence pattern, tests all special-edge intersections and actual repeated-edge witnesses (and every pair of edges for r<=5), all role-to-ordinary coadjacencies, and complete-partite containment for r=3,...,7; tests the support obstruction with actual multipartite hosts and every support size from zero through r+1 in those examples; exhausts every 3-graph on five vertices and checks the counting inequalities in Section 4 for each rational threshold and all ordered triples; and tests exact integer-power versions of the symbolic constant margins across a much wider parameter grid. No numerical optimization, empirical sampling, or floating arithmetic is used. These are regression controls for the proof, not a substitute for its all-n argument. `bash replay.sh` checks the recorded evidence byte-for-byte. The leading constant is deliberately crude; the polynomial exponent gap is the claim.
