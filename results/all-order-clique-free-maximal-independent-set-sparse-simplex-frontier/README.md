# All-order clique-free maximal independent-set sparsity and a sharp chromatic obstruction

**Status:** frozen independent mathematical candidate, before curator assessment.  Pure finite graph counting, with graph-limit compactness and the qualitative simplex-removal theorem used as standard mathematical results.  No enumeration algorithm, optimization solver, graph-learning implementation, hardware performance, or faster matrix multiplication is claimed.

## 1. Statements and precise comparison

Let \(m_t(n,k)\) be the largest number of inclusion-maximal independent sets of cardinality \(k\) in a simple \(n\)-vertex graph without a \(K_t\).

**Theorem A.** For every fixed \(t\ge 3\) and \(k\ge 3\),
\[
                         m_t(n,k)=o_{t,k}(n^{k-1}).
\]
In particular, \(m_4(n,3)=o(n^2)\), positively answering Problem 3.7 in Sam Spiro's March 7, 2025 open-problem list.  In fact, for every fixed \(k\ge3,\ t\ge k+1\), the known lower bound \(m_t(n,k)\ge n^{k-1}\exp(-O_{t,k}(\sqrt{\log n}))\) shows that the power \(k-1\) is optimal, but its leading normalized density must tend to zero.  No claim of a sharp rate for this decay is made.

**Theorem B.** There are \(K_4\)-free graphs on arbitrarily large orders \(n\) with all three of the following properties:
1. every vertex belongs to a maximal independent triple;
2. there are \(n^{2-o(1)}\) maximal independent triples;
3. the chromatic number is \(\Omega(\sqrt{n/\log n})\).

The last order is best possible, up to constants, even for the broader class of \(K_4\)-free graphs possessing just one maximal independent triple. Thus the strengthened chromatic assertion in Spiro's Problem 3.8 is false even when the triple count is at its optimal power and all vertices are covered. This construction is not the earlier counterexample cited in that problem, which failed the every-vertex condition.

Primary comparators inspected on Dec 31, 2026:
- He, Nie and Spiro, *Maximal independent sets in clique-free graphs*, European J. Combin. 106 (2022), 103575, [arXiv:2108.06359v1](https://arxiv.org/pdf/2108.06359), Theorems 1.4 and 1.6, Proposition 1.5, §2 and concluding §7.  The lower bound above and the \(O(n^{k-1})\) upper bound for \(k<t\) are existing results. The stronger established triangle-free bounds for \(k=3,4\) are credited, not improved by Theorem A.
- Spiro, [Problems that I would like Somebody to Solve, March 7, 2025](https://samspiro.xyz/Research/P2Solve.pdf), page 7, Problems 3.7 and 3.8, and page 8 update crediting Ramon I. Garcia for the counterexample to the earlier version without the every-vertex condition. The question of the exact Ruzsa–Szemerédi comparison up to constant factors remains open here.
- Graphon compactness and hom-density continuity: Lovász, *Large Networks and Graph Limits*, [author's book manuscript](https://lovasz.web.elte.hu/bookxx/hombook-almost.final.pdf), Theorem 9.23 and §11, and Lovász–Szegedy [arXiv:math/0408173](https://arxiv.org/abs/math/0408173).
- Qualitative simplex removal: Gowers, *Hypergraph regularity and the multidimensional Szemerédi theorem*, [Annals of Mathematics 166 (2007), 897–946](https://annals.math.princeton.edu/wp-content/uploads/annals-v166-n3-p07.pdf), Theorem 10.1, partite simplex removal theorem (also Nagle–Rödl–Schacht–Skokan; an alternative infinitary proof by Tao [arXiv:math/0602037](https://arxiv.org/abs/math/0602037)).
- Davies and Illingworth, [arXiv:2107.12288v2](https://arxiv.org/abs/2107.12288), *The \(\chi\)-Ramsey problem for triangle-free graphs* (2022), sharp-order bounds on maximum chromatic number of triangle-free graphs (including the classical lower bound from triangle-free Ramsey constructions).

Targeted current arXiv, GitHub, and Hexagon searches for maximal independent sets of size 3 in clique-free graphs, graphon/removal bounds, and the precise Problems 3.7–3.8 found these original open statements and no equal later primary theorem. This is a bounded search rather than a universal priority assertion.

## 2. A measurable countable partition lemma

**Lemma 1.** If a symmetric measurable graphon \(W:[0,1]^2\to[0,1]\) satisfies \(t(K_t,W)=0\), it admits a countable family of pairwise disjoint measurable sets \(S_1,S_2,\ldots\) whose union has full measure, with \(\int_{S_i\times S_i}W=0\) for each \(i\).

To prove the lemma, first show by induction on \(t\ge2\) that every positive-measure measurable \(U\subset[0,1]\) contains a positive-measure subset \(S\) of zero internal integral. For \(t=2\), the entire space has zero edge integral, so choose \(U\). Otherwise if \(\int_{U^2}W=0\) choose \(U\). If it is positive, Fubini applied to the nonnegative \(K_t\)-integrand shows that for almost every \(x\in U\) the weighted integral over \(U^{t-1}\), with factors \(W(x,y_j)\) and the factors of \(K_{t-1}\), vanishes. Choose such an \(x\) with positive-measure \(B=\{y\in U:W(x,y)>0\}\); there is a positive-measure set of candidates by the positive edge integral. Since all the factors \(W(x,y_j)\) on \(B^{t-1}\) are positive, the \(K_{t-1}\)-integral on \(B\) vanishes. Apply induction with normalized restricted measure on \(B\). Equivalently, the same induction is valid on every finite-measure nonatomic measurable subset.

For the partition, in any positive remainder \(U\), let \(b(U)\) be the supremum of measures of internal-zero subsets of \(U\); it is strictly positive by the preceding argument. Repeatedly choose and remove such a subset of measure at least \(b(U)/2\). If the positive-measure remainder \(R\) survived forever, every one of the removed sets would have measure at least \(b(R)/2>0\). This contradicts disjointness and total measure one. This proves Lemma 1. A finite initial segment covers all but any prescribed positive measure.

**Lemma 2.** From any sequence of \(K_t\)-free graphs \(G_j\) with \(n_j\to\infty\), after passing to a subsequence, for each fixed \(\epsilon>0\) there is a fixed finite \(K\) and partitions of \(V(G_j)\) into \(K\) classes and an exceptional set of size at most \(2\epsilon n_j\), such that all the classes together have \(o(n_j^2)\) internal edges.

Indeed, standard compactness in cut distance gives a graphon limit \(W\) after passage to a subsequence. Use measure-preserving rearrangements of the actual graph step graphons to obtain \(\|W_{G_j}-W\|_\square=o(1)\). Equivalently the graph step functions have a measurable partition into \(n_j\) equal-mass vertex cells in this common parametrization. The continuity of \(t(K_t,\cdot)\) yields \(t(K_t,W)=0\). Take the first \(K\) classes of Lemma 1 with missing measure at most \(\epsilon\). For each \(i\le K\),
\[
  \int_{S_i^2}W_{G_j} \le \|W_{G_j}-W\|_\square=o(1).
\]
For each vertex cell \(B_v\), assign the actual vertex independently to class \(i\) with probability \(n_j\,\mu(B_v\cap S_i)\), or to the exceptional class using the remaining portion. The expected number of internal edges in the nonexceptional parts is exactly \(n_j^2/2\) times \(\sum_i\int_{S_i^2}W_{G_j}\), because the finite graph is simple (no diagonal-cell self-edges). Its expectation is \(o(n_j^2)\); the expected exceptional size is at most \(\epsilon n_j\). Markov applied with an internal-edge threshold \(o(n_j^2)\) larger than its expectation by a diverging factor, and with an exceptional-size threshold \(2\epsilon n_j\), guarantees an assignment satisfying both for all sufficiently large \(j\). No equitable-parts assumption is used.

Writing \(e_j=o(n_j^2)\) for the total internal edge count, we may discard a further \(o(n_j)\) vertices and achieve maximum internal degree \(o(n_j)\) in every remaining class: e.g. remove all vertices with internal degree exceeding \(\max(1,\sqrt{e_j})\), at most \(2e_j/\max(1,\sqrt{e_j})\). The claimed maximum is with respect to the original class and is thus an upper bound on the remaining class.

## 3. Facet multiplicity and simplex transfer (Theorem A)

For every independent \((k-1)\)-set \(B\) in any finite graph, any two distinct vertices \(u,v\) completing \(B\) to maximal independent \(k\)-sets must be adjacent: otherwise \(v\) can be added to \(B\cup\{u\}\). Thus the completion set is a clique, and in a \(K_t\)-free graph every \((k-1)\)-face belongs to at most \(t-1\) maximal independent \(k\)-sets. This is also true of nonindependent faces (zero completions).

In particular, the number of maximal independent \(k\)-sets containing any given vertex is at most \((t-1)\binom{n-1}{k-2}/(k-1)\), by counting their \((k-1)\)-faces containing that vertex. We may use the looser upper bound \((t-1)n^{k-2}\).

Suppose contrary to Theorem A that \(G_j\) are \(K_t\)-free with at least \(c n_j^{k-1}\) maximal independent \(k\)-sets, where \(c>0\) is fixed. Apply Lemma 2 with fixed \(\epsilon<c/(8(t-1))\), pass to its subsequence, and discard exceptional vertices and the further vertices of excessive internal degree. At most \((2\epsilon+o(1))(t-1)n_j^{k-1}\) of the original maximal independent sets meet a discarded vertex. At least \(c n_j^{k-1}/2\) original sets survive. They are still maximal in the original graph; we do not need a new maximality test in the induced smaller graph.

Each surviving set gives a multiset of \(k\) class labels among \(K\) labels. Keep the most frequent label multiset; its set count is still \(\Omega(n_j^{k-1})\), since \(K\) is fixed. Denote by \(r_i\) the multiplicity of each used class \(i\). Partition that class into \(r_i\) disjoint subparts by assigning each vertex independently to a slot uniformly. A chosen \(k\)-set survives transversally (one vertex per slot) with probability \(\prod_i r_i!/r_i^{r_i}>0\), a constant. Hence some split retains \(\Omega(n_j^{k-1})\) transversal original maximal independent \(k\)-sets on \(k\) disjoint parts \(V_1,\ldots,V_k\). The maximum original-graph degree within each part is still \(b_j=o(n_j)\); parts may have unequal sizes.

Greedily retain a family \(\mathcal T\) of these sets no two of which share a \((k-1)\)-face. Each chosen set can conflict with at most \(k(t-2)\) others by the clique bound, so \(|\mathcal T|\ge\gamma n_j^{k-1}\) for a fixed \(\gamma>0\).

Form the literal \((k-1)\)-uniform \(k\)-partite hypergraph \(F\) on the same vertices, consisting of the \(k\) faces of each \(T\in\mathcal T\). Every facet belongs to exactly one chosen \(T\). Every copy \(S\) of the \(k\)-vertex \((k-1)\)-uniform simplex (all \(k\) facets) in \(F\) is transversal: any two vertices lie in a common facet because \(k\ge3\), and all facets are transversal. The same observation shows \(S\) is independent in the original \(G_j\), because the vertices of each facet originally occurred in a maximal independent set.

Fix any facet \(B\) of \(F\), missing part \(i\). Write \(B\cup\{u\}\) for its unique selected maximal independent set in \(\mathcal T\), with \(u\in V_i\). If \(B\cup\{x\}\) is any simplex of \(F\) and \(x\ne u\), then \(x\in V_i\), and its independence shows that \(x\) is nonadjacent to all of \(B\). Maximality of \(B\cup\{u\}\) in the original graph necessitates the edge \(xu\). This is an edge within \(V_i\). Consequently every facet of \(F\) is in at most \(1+b_j\) simplices. Counting incidences gives at most
\[
                  |E(F)|(1+b_j)/k=O(n_j^{k-1})(1+b_j)=o(n_j^k)
\]
unlabelled simplices, and equally \(o(n_j^k)\) labelled copies. To apply Gowers's precise partite Theorem 10.1 with unequal original parts, extend each of the \(k\) parts separately to cardinality \(n_j\) by adding isolated vertices, with no new facets. This changes neither count of simplices nor the selected family. The theorem with any fixed removal parameter \(a>0\) applies eventually, since the total count is \(o(n_j^k)\). It deletes at most \(a n_j^{k-1}\) facets of each of the \(k\) possible part signatures. Choose \(a<\gamma/k\), requiring fewer than \(\gamma n_j^{k-1}\) deletions overall. No added vertex lies in a simplex and no deletions concern nonexistent facets. But the \(|\mathcal T|\ge\gamma n_j^{k-1}\) original simplices are facet-disjoint, forcing at least that many deletions. Contradiction.

The argument applies independently to every fixed \(t\) and \(k\ge3\). It does not apply to \(k=2\), where a simplex's single-vertex facets fail to certify pairwise independence and transversal parts.

## 4. Every-vertex chromatic obstruction (Theorem B)

Here is a literal construction starting from any triangle-free graph \(H\) on \(h\) vertices. Make three disjoint parts
\[
 U_1=V(H),\quad U_2=\{x_v:v\in V(H)\},\quad U_3=\{y_v:v\in V(H)\}.
\]
Inside \(U_1\) retain precisely \(H\). There are no edges inside \(U_2\cup U_3\). A vertex \(w\in U_1\) is adjacent to \(x_v\) and \(y_v\) exactly when \(w\ne v\). Call the resulting graph \(Q\). A clique can contain at most two vertices of \(U_1\) and at most one vertex of \(U_2\cup U_3\); hence \(Q\) is \(K_4\)-free. For every \(v\), \(\{v,x_v,y_v\}\) is independent, dominates every other original vertex by \(x_v\), and dominates every other bank vertex by \(v\). Thus these \(h\) maximal independent triples cover every vertex and each uses all three parts. The induced copy of \(H\) guarantees \(\chi(Q)\ge\chi(H)\).

Now take the established tripartite Ruzsa–Szemerédi construction \(R\) having \(h^{2-o(1)}\) triangles on \(O(h)\) vertices, each edge lying in exactly one triangle, with all vertices in a triangle after removal of isolated vertices. The following explicit description suffices. Choose a set \(A\subset\{0,\ldots,h-1\}\) of size \(h^{1-o(1)}\) with no nonconstant three-term arithmetic progressions (classical Behrend construction). For every integer \(z\in\{0,\ldots,h-1\}\) and \(a\in A\), put a triangle on the three part-labelled positions \(z,\ z+a,\ z+2a\), and include just the edges of these triangles. The parts lie in intervals of length at most \(h,2h,3h\). Any triangle of the resulting tripartite graph has differences \(a,b,2c\) with \(a,b,c\in A\) satisfying \(a+b=2c\). Thus \(a=b=c\) and it is an inserted triangle; each edge then determines \(z,a\) uniquely. There are exactly \(h|A|\) triangles. For completeness, for all sufficiently large \(h\) the large progression-free set comes by using \(d=\lfloor\sqrt{\log h}\rfloor\) base-\(2s\) digits in \(\{0,\ldots,s-1\}\), where \(s=\lfloor h^{1/d}/2\rfloor\), and restricting to a most frequent fixed value of the sum of squared digits. Its size at least \(s^d/(1+d(s-1)^2)=h^{1-o(1)}\); the base representation is within range, no carries occur in the equation of a three-term progression, and the midpoint of two distinct vectors of equal Euclidean norm has strictly smaller norm.

Let \(P\) be the cross-part complement of \(R\), with parts \(A_1,A_2,A_3\) and no within-part edges. It is \(K_4\)-free. Each triangle of \(R\) is an independent triple in \(P\). If a different vertex \(z'\) could be added, it belongs to a part already used, and it would form another \(R\)-triangle with the other two vertices, sharing their edge. This contradicts the unique-triangle property. Thus these triples are maximal, use all three parts, cover every vertex, and number \(h^{2-o(1)}\).

Use disjoint copies of \(P\) and \(Q\). Add only all edges between \(A_i\) and \(U_i\) for \(i=1,2,3\) (no other edges between the two graphs). Call this final graph \(G\). A mixed clique cannot contain two vertices of \(P\): any neighbor on the \(Q\) side forces them into a common \(A_i\), which is independent. A mixed \(K_4\) with one vertex of \(P\) would require a triangle within one \(U_i\), which is impossible since \(U_1\) is triangle-free and \(U_2,U_3\) independent. No \(K_4\) lies on either original side. Hence \(G\) is \(K_4\)-free. Each of the designated transversal triples on either side remains independent and dominating on its own side, and also dominates every vertex on the other side by the same-index cross-part complete edges. Consequently all vertices are covered by maximal independent triples and there are at least \(h^{2-o(1)}\) such triples. The total \(n\) lies between \(3h\) and \(9h\); thus this count is \(n^{2-o(1)}\).

By the sharp-order classical triangle-free chromatic growth \(\max_{|V(H)|=h}\chi(H)=\Theta(\sqrt{h/\log h})\), choose \(H\) attaining the lower order. Then \(\chi(G)\ge\chi(H)=\Omega(\sqrt{n/\log n})\). For the converse, in any \(K_4\)-free \(n\)-vertex graph with a maximal independent triple \(\{a,b,c\}\), partition vertices outside it into three disjoint classes according to a neighbor in that triple (at least one exists by maximality). Each class is contained in the neighborhood of a vertex in a \(K_4\)-free graph and is triangle-free. The classical order upper bound on the chromatic number of each class and one further color for the triple give \(O(\sqrt{n/\log n})\). This proves the claimed sharp order.

Existence of the pure triangle-free \(H\) with high chromatic number and the standard progression-free set are prior ingredients. The new construction is the simultaneous preserved covering by maximal triples, K4 avoidance and import of an arbitrary induced triangle-free graph without loss of the \(n^{2-o(1)}\) triple count.

## 5. Exact controls and limitations

The accompanying standard-library Python fixture passed the full SHA-256 manifest and a cold byte-identical replay, with 3,514,721 exact checks on 33,864 small graphs, 82,957 physical selected independent sets, 83,274 actual simplices (1,983 alternative completion incidences), 240 rational rounding instances, and 441 actual two-side graphs on 15,075 total vertices. It is a small finite verification of the literal combinatorial and fractional-partition identities used above, including the actual maximality and facet-completion checks, the physical simplex projection and count, and the complete two-side graph construction. It is not a finite test offered as proof of the graph-limit or hypergraph-removal theorems. Those are standard analytic existence theorems invoked in §2–3. No efficient enumeration routine is proposed. All claims are theoretical extremal statements only.
