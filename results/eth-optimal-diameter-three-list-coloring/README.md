# Deterministic diameter-three List-3-Coloring at the ETH-optimal exponent

**Theorem.** For every simple undirected graph on `n` vertices of diameter at most three, ordinary and list 3-colorability (one common palette of three named colors) can be decided, and a coloring found when one exists, deterministically in

\[
2^{O(\sqrt n\,\log^{5/2}(n+1))}.
\]

The polynomial exponent of `n` in the exponent is therefore `1/2`, matching the ETH lower bound up to polylogarithms. This is not a log-factor-optimal claim, a counting theorem, a claim about arbitrary three-element lists from an unlimited palette, or a hardware performance claim. The new ingredient is a polytime certificate of a forbidden ternary assignment on every sufficiently large vertex set, via cut decomposition of a terminal-labeled witness graph. It does not merely optimize a branching threshold in the previous algorithm.

## 1. Dense terminal-label graphs admit an elementary contradiction

Let `J` be a finite simple bipartite graph with `h` vertices. Its vertices have labels in a finite set `U`. Assume that adjacent labels are different and that, globally, there is at most one edge for each unordered pair of labels. Consequently, every vertex has at most one neighbor of any specified label. We seek a map `c:U->{0,1,2}` such that `J` cannot be properly colored using the lists

\[
L_x=\{0,1,2\}\setminus\{c(\operatorname{label}(x))\}.
\tag{1}
\]

We show that this map exists, and can be found in polynomial time, whenever

\[
|E(J)|>4h\lceil\log_2 h\rceil. \tag{2}
\]

For `h=0,1` the strict inequality is impossible. Repeatedly split a vertex set `W` into nonempty parts `A,B` if the number of edges between the parts in the induced graph on `W` is at most `4 min(|A|,|B|)`. If this process ends only in singletons, charge each deleted edge to its endpoint on the smaller side of the split (fixed ties). Every vertex can be on a charged side at most `ceil(log2 h)` times, since each such split at least halves the size of its current part. Each split has at most four times the number of vertices on its charged side in deleted edges. Therefore the total number of edges is at most the right side of (2), a contradiction. This accounting is a bound on total charges per vertex occurrence in a smaller part; it does not assert four edges per individual vertex per split.

Thus there is an induced subgraph `K` on at least two vertices such that for every partition of its vertices into `A,B`, both nonempty,

\[
|E_K(A,B)|>4\min(|A|,|B|). \tag{3}
\]

The decomposition is used only for existence. The algorithm below will not solve a cut-optimization problem. In particular (3) implies minimum degree at least five. Choose an edge `xy` from the left to the right part of `K`. By minimum degree and distinct neighbor labels, there is a vertex `z` outside the two labels of `x,y` and a neighbor `w` also outside those two labels. Orient `zw` from the left to the right part, interchanging its endpoints if needed. The four labels are distinct, since adjacent labels differ.

Write `P` for these four labels. Deleting all vertices with labels in `P` from `K` leaves a nonempty connected graph: the minimum degree gives at least six distinct labels in `K`, and if the remainder had at least two components, a component with at most `|V(K)|/2` vertices would have all its outgoing edges going to deleted vertices. It has at most four such edges per vertex. This contradicts (3). Also each marked endpoint `x,y,z,w` has at least one neighbor in that connected remainder because its original degree is at least five and it has at most one neighbor for each of the four removed labels.

Give every other label color 0, the labels of `x,y` colors 1,2 respectively, and those of `z,w` colors 2,1 respectively. On the connected remainder all lists in (1) are `{1,2}`. Its coloring must put either 1 on the left part and 2 on the right, or the reverse. In the first orientation the marked endpoints `x,y` each see the opposite color at a remainder neighbor and forbid their own side color by (1). Both must be 0, contradicting their adjacency. In the other orientation the same argument applies to `z,w`. This proves impossibility.

**Polynomial certificate search.** The proof does not require finding `K`. Find any bipartition of `J`, enumerate pairs of edges oriented left-to-right with four distinct labels, and temporarily delete all vertices carrying the four labels. Check whether there is a connected component of the remainder containing a neighbor of each of the four endpoints. If so return the indicated label assignment; the two-orientation contradiction applies to that component in the full `J`. The proof exhibits such a pair in `K`, whose surviving connected part lies within one such component in `J`. The bipartition of `J` restricted to `K` supplies the two parts (a simultaneous reversal only reverses which orientation contradicts which edge). There are at most `|E(J)|^2` edge pairs and the component tests and label checks are polynomial. No optimization oracle is needed. If `J` is not bipartite to begin with, the assignment giving every label color 0 is already impossible.

## 2. Terminal nogoods at square-root scale

Let `G` have diameter at most three and `n>=2`. Put `L=ceil(log2 n)` and choose an integer `s<=n` satisfying

\[
\binom{s}{2} > n+16n L. \tag{4}
\]

Every `s`-element vertex subset `S` admits an assignment of the three colors which extends to no proper coloring of `G`. Moreover, such an assignment can be computed deterministically in polynomial time. This is a statement about all assignments, not just assignments respecting some specified lists.

If `S` contains an edge, color all of `S` with 0. Otherwise `S` is independent. If a vertex outside `S` has at least three neighbors in `S`, give three such terminals colors 0,1,2 respectively and assign the others arbitrarily. This makes its coloring impossible. In the remaining case every nonterminal has at most two terminal neighbors. At most `n` unordered terminal pairs have a common neighbor: each nonterminal witnesses at most one such pair. The other pairs are nonadjacent and have no common neighbor, so each has distance exactly three. For every such pair `{u,v}`, orient it according to a fixed order on `S` and choose one three-edge witness `u-x-y-v` in the original graph. As `S` is independent, both internal vertices are outside `S`, are distinct, and each has a terminal neighbor. This uses only the diameter promise and inspection of local neighborhoods.

Assign every nonterminal vertex with terminal neighbors a single label chosen from those neighbors. For the proof of existence choose independently and uniformly from its one or two possibilities. A selected witness is called retained if its internal labels become `u` and `v`, respectively. As `x!=y`, each witness is retained with probability at least `1/4`. Thus by linearity of expectation there is a label choice retaining at least one fourth of the selected witnesses. It can be found deterministically by fixing the labels one by one to maximize conditional expected retained count, with remaining labels still independent and uniform. Each path contributes `0,1/4,1/2,1`; comparison of scaled integer sums suffices, and each choice can inspect the whole polynomial-size witness list.

Let `J` have the labeled nonterminals as vertices, and the internal edge of each retained witness as its edges. There is at most one witness per unordered terminal pair. Two retained witnesses of different pairs cannot use the same physical edge because its endpoint labels fix the unordered pair. Thus `J` is simple, its edges are between different labels, at most one edge has any given pair of labels, and

\[
|E(J)| \ge \tfrac14(\binom{s}{2}-n)>4nL\ge4|V(J)|\lceil\log_2|V(J)|\rceil. \tag{5}
\]

If `J` is nonbipartite choose the all-zero terminal assignment. Otherwise apply Section 1. Give `S` the returned label colors (including 0 for unused labels). In any proper extension in `G`, each labeled vertex must avoid the color of its label because it is an actual neighbor of that terminal in `G`. Its restriction to the edges of `J` would therefore be a coloring from the impossible lists (1). The certificate is sound even though we discard other original edges, and even when a nonterminal has a second terminal neighbor. Every test uses polynomial time and elementary finite combinatorial operations.

For asymptotic estimates let `s` be the smallest integer satisfying (4). It is `O(sqrt(n log(n+1)))`; when it exceeds `n` the instance size is bounded by an absolute constant because `n/log(n+1)` tends to infinity. In that case brute force is sufficient. There is no assumption concerning maximum degree, girth, minimum degree, or regularity.

## 3. From terminal nogoods to the exact decision/search algorithm

We apply the domain-reduction theorem of Philip Whittington, *Quasipolynomial 3-Coloring of Diameter-2 Graphs via Domain Reduction from Nogoods*, arXiv:2612.35129v1 (21 Dec 2026), Theorem 3 and Section 4, directly to the code of proper colorings with full domains `{0,1,2}`. This theorem concerns arbitrary implicit finite-alphabet codes with a polynomial-time oracle for one forbidden word on each `s`-element coordinate subset. It provides at most `exp(O(s log^2(n+1)))` domain boxes, in that same time bound for a fixed alphabet; each box reduces every domain to at most two values and all proper colorings are covered. This is the earlier general theorem, not a novelty claim here. For completeness its relevant mechanism is as follows.

Store one known forbidden pattern on each scope of size `s`. During a left-to-right coordinate scan retain at most one forbidden pattern per scope of size at most `s`. A projection deletes all records involving the scanned coordinate; an exact slice retaining color `b` additionally strips that coordinate from records that specify `b`, using such stripped records when the shorter missing-scope record is absent. Both operations preserve sound certificates for their respective projected and sliced codes; all scopes still of size `s` remain certified. Let `Phi` count uncertified scopes of size < `s`. Projection never increases `Phi`. To compare the three exact-slice potentials, pair each smaller remaining scope `T` with its old superset `T+{v}`. If the short scope was certified it contributes zero to all slice potentials. If only the long scope was certified it contributes at most two, and if neither was certified it contributes at most three. The latter is at most two per old uncertified scope. For scopes of size `s-1` the long one was certified. Thus the sum of the three child potentials is at most `2 Phi`, so the minimum exact-slice potential is at most `2 Phi/3`.

Take the minimizing color with deterministic ties. Either exclude it from the scanned coordinate's domain and project, or retain it alone and exact-slice. Along a target solution's choices, the table is sound and the suffix code nonempty, so the empty scope remains uncertified and `Phi>=1`. Initially `Phi<=sum_{i<s} binom(n,i) <= (n+1)^s`; hence at most `O(s log(n+1))` singleton-retaining choices can occur along a solution's path. Enumerate sets of positions of these choices and replay, using the complement branch elsewhere. The replays are deterministic, and at most `(n+1)^{O(s log(n+1))}` occur, each scanning a table of at most `(n+1)^s` entries. Every solution lies in a replayed box by following its actual colors. This proves the claimed covering and time estimate; boxes are even disjoint at their first divergent exact-slice decision, though disjointness is not needed here.

For arbitrary input lists intersect these boxes with the original lists. Within each box, use the standard polynomial-time reduction of two-list coloring to 2-SAT (one Boolean variable for the two possible colors at each vertex; singleton/empty lists and edges give unit/binary constraints). Return no if every box is infeasible, and otherwise recover a coloring from the first feasible box. Neither the reduced graph nor its list instance is required to remain in a diameter-three graph class: it is the unchanged original graph with lists of size at most two. The initial certificates for full domains remain valid under any supplied list restrictions. The overall deterministic time is `exp(O(s log^2(n+1)))`, giving the stated theorem. We make **no exact-counting claim**, since counting arbitrary two-list colorings has different complexity and Whittington's counting argument specifically exploits diameter two.

## 4. Prior art, significance, and exact replay

* Mertzios and Spirakis, *Algorithms and Almost Tight Results for 3-Colorability of Small Diameter Graphs*, Algorithmica 74 (2016), DOI [10.1007/s00453-014-9949-6](https://doi.org/10.1007/s00453-014-9949-6), [arXiv:1202.4665](https://arxiv.org/abs/1202.4665): establish NP-completeness and the ETH lower bound excluding `2^{o(sqrt(n))}` on the entire diameter-three class, even under substantial additional promises. This is the benchmark for the exponent, not a claim of an unconditional lower bound.
* Dębski, Piecyk, and Rzążewski, *Faster 3-coloring of small-diameter graphs*, ESA 2021/SIDMA 2022, [arXiv:2104.13860](https://arxiv.org/abs/2104.13860): earlier diameter-three exponent 2/3 up to logs.
* Groenland, Koerts, and Spirkl, *Faster 3-Colouring Algorithm for Graphs of Diameter 3*, WG 2026, [DOI 10.4230/LIPIcs.WG.2026.19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol376-wg2026/html/LIPIcs.WG.2026.19/LIPIcs.WG.2026.19.html), [arXiv:2601.13072](https://arxiv.org/abs/2601.13072): Section 6 identifies the exponent gap; their Theorem 1 has time `2^{O(n^{2/3-epsilon})}` for every fixed `epsilon<1/33`, with 1/2 previously an ETH-based candidate for the optimal exponent. The terminal-label cut certificate here closes that power gap (not the logs), without their high-degree branching or random neighborhood sampling.
* Whittington, [arXiv:2612.35129v1](https://arxiv.org/html/2612.35129v1), Sections 1.1, 3 and 4: prior general domain-reduction tool and special diameter-two nogood construction. The general replay is fully credited above. Our Section 2 is the additional diameter-three nogood theorem, which their paper does not state; their diameter-three discussion cites the WG 2026 bound.
* Albert, Brause, Krone and Scheder, [arXiv:2612.30951v1](https://arxiv.org/abs/2612.30951), Dec 18, diameter-two quasipolynomial algorithm via list learning; Chaplick et al., [arXiv:2612.40639v1](https://arxiv.org/html/2612.40639v1), Dec 24, diameter-two polynomial-time list-coloring. Neither is a subexponential exponent improvement for diameter three. We make no new diameter-two claim.

Current direct prior gate (Dec 30, 2026): arXiv/2025–26, GitHub and Hexagon searches for diameter-three list coloring, optimal ETH exponent, square-root and nogood algorithms, and direct reading of the above December preprints and WG 2026 theorem found no equal-scope diameter-three exponent-1/2 upper bound. This is a theoretical worst-case algorithm for a fixed graph promise, not a measured GPU or LLM result. The exact Python verifier exercises terminal-pair selection/label rounding, both elementary contradictions, dense cut certificates, and finite domain-replay controls; it complements rather than substitutes for the asymptotic proof.

Run `bash replay.sh`: standard Python 3, deterministic integer arithmetic and literal comparison to the frozen JSON. No graph optimizer or numerical solver is used.
