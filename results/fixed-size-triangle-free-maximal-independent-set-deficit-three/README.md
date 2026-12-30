# A fixed three-coordinate deficit for triangle-free maximal independent sets

## Theorem and prior scope

Let \(m_3(n,k)\) be the largest possible number of inclusion-maximal independent sets of cardinality \(k\) in a simple triangle-free graph on \(n\) vertices. There is an **absolute fixed integer \(k_0\)** such that, for every fixed \(k\ge k_0\),
\[
 m_3(n,k)=O_k(n^{k-3}).
\]
In particular this proves Conjecture 7.2 of He–Nie–Spiro, *Maximal independent sets in clique-free graphs*, European J. Combin. 106 (2022), 103575, [arXiv:2108.06359](https://arxiv.org/pdf/2108.06359), §7, pp. 15–16. Their Theorem 1.6 and subsequent discussion give \(O_k(n^{k-2})\) for \(k\ge4\), and explicitly ask for some \(k>4\) with exponent \(k-3\). Our result does not settle their stronger Conjecture 7.1 (\(O_k(n^{k/2})\) for all \(k\ge4\)), does not improve the specific \(k=5\) bound, and does not claim a remotely small \(k_0\). The theorem is purely extremal; no graph enumeration, optimization, or hardware claim.

The proof is a rich-core pruning argument on ordinary set families followed by a fixed small, independently checkable finite obstruction. This obstruction admits an elementary propositional certificate: sixteen one-leaf refutations on four indices and two short binary refutation trees on six indices. Both the infinite reduction and the finite clause-to-graph translation are given below; \`certificate.json\` contains literal proof trees and \`verify.py\` checks them, without invoking any external solver.

Current prior-art gate, 30 December 2026: the original direct PDF identifies exactly this question. Searches on arXiv, GitHub/Hexagon and 2025–26 literature for the authors, title, fixed-size counts and Conjecture 7.2 returned no equal-scope resolution. In particular, Bourgeois–Della Croce–Escoffier–Paschos, *Fast algorithms for MIN INDEPENDENT DOMINATING SET*, Discrete Appl. Math. 161 (2013), 558–572, [DOI](https://doi.org/10.1016/j.dam.2012.01.003), §5.3 Lemma 8/Proposition 5, has exponential bounds for cardinality proportional to \(n\), not the claimed fixed-\(k\) three-coordinate deficit. The unrelated 2026 papers on the number of all independent sets, on finding a large independent set, and on total counts with specified matching number do not answer this question. This is a conservative public-prior search, not an assertion that no unpublished proofs exist.

## 1. Transversal reduction and removal of large outside neighbourhoods

By He–Nie–Spiro Lemma 4.1, a triangle-free graph with \(M\) maximal independent sets of size \(k\) has an induced \(k\)-partite subgraph with at least \((4k)^{-k}M\) such sets transversal to its \(k\) independent parts. For completeness, if there is at least one size-\(k\) maximal independent set, it and the sets of other vertices first adjacent to each of its \(k\) vertices partition the graph into \(k+1\) independent classes. Pigeonhole the class multiplicities of the counted sets (fewer than \(4^k\) possibilities), discard unused classes, and subdivide each used class of multiplicity \(c\) into \(c\) independent parts. Averaging over all such subdivisions makes a fixed counted set transversal with probability \(\prod c!/c^c\ge k^{-k}\). Every surviving original maximal set remains maximal in the induced subgraph. Hence it suffices to bound the number of transversal maximal independent sets in a fixed \(k\)-partite triangle-free graph.

Write a transversal as \(T=\{x_1,\ldots,x_k\}\), where \(x_i\) is in part \(i\). Call \(T\) bad if some \(v\notin T\) has at least four neighbours in \(T\). The number of bad sets is at most
\[
 n\sum_{j=0}^{k-4}\binom nj=O_k(n^{k-3}).
\]
Indeed, fix the witness \(v\) and \(R=T\setminus N(v)\), of size at most \(k-4\). Since \(N(v)\) is independent, maximality gives
\[
 T\cap N(v)=\{w\in N(v):N(w)\cap R=\varnothing\}.
\]
Thus \(v,R\) determine all of \(T\). In the remaining family \(\mathcal F\), every outside vertex has at most three neighbours in every counted set. We always retain maximality in the original fixed graph, not merely in a restricted family of sets.

## 2. A hereditary rich-core pruning lemma

This purely set-theoretic lemma does not use any intersection-semigroup or homogeneity theorem.

Let \(\mathcal A\) be a family of transversals of disjoint parts on at most \(n\) vertices. Fix integers \(s\ge2\) and \(k\ge3\). A proper subset \(C\) of a transversal is *rich in \(\mathcal A\)* if there are \(s\) distinct members of \(\mathcal A\) containing \(C\) whose sets outside \(C\) are pairwise disjoint. Richness only decreases when members of \(\mathcal A\) are removed.

There exists a subfamily \(\mathcal A^*\) with
\[
 |\mathcal A\setminus\mathcal A^*|\le
 B\,n^{k-3},\qquad B=6(s-1)^3\binom{k}{3},
 \tag{1}
\]
such that for each \(T\in\mathcal A^*\) and each triple \(J\subseteq[k]\), there is a nonempty \(D\subseteq J\) for which \(T\setminus\{x_i:i\in D\}\) is rich **in \(\mathcal A^*\)**.

Proof. Repeatedly remove a member \(T\) that fails this property for some triple \(J\), using one such \(J\) to charge the removal. If a core \(C\) of size \(k-d\), \(1\le d\le3\), is not rich in the current family, a maximal family of pairwise disjoint nonempty petals outside \(C\) has at most \(s-1\) members. The union \(H_C\) of those petals has at most \(d(s-1)\) vertices and meets every current petal of any member containing \(C\). Choose and freeze such a set at the first time that \(C\) is queried and found nonrich; it remains valid at all later times for this removal process. This also covers a core having no petals, with empty \(H_C\).

Fix a charge triple \(J\) and a particular core \(C\) on the complement of \(J\). Each removed \(T\) with this charge and core has a nonrich \(C\). Choose \(a\in (T\setminus C)\cap H_C\), from at most \(3(s-1)\) possibilities, using a fixed order. The larger core \(C\cup\{a\}\) is also nonrich since the remaining two coordinates form a nonempty subset of \(J\); choose \(b\in(T\setminus(C\cup\{a\}))\cap H_{C\cup\{a\}}\), from at most \(2(s-1)\) possibilities. Finally \(C\cup\{a,b\}\) is nonrich, giving at most \(s-1\) possibilities for its last completion vertex \(c\). Each \(C,a,b,c\) determines the deleted member, so there are at most \(6(s-1)^3\) such removals per fixed \(C,J\), over the entire process, not merely one round. The number of possible \(C\) is at most \(n^{k-3}\). This proves (1); termination leaves exactly the stated property. In particular, the repeated pruning has no factor depending on the number of rounds.

## 3. Force all triple-core flips on one fixed collection of indices

A one-coordinate replacement between two distinct maximal independent transversals is impossible: both differing vertices are in the same independent part and the first set fails to dominate the second vertex. For a fixed transversal \(T\) in a subfamily \(\mathcal A\), form the abstract graph on \([k]\) whose edges are pairs \(\{i,j\}\) for which \(T\setminus\{x_i,x_j\}\) is rich in \(\mathcal A\).

This graph is triangle-free. If pairs \(\{i,j\},\{j,\ell\},\{\ell,i\}\) were all rich, take replacements \(A,B,C\in\mathcal A\), respectively different from \(T\) on exactly these pairs. Existence follows from \(s\ge 3\): among disjoint petals at most two meet the two replaced vertices of \(T\). Denote new vertices by \(a_i,a_j\), \(b_j,b_\ell\), \(c_\ell,c_i\) in their indicated parts. Each is adjacent to exactly one vertex of \(T\), namely its *other* replaced vertex: it is nonadjacent to all retained members by independence, nonadjacent to its own part, and adjacent to some member of \(T\) by maximality. For example, \(b_\ell\) and \(a_i\) share neighbour \(x_j\), so cannot be adjacent. But \(A\) must dominate \(b_\ell\) after removing \(x_j\); therefore \(b_\ell\sim a_j\). The same reasoning gives \(c_i\sim b_\ell\) and \(a_j\sim c_i\), a forbidden triangle on three different parts.

Choose an integer \(M\) large enough for the finite Ramsey applications in §5 below, then choose \(k_0\ge \max(5,R(3,M))\) where \(R\) is the ordinary graph Ramsey number. Fix any \(k\ge k_0\), and choose \(s>k+3\binom M3\). All these choices are absolute or depend just on the fixed \(k\), not on \(n\).

Apply §2 to \(\mathcal F\), obtaining \(\mathcal F_1\) after deleting at most \(B n^{k-3}\). For every \(T\in\mathcal F_1\), the rich-pair graph just defined relative to \(\mathcal F_1\) has an independent set \(I_T\) of size \(M\), by Ramsey's theorem. Pigeonhole one common \(I\) (at most \(\binom kM\) possibilities), retaining a family \(\mathcal F_2\) of size at least \(|\mathcal F_1|/\binom kM\) for which there are no rich pair cores inside \(I\), relative to \(\mathcal F_1\), for any of its members. Apply §2 again, now within \(\mathcal F_2\). The surviving \(\mathcal F_3\) has the property of §2 relative to itself, and nonrich pairs inside \(I\) remain nonrich because we only removed members. Single-coordinate replacements remain impossible. Consequently **for every \(T\in\mathcal F_3\) and every triple \(J\subseteq I\), the full core obtained by omitting exactly \(J\) is rich in \(\mathcal F_3\)**.

If \(|\mathcal F|>(1+\binom kM)B n^{k-3}\), the two deletion bounds and the pigeonhole guarantee \(\mathcal F_3\ne\varnothing\). We show this is impossible.

## 4. The two-neighbour constraint

Fix \(T_0\in\mathcal F_3\) and let the vertices in its parts outside \(I\) be fixed. Work with members of \(\mathcal F_3\) agreeing there with \(T_0\). Any vertex \(v\) outside such a member \(T\) that has no neighbour in those fixed parts has at most two neighbours in \(T\).

Indeed the removal in §1 ensures at most three. If it has exactly three, their indices \(J\) lie inside \(I\). By §3, the core omitting \(J\) is rich *in \(\mathcal F_3\)*. Among the \(s>4\) disjoint petals select one avoiding \(v\) and all three omitted original vertices. The resulting replacement \(T'\) agrees outside \(J\). Each of its three fresh vertices, being outside \(T\), must have a neighbour in \(T\), and such a neighbour must lie in the omitted triple \(J\) because the fresh vertex is independent of every retained vertex. That neighbour is also a neighbour of \(v\). Triangle-freeness forbids \(v\) from being adjacent to any fresh vertex. It is also nonadjacent to every retained vertex and is not in \(T'\), contradicting maximality of \(T'\).

For each triple \(D\subset I\) choose a replacement \(T_D\in\mathcal F_3\) agreeing with \(T_0\) outside \(D\). By richness, its three fresh vertices \(y_{D,i}\) (\(i\in D\)) can be chosen mutually distinct across every triple and different from all vertices of \(T_0\): at each step at most \(k+3\binom M3\) unwanted vertices forbid at most that many of the pairwise disjoint petals, and the bound on \(s\) leaves a petal. These vertices are nonadjacent to every fixed outside-\(I\) member of \(T_0\).

For each \(y_{D,i}\) let \(L(D,i)\subseteq D\setminus\{i\}\) be the indices of its neighbours in \(T_0\). This set is nonempty by maximality of \(T_0\), independence with retained vertices, and the independent part \(i\). The union of the three label sets over \(i\in D\) is \(D\) by maximality of \(T_D\) on the three omitted base vertices.

For different triples \(D,E\), the vertex \(y_{D,i}\) is outside \(T_E\) and has no neighbour in the fixed parts. Its retained old neighbours in \(T_E\) are exactly those with indices in \(L(D,i)\setminus E\). Therefore the number of its neighbours among the three fresh vertices of \(T_E\) is at most
\[
 2-|L(D,i)\setminus E|.
 \tag{2}
\]
If that label difference is empty, the number is at least one, by maximality of \(T_E\). This stronger upper bound, not just triangle-freeness or domination, is essential.

## 5. Ramsey flattening of the finite pattern

Choose \(M\) as follows; the finite Ramsey theorem guarantees existence, no quantitative estimate is required.

For every 3-subset \(D\subset I\), colour it by its three label subsets \(L(D,i)\), expressed in order positions \(0,1,2\). For each \(h\) in \(\{4,5,6\}\), colour every \(h\)-subset \(U\subset I\) by all adjacencies between the labelled fresh vertices indexed by its 3-subsets, in the order positions of \(U\). Thus the colour is a finite bit string of bounded length depending just on \(h\) (with all roles and pairs in a prescribed order). Iterated finite hypergraph Ramsey gives one 6-subset \(K\) of \(I\) on which all the 3-,4-,5-,6-colourings are individually homogeneous. For instance choose \(M\) by composing the finite Ramsey numbers for these four fixed palettes and desired terminal size six, in reverse order. Restriction after each step preserves previous homogeneity. We identify the order of \(K\) with the six consecutive abstract indices.

Thus each triple has the same label mask \((m_0,m_1,m_2)\), where the \(r\)-th nonzero mask is a subset of the other two positions, and \(m_0\lor m_1\lor m_2=7\). The possible triples of masks comprise exactly eighteen cases, generated explicitly by
\[
 m_0\in\{2,4,6\},\quad m_1\in\{1,4,5\},\quad
 m_2\in\{1,2,3\},\quad m_0\lor m_1\lor m_2=7.
\]

For each possible edge between distinct fresh vertices \(y_{D,i},y_{E,j}\), the edge cannot exist if \(D=E\), \(i=j\), or their old-neighbour label sets intersect (independence of a replacement, of each part, or triangle-freeness). Otherwise its existence is a Boolean variable determined by the order type of the pair of triples and the two roles. Precisely, sort \(D\cup E\) and write a word of digits 1, 2, 3 for elements in only \(D\), only \(E\), or both, respectively. Append the two role numbers \(r,t\in\{0,1,2\}\) as a suffix \`/rt\`. Exchanging \(D,E\) interchanges 1 and 2 in the word and \(r,t\) in the suffix. Choose the lexicographically smaller of these two keys as the variable. Equal keys have equal actual edges by the Ramsey homogeneity for \(|D\cup E|\) and symmetry. There is no assumption of independence between edge variables.

For a fixed mask and a fixed ordered index set of size \(h=4\) or \(6\), construct the following necessary clauses:
* For each fresh vertex \(a=y_{D,i}\) and each other triple \(E\), list the allowed edge literals connecting \(a\) to the three fresh vertices of \(T_E\). Let \(c=|L(D,i)\setminus E|\). If \(c=0\), at least one listed variable must be true. If \(c=2\), all listed variables must be false. If \(c=1\), no two listed positions can both be true. If \(c=0\) and all three positions are allowed, no three can all be true. These are precisely the relevant clauses from (2) and the domination condition. Repeat-variable positions are retained when making the clauses, then duplicate literals in a clause are removed. A clause with no literals is false.
* For every triple of distinct fresh vertices, if all three pair edges are allowed, prohibit all three simultaneously. This is triangle-freeness.

A graph satisfying our infinite hypotheses would yield a truth assignment satisfying all of these finite clauses. For the sixteen masks below other than the two derangements, use just any four indices of the homogeneous six-set. For the derangements use all six.

## 6. Exact finite obstruction

Here is the complete certificate inventory (variables, distinct clauses, binary proof-tree nodes):

| mask | indices | vars | clauses | nodes |
|---|---:|---:|---:|---:|
| 2,4,1 | 6 | 229 | 6679 | 183 |
| 2,4,3 | 4 | 27 | 43 | 1 |
| 2,5,1 | 4 | 26 | 39 | 1 |
| 2,5,2 | 4 | 27 | 41 | 1 |
| 2,5,3 | 4 | 19 | 20 | 1 |
| 4,1,2 | 6 | 229 | 6679 | 189 |
| 4,1,3 | 4 | 27 | 41 | 1 |
| 4,4,3 | 4 | 26 | 39 | 1 |
| 4,5,2 | 4 | 26 | 39 | 1 |
| 4,5,3 | 4 | 20 | 21 | 1 |
| 6,1,1 | 4 | 26 | 39 | 1 |
| 6,1,2 | 4 | 27 | 43 | 1 |
| 6,1,3 | 4 | 19 | 21 | 1 |
| 6,4,1 | 4 | 27 | 41 | 1 |
| 6,4,3 | 4 | 19 | 21 | 1 |
| 6,5,1 | 4 | 20 | 21 | 1 |
| 6,5,2 | 4 | 19 | 20 | 1 |
| 6,5,3 | 4 | 12 | 1 | 1 |

A node of the attached static tree is either \`null\` (refutation leaf) or a triple \`[key, false_child, true_child]\`. At each node first propagate unit clauses until there is an empty unsatisfied clause or until no more literals are forced. Each unit assignment preserves any satisfying completion, because all other literals in that clause are already false. At a \`null\` leaf the checker requires a conflict. At an internal node it requires no conflict and that the indicated variable is unassigned, and checks both Boolean assignments recursively. By induction on the finite tree, a verified root has no satisfying assignment. The checker generates the necessary clauses from §5 directly on the actual finite indexed triples, checks exact coverage of all eighteen masks, checks the tree format and both branches, and outputs a deterministic report. It neither finds an independent set nor searches for a graph on arbitrary input. In particular, the obstruction is an exhaustive proof certificate, not a random test or a black-box claim of unsatisfiability.

Every one of the eighteen trees is a refutation, so the homogeneous six-index configuration from §5 is impossible. This contradicts nonemptiness of \(\mathcal F_3\). Together with the deletion bound (1), the bad-set count in §1, and the transversal reduction, this proves the theorem for every fixed \(k\ge k_0\).

## Exact replay

Run \`shasum -a 256 -c SHA256SUMS\`, then \`bash replay.sh\` (Python 3 standard library only). The proof depends on the finite refutation, not on any stress-test extrapolation. This packet preserves the separation between the general mathematical proof and all finite controls. No runtime, enumeration, or practical speedup claim is made.
