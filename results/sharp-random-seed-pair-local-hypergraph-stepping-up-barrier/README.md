# The \(1/5\) exponent is optimal for binary pair-local random-seed stepping-up

Candidate theorem for review, 30 December 2026.

## Result and scope

Fix \(D\) and an ordered set \([D]\) of splitting levels. Give each unordered pair of levels a seed colour in \(\{0,1\}\), independently and uniformly at random. The vertices of the lifted 4-uniform hypergraph are the \(2^D\) binary words indexed by the levels, ordered with their highest differing level most significant. A pair-local rule decides whether a quartet is an edge (red) from:
* the relative order and equality pattern of its three adjacent splitting levels; and
* the seed colours of all pairs of distinct levels in that quartet.

The rule has no other information about the words, the level numbers, or the seed. It may be chosen after observing the entire seed. Let \(\mathcal R\) be the class of **all** such rules. The result is
\[
  \Pr\!\left[
    \min_{\substack{R\in\mathcal R\\H_R\text{ is }K_5^{(4)}\text{-free}}}
      \alpha(H_R)=\Theta((\log D)^5)
    \right]=1-o(1),
\tag{1}
\]
where the displayed asymptotic means there exist absolute positive constants in the two inequalities, simultaneously for every sufficiently large \(D\). The minimum is nonempty for every seed.

Thus on almost every seed the largest lifted order \(2^D\) that such a rule can certify with independent sets of size less than \(n\) has \(\log\log(2^D)=O(n^{1/5})\), matching the exponent achieved by the 2026 construction of Fan, Li, Lin and Ning. This is a sharp limit of this particular random-seed method, including rules with red balanced quartets and arbitrary treatment of equal levels. It is not a bound for unrestricted Ramsey constructions, for exceptional seeds selected by nonrandom methods, or for lifts that use more seed colours or other word information. In particular it does not resolve the unrestricted conjecture \(r_4(5,n)\ge 2^{2^{cn}}\).

The lower bound in (1) is new. It combines an obstruction to red balanced quartets, a finite exhaustive certificate on all caterpillar tables, and an embedding of large trees whose pair colours satisfy a five-phase triangular template. The upper bound is the known exponent of Fan et al.; we include a separate path proof and exact checks using their same edge rule. The argument works as stated also for independent pair seed colours of arbitrary individual probabilities in \([\eta,1-\eta]\) for fixed \(\eta>0\), with constants depending on \(\eta\).

## 1. Splitting trees and local tables

For two distinct words, write \(\delta(u,v)\) for their largest differing level. For any ordered subset of words, split it at its maximum adjacent \(\delta\), then recursively split each side. The resulting plane full binary tree has the words as leaves, strictly decreasing levels on each root-to-leaf path, and one internal node per adjacent split. A split level is unique within its subtree, but two incomparable nodes may have equal levels. For any two leaves their largest differing level is their lowest common ancestor's level.

Conversely, any finite plane full binary tree with internal levels in \([D]\) strictly decreasing along ancestry has a realization. For each leaf set the coordinates labelled by the nodes on its path to 0 on a left step and 1 on a right step; set unused coordinates to zero. Two leaves first separate at their lowest common ancestor, have equal coordinates at every greater level, and the left leaf has 0 there. Thus they have the stated \(\delta\) and order. The realization is valid even if incomparable levels repeat.

A tree on four leaves has a chain of three internal nodes (caterpillar) or a top split with two leaves on each side (balanced). In a caterpillar denote the levels in strictly decreasing ancestral order by \(a>b>c\). Write \(e,f\in\{0,1\}\) for the directions from \(a\) to \(b\) and from \(b\) to \(c\), where 0 means right and 1 left. Put
\[
 x=\phi(a,b),\qquad y=\phi(a,c),\qquad z=\phi(b,c).
\]
There are four 8-entry red tables \(M_0,M_1,A_0,A_1\), recording the red bit in position \(4x+2y+z\). If \(e=f\) the table is \(M_e\); otherwise it is \(A_e\).

For a balanced quartet with top level \(a\), left and right internal levels \(b,c<a\), distinct \(b,c\), there are two 8-entry red tables, one for each order \(b<c\) or \(b>c\). Use \(x=\phi(a,b),y=\phi(a,c),z=\phi(b,c)\). If \(b=c\), there are two more red bits, indexed by \(\phi(a,b)\). This parametrizes all \(2^{50}\) rules in the theorem. Distinct caterpillar levels are forced; adjacent levels never coincide, and an equal pair of nonadjacent levels requires the middle level to be larger. No equality case is lost.

Any rule which makes an all-red five-leaf example from at most four abstract levels and a particular pair colouring of those levels fails with probability \(1-o(1)\) on the random seed. Indeed, divide \([D]\) into disjoint consecutive 4-sets. Each contains the prescribed ordered pattern on at most four levels with probability at least \(\eta^6\) for the more general independent seed, with independence across blocks. The word realization above produces the same five vertices after assigning those levels. A union bound over the finite possible five-leaf examples shows that with probability \(1-o(1)\), **every** \(K_5^{(4)}\)-free rule on the actual random seed rules out all such abstract examples. In what follows we use these necessary conditions only. We do not assume that merely passing a subset of them suffices for \(K_5^{(4)}\)-freeness.

## 2. Red balanced quartets can be ruled out as an improvement

First, if \(M_0=0\) or \(M_1=0\), a single internal chain of \(D\) nodes, all steps in that direction, makes a blue set of \(D+1\) leaves irrespective of the seed. Assume both tables are nonempty.

Fix either one of the two orders on the distinct balanced child levels. For that order let
\[
 S=\{(p,q)\in\{0,1\}^2 : \text{some balanced red entry has }
                 (x,y)=(p,q)\}.
\]
Suppose a row \(p\) of \(S\) contains \(q_1,q_2\), which may coincide. Consider a five-leaf tree whose top split has two leaves on the left and three on the right. Give the left split level \(b\), the two right split levels \(c>d\), and the top \(a>\max(b,c,d)\). Choose \(b<c,d\) or \(b>c,d\) as required by the fixed order. The right three leaves can have either direction at \(c\). Set \(\phi(a,b)=p,\phi(a,c)=q_1,\phi(a,d)=q_2\). Choose \(\phi(b,c),\phi(b,d)\) to make both possible balanced types red. These pair colours are independent choices. Every quartet with both left leaves is red, since the right pair has split \(c\) or \(d\). The other two quartets both have a caterpillar rooted at \(a,c,d\). Therefore, to avoid a five-clique, both \(M_0\) and \(A_0\) must give blue at
\[
             (x,y,z)=(q_1,q_2,z),\qquad z=0,1 .
\tag{2}
\]
The reverse \(3+2\) argument on a column \(q\) containing \(p_1,p_2\) forces the corresponding blue entries in \(M_1,A_1\). This handles either fixed order. If a row contains both binary colours then \(M_0=0\); similarly for a column and \(M_1\). So \(S\) is a partial matching.

We next look for a pair of constant branch colours \(\ell,r\) outside \(S\) with
\[
 A_1(\ell,\ell,r)=0,\qquad A_0(r,r,\ell)=0 .
\tag{3}
\]
Every same-direction monochrome triple is blue; if a table \(M_e\) contained either \(000\) or \(111\), the uniform pair colouring on an all-\(e\) five-leaf caterpillar would make a forbidden clique. A tree with the seed colour of every ancestor-descendant pair equal to \(\ell\) on a left step from the ancestor and \(r\) on a right step thus has all caterpillars blue by (3). If incomparable labels are ordered so that all left-subtree levels are below all right-subtree levels, or in the reverse order, then all its balanced quartets use the chosen order. As \((\ell,r)\notin S\), all balanced quartets are blue regardless of the seed colour between their incomparable split nodes.

If \(S\) has two cells, (2) forces all equal-\(x,y\) caterpillar entries to be blue in both directions. Any pair outside \(S\) satisfies (3). If \(S=\{(p,q)\}\), (2) forces \(A_1(p,p,z)=A_0(q,q,z)=0\) for both \(z\). If neither \((p,1-q)\) nor \((1-p,q)\) satisfies (3), we have
\(A_0(1-q,1-q,p)=A_1(1-p,1-p,q)=1\).
If the last outside pair \((1-p,1-q)\) also fails, then at least one of these two mixed tables is red with equal first two bits at **both** third-bit values. That is impossible. To see it for \(A_e(v,v,z)\equiv1\), take a five-leaf caterpillar with directions \(e,1-e,1-e\). Choose the colours from its first internal node to the other three all \(v\). The three triples containing that first node are all red, by the mixed table. The other triple can be made red since \(M_{1-e}\ne0\). Deleting any leaf gives one of these triples, producing a forbidden five-clique. This proves existence of (3) whenever \(S\ne\varnothing\).

A fixed complete binary tree of internal height \(h=\lfloor(\log_2D)/4\rfloor\) can be embedded with all internal labels distinct and those branch colours, with probability \(1-o(1)\) by the embedding argument of Section 4, using the required left-before-right or reverse order. It has at least \(2^h\) leaves. Thus any nonempty distinct-label balanced red table either already had an empty monotone table or makes an independent set of order \(D^{1/4}\) with high probability. This proof does not constrain the arbitrary two equal-level balanced bits: all witnesses for the lower bound have distinct internal labels.

If both distinct-label balanced tables are empty, (3) without the exclusion of \(S\) similarly gives a large blue complete binary tree whenever some branch pair satisfies it. We may therefore assume both distinct-label balanced tables are zero, both monotone tables are nonzero, and none of the four branch pairs satisfies (3).

## 3. Exhaustive certificate for every remaining caterpillar rule

A five-leaf caterpillar has four internal nodes indexed \(0,1,2,3\) from top to bottom. There are eight direction words on the three links and 64 binary pair colourings on its four levels. Every one of its four internal triples occurs upon deleting a leaf (the bottom two deletions give the same triple). For \(i<j<k\), its red bit is at position
\[
 4\phi(i,j)+2\phi(i,k)+\phi(j,k)
\]
of \(M_{d_i}\) if \(d_i=d_j\), or of \(A_{d_i}\) otherwise.

For each of those 512 cases form the four masks \(F=(F_0,F_1,F_2,F_3)\) of the entries used. The case makes an all-red five-clique exactly when each \(F_i\) is contained in the corresponding mask of the rule. Therefore all valid rules must avoid these mask containments. The following finite certificate is sufficient:
* Of the 256 possible monotone tables, 34 pass the all-same-direction five-leaf tests, including the empty table. These are obtained directly by the containment tests.
* Every candidate passing all 512 containments, with both monotone tables nonempty and all four branch pairs blocked by a mixed red entry, is contained entry by entry in a row of the following table.
* For every row, the accompanying triangular template and start direction make all the phase triples described below blue.

Column order is \(M_0,M_1,A_0,A_1;\ d; F\). The final column is a 15-bit integer specifying a triangular binary array \(F_{i,j}\) for \(0\le i\le j\le4\), ordered first by \(i\) increasing then by \(j\) increasing. The first entry is the least significant bit.

~~~text
 4   4 133 106  0 29059
 4   4 137 106  0 29059
 4   4 106 133  0 16487
 4   4 106 137  0 16487
 4  32 149  82  0 29063
 4  32 149  98  0 29063
 4  32  70 169  0 16483
 4  32  74 169  0 16483
 4  36 133 102  0 30979
 4  36  74 153  0 18659
32   4 169  70  0  1656
32   4 169  74  0  1656
32   4  82 149  0 16280
32   4  98 149  0 16280
32  32 145  86  0  3704
32  32 161  86  0  3704
32  32  86 145  0 14232
32  32  86 161  0 14232
32  36 161 102  0  1784
32  36  82 153  0 14104
36   4 153  74  0  3704
36   4 102 133  0 16280
36  32 153  82  0  3704
36  32 102 161  0 16280
36  36 153  66  0  3704
36  36 129 102  1 16280
36  36 102 129  0 16280
36  36  66 153  1  3704
~~~

There is no reliance on a solver, floating point, or failure of a search to find a rule. The companion verifier exhaustively checks the containments against this fixed list. For clarity, one direct verification is to consider each of the \(33^2\) nonempty admissible monotone-table pairs. For each pair, form a set of indices \(v=A_0+256 A_1\) ranging over the 65,536 mixed-table pairs, and delete every index containing the required mixed masks of a five-clique example whose two monotone required masks are contained. Intersect with the four conditions that each branch pair has a mixed red bit. Finally take the union of the downward-closed sets specified by the listed rows whose monotone masks contain the actual pair. Every remaining index must be in that union. The verifier performs this literal set test with exact integer bitsets; it also checks that the 28 rows are valid on caterpillars, meet the four branch-pair conditions, and are maximal under adding any bit in the 32 caterpillar entries. The bitsets are a finite proof of containment, not a numerical experiment extrapolated to arbitrary sizes.

Now fix a row and let \(d, F\) be its template. Consider a rooted tree with every internal-node word on its root-to-node path starting in direction \(d\) and having at most five runs of constant directions; the root word is empty. Such a tree can be made full by attaching a leaf at every omitted child. The direction of run \(i\) is \(d+i\) modulo 2. For two distinct comparable internal nodes \(u<v\) in ancestral order, the edge sequence from the root to \(v\) passes through an edge leaving \(u\). Let \(i\) be its run number and \(j\) the run number of the edge arriving at \(v\). The required seed colour on their pair of levels is \(F_{i,j}\). This prescription depends only on the path through \(v\), not on any later branch, so it is consistent across the tree.

For three comparable nodes \(u<v<w\), let \(i\) be the phase leaving \(u\), \(s\) the phase arriving at \(v\), \(q\) the phase leaving \(v\), and \(t\) the phase arriving at \(w\). Then
\[
  0\le i\le s\le q\le t\le4,\qquad q-s\in\{0,1\}.
\]
Their prescribed pair bits are \(F_{i,s},F_{i,t},F_{q,t}\) and their directions are \(d+i,d+q\) modulo 2. The verifier checks every such index tuple for every row, with the required caterpillar entry always blue. Since red sets in the actual rule are subsets of the row's, they are blue for the actual rule as well. This check is enough for all caterpillar quartets, without any restriction on the lengths of the runs. All balanced quartets are blue because the embedded internal levels will be distinct and the distinct-level balanced tables zero.

There are \(\Theta(h^5)\) internal nodes in the tree of all allowed words of lengths up to \(h\) together with the root. In fact for each positive length \(j\le h\), the number of such words is \(\sum_{k=0}^4\binom{j-1}{k}\), with the usual zero convention. The full tree has one more leaf than internal nodes. The five-phase certificate is why the lower bound is of degree five rather than just a bound on the number of alternations in a single path.

## 4. Embedding the witnesses in the random seed

Here is the embedding bound used above. For a fixed finite plane full tree with \(m\) internal nodes and maximum internal path length at most \(h+1\), prescribe the seed colour of each comparable pair of internal nodes arbitrarily. Order its internal nodes by postorder, left subtree then right subtree then parent, or reverse left/right if needed. Assign disjoint consecutive blocks of \(\lfloor D/m\rfloor\) levels in that order. Every parent block is above its descendants' blocks; every left/right incomparable pair is in the required relative order.

Choose one level per internal node in parent-before-descendant order. In each node's block, test candidates only against the already chosen ancestors; these require at most \(h\) independent specified pair colours. Conditional on the entire previous search, the tested pairs are fresh. No earlier test involved an unchosen block as the candidate block or a level from it as a chosen ancestor. Within the block, tests of distinct candidates also use disjoint pairs. Success probability of each candidate is at least \(\eta^h\). The total failure probability is at most
\[
 m\exp(-\lfloor D/m\rfloor\,\eta^h).
\tag{4}
\]
The order of chosen levels is preserved and all are distinct. The realization in Section 1 gives physical vertices for the resulting tree.

For constant \(\eta\), choose \(h=\lfloor c_\eta\log D\rfloor\) with \(c_\eta>0\) small enough that both \(2^h\) and \(\eta^{-h}\) are at most \(D^{1/4}\). For a complete tree, \(m=O(2^h)\); for the five-run tree, \(m=O(h^5)\). Equation (4) tends to zero in both cases. In the fair case use \(\lfloor(\log_2D)/4\rfloor\) directly. The number of templates, rules, possible choices of fixed order and uniform branch colours is independent of \(D\). Union bounds over them and the earlier finite bad-pattern tests allow the rule to be selected after observing the seed. Thus every admissible rule on almost every seed has \(\alpha(H_R)=\Omega_\eta((\log D)^5)\).

## 5. The matching construction

Use the rule from [Fan, Li, Lin and Ning, arXiv:2605.04105v2](https://arxiv.org/abs/2605.04105v2), Section 3 (i)–(iii). With the direction convention here its caterpillar masks are
\[
 (M_0,M_1,A_0,A_1)=(36,36,102,129).
\]
Both distinct-level balanced tables and the two equality bits are zero. In their adjacent-level notation, the rule tests a nontransitive pattern on a monotone triple, unequal adjacent pair colours for a decreasing valley, and all equal pair colours for an increasing valley. Their Theorem 1.4 and Section 3 establish the exponent \(1/5\); the computations here do not claim that result as new.

For completeness, this rule is \(K_5^{(4)}\)-free for every seed. The companion finite verifier realizes all 14 ordered full tree shapes on five leaves, all assignments of levels in \(\{0,1,2,3\}\) decreasing along ancestry (allowing incomparable equality), and all pair colourings of their distinct levels. It verifies the actual quartets, not just the caterpillar tables, and never finds five red quartets. Any five-leaf tree has four internal nodes, hence compressing the order and equality relation among its levels to \(0,1,2,3\) covers every case. This gives another finite verification of the known clique-free property.

We give a short path proof of the required independent-set upper bound. In an independent subset's splitting tree, every internal chain triple is blue in the rule. The verifier also checks that a sequence of seven strictly decreasing internal levels with its six directions alternating, in either starting direction, cannot have all its internal triples blue under these four masks. It checks all feasible pair bits by recursively adding the new last level and testing every triple containing it, discarding a prefix only if it already has a red triple. Thus an internal chain direction word has at most five runs: six alternating directions can be extracted from any word with six runs, with the final internal level serving as the seventh level. Three nodes in the same run induce a monotone quartet. The set of levels belonging to a single run cannot contain a seed triple with its two short pair bits equal and the long pair bit different.

For \(s\) ordered levels, greedily take pair-disjoint triples. At each selection at most \(3(s-2)\) remaining triples share one of its pairs, so one obtains at least \(s(s-1)/18\) triples. The tested nontransitive pattern has probability at least \(\eta^3\) on each, independently. A union bound over at most \(D^s\) choices of the levels shows that, for \(s=\lceil C_\eta\log D\rceil\) with a sufficiently large constant, with high probability **every** \(s\)-set contains a nontransitive seed triple. Hence each run has fewer than \(s\) nodes and each root-to-internal-node direction word has length at most \(5s\) and at most five runs. At depth \(j>0\), a node is specified by its \(j\)-letter direction word. There are at most \(2\sum_{k=0}^4\binom{j-1}{k}\) admissible words. Summing over depths and adding one for the full tree's leaves minus internal nodes gives \(\alpha(H_R)=O_\eta(s^5)\). Combined with Sections 2–4 this proves (1).

## 6. Prior-art gate and reproducibility

* [Du, Hu, Liu and Wang, arXiv:2604.23986](https://arxiv.org/abs/2604.23986), April 27, first obtained exponent \(1/7\) and the missing tower height. The directly checked [Fan, Li, Lin and Ning v2](https://arxiv.org/html/2605.04105v2), May 11, Theorem 1.4 and Section 3, uses the rule above and obtains \(1/5\). Both their positive theorem and rule are credited. Section 5 is only a self-contained matching comparison.
* [Du, Hu, Liu and Wang, arXiv:2609.26563v1](https://arxiv.org/html/2609.26563v1), September 22, Theorem 1.2 and Section 3, solves the \(r_4(6,n)\) case with a linear exponent; the full \(r_4(5,n)\) case remains open in that paper. Their construction allows additional red quartets because its forbidden clique has six vertices. No obstruction is claimed here for that different target.
* [Lysenstøen, arXiv:2612.00040](https://arxiv.org/pdf/2612.00040), November 26, Sections 9 and 11, discusses palette-preserving steps and distinguishes the \(r_4(5,n)\) constructions from arbitrary-input stepping-up lemmas. [Grenfell, Hexagon:2612.06615v1](https://hexagonmath.org/2612.06615v1), December 23, addresses a different step for uniformity at least seven. Neither supplies the binary random-pair local-rule lower bound (1). The related [Erdős Problem 564 working report](https://www.erdosproblemaday.com/report/564) gives a limitation for merging the four colours of a 2-to-3 step, not the 2-to-4 edge-table class considered here.

Searches of December 2026 arXiv, Hexagon and public GitHub for the exact \(r_4(5,n)\) and local rule limitation found no equal-scope result. The public Lean proof of the \(1/5\) arXiv abstract on [Left to Solve](https://lefttosolve.com/p/arxiv-2605.04105) is a formalization of the known theorem, not an unrestricted solution or the method lower bound. Priority remains subject to ordinary publication review.

The standard-library Python verifier records the exact finite certificate counts and actual small-word quartet checks in evidence.json. Replay with `bash reproduce.sh`. The finite checks certify the table portions of this proof; the arbitrary-size result follows from the embedding and counting arguments above. No GPU or LLM implementation or hardware claim is made.
