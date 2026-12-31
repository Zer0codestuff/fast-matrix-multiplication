# Nonbipartite graphs with Sidorenko expansions: an explicit infinite connected family

## Main result

For a simple graph \(F\) and \(r\ge2\), let \(E^r(F)\) be its uniform expansion: add \(r-2\) distinct private new vertices to each edge. Call an \(r\)-graph Sidorenko when \(t(E,G)\ge t(K_r^r,G)^{e(E)}\) for every finite \(r\)-uniform host \(G\). We prove the following.

**Theorem.** Fix an integer \(a\ge2\). Choose any nonempty finite multiset of integers \(m_1,\ldots,m_b\ge a\), and let \(q\) be its maximum multiplicity. Start with the odd cycles \(C_{2m_i+3}\) and \(q\) copies of the even cycle \(C_{2a}\). Assemble a simple graph \(F\) by successive attachments, each new cycle meeting the preceding union either in nothing, in a single vertex, or in one existing edge (including its two endpoints), with all other vertices new. Then:
1. \(F\) is not Sidorenko as an ordinary graph.
2. **Every \(E^r(F)\), \(r\ge3\), is Sidorenko.**

In particular, take \(a=m_1=2\). Glue \(C_7\) and \(C_4\) along one edge. The resulting connected graph has 9 vertices and 10 edges, contains an odd cycle, and is a counterexample to the converse of the Sidorenko-expansion implication. Its 3-uniform expansion alone already resolves the existence question. Gluing at a vertex instead also works (10 vertices, 11 edges), as does disjoint union. There is no need to identify an unknown large expansion arity.

The distinct-length feature is substantial: **a single even \(C_{2a}\) pays the entropy deficit of arbitrarily many pairwise different odd cycles of lengths at least \(2a+3\)**, not just one longer cycle. All the above statements concern ordinary abstract homomorphism densities, not algorithms, numerical kernels, hardware, or asymptotic speed.

### Literature and current scope

Nie–Spiro, *Sidorenko hypergraphs and random Turán numbers*, [arXiv:2309.12873](https://arxiv.org/pdf/2309.12873), §5, Corollary 1.12 and Questions 5.2–5.3, proved the forward implication and ask whether non-Sidorenko patterns can have Sidorenko expansions; they explicitly ask whether a **nonbipartite graph** can have one. The present theorem answers their nontrivial-expansion converse and Question 5.3 negatively. In particular it answers Spiro's highest-tier Problem 2.1 affirmatively in his [Problems that I would like Somebody to Solve, March 7, 2025, §2.1](https://samspiro.xyz/Research/P2Solve.pdf). His specific proposed example based on \(C_5\) is not settled here. The subsequent *Random Turán Problems for Hypergraph Expansions*, [arXiv:2408.03406](https://arxiv.org/pdf/2408.03406), paragraph after Theorem 2.1, and its [2026 journal publication](https://doi.org/10.1002/rsa.70104), still identify the expansion converse as unknown. The latter is not a claim that the random Turán behaviour of these particular graphs is thereby determined.

The ordinary graph Sidorenko conjecture itself now has the explicit nonbipartite-*free* (bipartite) counterexample of [OpenAI, September 23, 2026](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026), and [a December 26, 2026 cubic counterexample claim](https://hexagonmath.org/2612.08764v1). Those are different statements; our ordinary non-Sidorenko witnesses need only the two-vertex bipartite graph. We do not make a claim about whether every bipartite graph has a Sidorenko expansion. The well-known odd-girth obstruction for expansions (Conlon–Lee–Sidorenko, [arXiv:2307.04588](https://arxiv.org/abs/2307.04588), Theorem 3.1 as cited by Nie–Spiro) does not apply: the even cycle of length \(2a\) is shorter than every odd cycle used here. Nor does any construction here contain an expanded triangle. Current targeted arXiv/GitHub/Hexagon/2025–26 primary searches through December 31, 2026 found no equal-scope result. This is a conservative public-prior search, not a claim about unknown manuscripts.

The general entropy method for graph-density inequalities is classical; credit [Li–Szegedy (2011)](https://arxiv.org/abs/1107.1153) and [Szegedy (2014/2015)](https://arxiv.org/abs/1406.6738). The new content is the triangle-marginal stationary bridge for an odd cycle, the exact information debit, and its telescoping compensation and gluing. The argument below proves the result directly with finite probabilities, without spectral or algebraic machinery.

## 1. Normalization and the entropy certificate

Let \(\nu\) be a probability measure of full support on a finite alphabet \(\Omega\). Uniform \(\nu\) suffices for finite ordinary hosts. Take any symmetric nonnegative \(r\)-ary function \(H\), \(r\ge3\), and assume its mean \(p>0\). Divide \(H\) by \(p\); we use the normalized density from now on. Its three-variable marginal \(H_3(u,x,y)\), two-variable marginal \(W(x,y)\), and one-variable marginal \(d(x)\) are probability densities with respect to the corresponding powers of \(\nu\). In particular all permutations of the three positions in \(H_3\) have the same pair marginal \(W\). The identity
\[
 t(E^r(F),H_{\rm original})=p^{e(F)}t(F,W)
 \tag{1}
\]
holds by integrating the distinct private vertices on each edge. The case \(p=0\) is trivial.

For a probability density \(P\) on a product of copies of \(\nu\), write \(D(P)=\mathbf E_\nu P\log P\) for its relative entropy against that product reference. Use \(0\log 0=0\); all conditional distributions and logarithms below are taken on positive support. Write
\[
 w=D(W),\qquad \delta=D(d)\ge0.
\]
We use the elementary finite log-sum inequality: marginalization cannot increase relative entropy \(D(P\|Q)\). For completeness, on each marginal fiber the weighted Jensen inequality for the convex function \(t\log t\) gives the assertion, including zero terms by their limiting convention.

For a graph \(J\), call a joint distribution \(L\) on its vertex labels admissible if every vertex marginal is \(d\) and every undirected edge marginal is \(W\). All its positive-mass assignments therefore have positive graph weight. The entropy surplus of such a distribution is
\[
 \sigma(J,L)=e(J)w-D(L).
\]
Jensen's inequality for \(\log\), or nonnegativity of relative entropy against the normalized graph weight, gives
\[
 \log t(J,W)\ge \sigma(J,L).
 \tag{2}
\]
Indeed, if \(f=\prod_{xy\in E(J)}W(x,y)\), then \(\log\int f\ge\mathbf E_L\log(f/L)\), and \(\mathbf E_L\log f=e(J)w\). Thus a nonnegative entropy surplus proves (1)'s desired lower bound \(t(J,W)\ge1\).

## 2. Stationary walks and conditional bridges

On positive degree support define the transition from \(x\) by
\[
 P(x,dy)=\frac{W(x,y)}{d(x)}\nu(dy).
\]
Use any transition on \(d(x)=0\), which is never visited from the stationary start. Symmetry of \(W\) shows that the law of each consecutive pair in a stationary walk is \(W\,d\nu^2\), and every vertex has marginal \(d\,d\nu\).

Let \(L_j(x_0,\ldots,x_j)\) be the joint density of the stationary \(j\)-edge walk:
\[
 L_j=\frac{\prod_{i=1}^{j}W(x_{i-1},x_i)}{\prod_{i=1}^{j-1}d(x_i)}
 \tag{3}
\]
on its positive support. Denote the endpoint pair density by \(Q_j(x_0,x_j)\). Reversibility makes \(Q_j\) symmetric; each of its marginals is \(d\). Let \(D_j=D(Q_j)\). Equation (3) and the literal edge and vertex marginals give
\[
 D(L_j)=jw-(j-1)\delta.
 \tag{4}
\]
Conditioning on the two endpoints, we may sample the entire internal path using its conditional law. The average conditional relative entropy against the product reference on the internal vertices is exactly
\[
 D(L_j)-D_j=jw-(j-1)\delta-D_j.
 \tag{5}
\]
This is just the chain rule, from the product of the endpoint density and the conditional density. No inverse or unspecified coupling is used.

The numbers \(D_j\) are nonnegative and nonincreasing in \(j\). To see the second assertion, apply one more stationary transition to the second coordinate of the endpoint distribution, and to the reference product distribution \(d\,d\nu\otimes d\,d\nu\). This carries \(Q_j\) to \(Q_{j+1}\) and preserves the reference. Log-sum under marginalization therefore gives \(D_j-2\delta\ge D_{j+1}-2\delta\). This establishes the required information monotonicity on the full nonregular, possibly disconnected, weighted host.

## 3. Even cycle certificates

On an even cycle \(C_{2a}\), choose its two opposite vertices with joint density \(Q_a\). Conditional on these same two labels, sample two independent \(a\)-edge stationary path bridges from (5). They use disjoint sets of internal pattern vertices. The resulting joint law \(L_{\rm even}\) is admissible, since each literal path has the original stationary path law. Its relative entropy is
\[
 D(L_{\rm even})
 =D_a+2(aw-(a-1)\delta-D_a)
 =2aw-2(a-1)\delta-D_a.
\]
Hence the surplus is exactly
\[
 \sigma_{\rm even}(a)=2(a-1)\delta+D_a.
 \tag{6}
\]

## 4. Odd cycle certificates from an actual exchangeable triple

For an odd cycle of length \(2m+3\), sample \((U,X,Y)\) with joint density \(H_3\). From \(U\) run the stationary transition for \(m\) steps, using only new randomness, and keep the endpoint \(Z\). Call the joint density of \((X,Y,Z)\) \(K_m\).

The pair \((X,Y)\) literally has law \(W\). Since \((X,U)\) and \((Y,U)\) each have law \(W\), their concatenation with the \(m\)-step transition gives \((X,Z)\) and \((Y,Z)\) each exactly law \(Q_{m+1}\). All three vertices have marginal \(d\). These assertions use only the pair marginals of the actual symmetric triple, not independent pair sampling or a formal coupling assumed to exist.

We need the following entropy bound:
\[
 D(K_m)\le w+D_m-\delta.
 \tag{7}
\]
On the four retained labels \((U,X,Y,Z)\), compare the constructed law with the reference \(H_3(U,X,Y)\nu(Z)\). The conditional density of \(Z\) given \(U,X,Y\) is \(Q_m(U,Z)/d(U)\). Its average relative entropy is \(D_m-\delta\), since the marginal of \((U,Z)\) is literally \(Q_m\). Marginalize away \(U\). The reference becomes \(W(X,Y)\nu(Z)\), so log-sum gives
\[
 D(K_m\|W(X,Y)\nu(Z))=D(K_m)-w\le D_m-\delta.
\]
This proves (7), with the same support conventions as above.

Now keep the actual edge \(XY\). Independently sample a conditional stationary path bridge of length \(m+1\) from \(X\) to \(Z\), and another from \(Y\) to \(Z\), conditional on the three sampled labels. This produces the \(2m+3\)-cycle on genuine distinct *pattern* vertices (label collisions are of course allowed in a homomorphism). Its distribution \(L_{\rm odd}\) is admissible. Using (5) twice and (7),
\[
\begin{aligned}
 D(L_{\rm odd})
 &=D(K_m)+2((m+1)w-m\delta-D_{m+1}),\\
 \sigma_{\rm odd}(m)
 &=(2m+3)w-D(L_{\rm odd})\\
 &=w-D(K_m)+2m\delta+2D_{m+1}\\
 &\ge(2m+1)\delta+2D_{m+1}-D_m.
 \tag{8}
\end{aligned}
\]
In particular a possible deficit is controlled by one precise marginal-information decrement. The \(m=2\) case is the seven-cycle; we do not claim the same result for a five-cycle compensated by a simple even cycle.

## 5. Telescoping compensation

For \(m\ge a\), monotonicity and nonnegativity of \(D_{m+1}\) give
\[
 [D_m-2D_{m+1}]_+
 \le D_m-D_{m+1}.
\]
Thus for distinct integers \(m_i\ge a\),
\[
 \sum_i [D_{m_i}-2D_{m_i+1}]_+
 \le\sum_{m=a}^{\max_i m_i}(D_m-D_{m+1})
 \le D_a.
 \tag{9}
\]
For a multiset of maximum multiplicity \(q\), the left side is at most \(qD_a\). From (6) and (8) the \(q\) even cycles pay that whole possible odd-cycle deficit. Their total surplus is nonnegative, regardless of the host and regardless of how many distinct larger odd lengths occur. In particular for \(a=m_1=2\) the sum of the two surpluses is at least \(7\delta+2D_3\), a stronger entropy inequality than mere nonnegativity.

## 6. Exact graph gluing and conclusion

Suppose two graphs with admissible distributions are identified along exactly one shared vertex or one shared edge, with all other pattern coordinates kept distinct. Each distribution has the same marginal on the shared coordinates: \(d\) for one vertex, \(W\) for an edge. First sample that common law, then independently sample the two remaining conditional distributions on their two respective sets of fresh coordinates. The combined distribution is an actual joint probability law, retains each input joint law on its literal coordinates, and is admissible. The chain rule gives
\[
 D(L_{\rm joined})=D(L_1)+D(L_2)-D(L_{\rm shared}).
 \tag{10}
\]
If we identify an edge, the graph edge count decreases by one compared to the sum and \(D(L_{\rm shared})=w\), so its surplus is exactly the sum. If we identify one vertex, the graph edge count is the sum and the surplus increases by \(\delta\). If the graphs are disjoint, independent laws give exactly the sum. Consequently successive attachments in the stated theorem lose none of the compensation (9). Equation (2) proves \(t(F,W)\ge1\) for every such marginal \(W\), and (1) proves the Sidorenko property of every expansion \(E^r(F)\) for \(r\ge3\).

The original \(F\) contains a genuine odd cycle (identifying graph vertices as specified never collapses any cycle), so there are no homomorphisms from \(F\) to \(K_2\), whereas \(t(K_2,K_2)=1/2>0\). Hence \(F\) itself is not Sidorenko. This gives the explicit connected and unbounded distinct-length families required, and completes the proof.

## Verification scope

The attached exact controls use only rational probability masses. They check the literal stationary paths, endpoint laws, triangle-induced joint distributions, conditional bridge laws and shared-coordinate gluing, every vertex and edge marginal, product identities underlying the chain-rule cancellations, and actual rational homomorphism densities (including a direct private-leaf expansion on a tiny weighted host). The proof of the inequalities is log-sum and Jensen as above; no numerical logarithms or empirical inference is used. Small fixtures are controls, not a restriction on the theorem.
