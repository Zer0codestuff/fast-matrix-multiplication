# Polynomial online-coloring lower bound on one known triangle-free three-colorable graph

## 1. Statement and precise model

For every sufficiently large integer n, there is a single triangle-free graph G_n on n vertices with chromatic number at most three and a probability law on its **complete vertex permutations**, independent of the coloring algorithm and its coins, such that every randomized irrevocable online proper-coloring algorithm, even supplied the entire labeled graph G_n and a proper offline coloring before play, uses at least n^(9/71) colors in expectation. In fact for each deterministic algorithm the number of colors is at least n^(9/71) with probability 1-o(1) over that same law, uniformly in the algorithm. The arrivals reveal the edges to the vertices already presented but not the identity of the arriving vertex in G_n. This is the known-graph game, not a model where vertex IDs are revealed, and not uniform random arrival.

The new theorem is conditional only on the explicit lower-bound/profile statements of Xin Li and Yaqiao Li, arXiv:2611.39505v1 (29 November 2026), a current preprint, not a new unproved complexity hypothesis. We give an independent exact transformation of their penultimate directed-template profile to the stronger known-graph setting. In particular we do not claim their unknown-graph exponent 18/89 improves. The qualitative advance is a polynomial lower bound even when the final triangle-free three-colorable graph is known in advance. The construction has no numerical or GPU performance claim.

We use natural logarithms. An ordered graph H on N logical positions has all edges oriented forward. A selector sees anonymous arriving vertices and chooses irrevocably an independent set. A law on such H has parameters (N,M,D,eta) when the probability that any deterministic selector takes more than N/M vertices is at most eta, and the number of later neighbors of every vertex is at most D. Independently randomized selectors obey the same bound after conditioning on their tapes. We use 1 <= M <= N, 1 <= D <= N; D can always be truncated to N. An inverse profile rho means that at every sufficiently large scale Y there are parameters

    log M = Y + o(Y), log N <= rho Y + o(Y),
    log D <= Y + o(Y), eta <= exp(-c Y^4)

for some fixed c>0. Exactly this is the reciprocal of the profile in Li--Li, Section 5.1. We need laws whose chronological edges have a map to a fixed finite directed template, as below.

## 2. A balanced-reservation lemma for arbitrary directed-template laws

Let an arbitrary outer law have parameters (N,M,D,eta). Fix an integer Lambda >= 1 and B=D Lambda. Replace each logical vertex u by an independent block of B positions; process blocks in increasing u, in some fixed order of the B positions. Number the later neighbors of u in their arrival order; slots 1,...,D beyond its actual later degree are unused. Independently for each u assign the B positions a uniformly random balanced permutation of the multiset containing Lambda copies of each of the D slots. A position assigned a used slot sends edges to **every** position in its designated later block. A position assigned an unused slot sends no edge. There are no other edges. These schedule choices are independent of the outer graph.

We claim the resulting ordered graph law has parameters

    N_new = NB, M_new = M/8, later degree <= B,
    eta_new <= M eta + N exp(-Lambda).                 (1)

Here and in the application M is arbitrarily large, so M_new exceeds one. Unlike independent per-source tickets, the balanced assignments have exact deterministic capacities. The proof uses a block exposure, not a false conditional independence claim about individual slots.

Fix a deterministic selector of the enlarged law and condition on the complete outer graph. Expose the outgoing schedule of each block only after the selector has finished that block. This is legitimate for analysis: all incoming adjacencies at each of its B positions are identical, and no within-block edges exist. Thus the literal set of positions selected in block u is determined by the outer graph, preceding schedules, and selector rule, independently of its own still-unexposed balanced schedule. This remains true if the algorithm has fixed arbitrary side advice independent of the sampled outer graph and schedules.

Write Y_u for the number of selected positions in block u and x_u=Y_u/B. For any fixed logical target v and earlier neighbor u -> v, the exact probability that none of those Y_u positions gets the unique slot for v is

    binom(B-Lambda,Y_u) / binom(B,Y_u)
       <= (1-1/D)^Y_u <= exp(-Y_u/D),                 (2)

with zero if Y_u>B-Lambda. For Y_u=0 the probability is one. This follows by sampling without replacement; the successive miss fractions are at most (B-Lambda)/B. In particular the formula does not assume slot choices remain independent conditionally after their exposure.

For a fixed target v, through its earlier blocks consider the indicator that no selected position has yet sent an edge to v, multiplied by exp(S/D), where S is the total number of selected positions in encountered predecessor blocks u -> v. This nonnegative process starts at one and has conditional expected next value at most its current value by (2). Nonpredecessor blocks leave it unchanged. Consequently the probability that at the end no selected position hits v but S>B is at most exp(-B/D)=exp(-Lambda). If x_v>0, no hit can have occurred, since a hit is adjacent to every vertex in block v and the selected vertices are independent. If the weight sum of predecessors exceeds one, S>B. Unconditioning and a union bound over the N targets therefore give, except on probability at most N exp(-Lambda),

    x_v > 0  implies  sum_{u -> v} x_u <= 1           (3)

simultaneously for all v.

To exploit this, simulate the enlarged selector as an outer randomized selector. As outer vertex v arrives, its earlier neighbors determine all the incoming schedule edges to the B virtual positions of its own block: the used slot of each predecessor is recognized by the number of that predecessor's later neighbors encountered so far. The outer simulator can sample the balanced schedules independently in advance, and it can run the virtual selector on the full block without knowing any future outer edges or hidden labels. This computes x_v. Propose v with probability x_v/2, independently using fresh proposal coins, and keep it only if no earlier kept neighbor exists.

Condition on a complete block simulation (not its independent proposal coins) satisfying (3). For x_v>0, a union bound over previous neighbors' proposals gives conditional probability of acceptance of a proposed v at least 1/2. Hence its expected kept indicator is at least x_v/4. The resulting number K of kept vertices is at most N. If sum x_v>8N/M, then E[K]>2N/M, which implies Pr(K>N/M)>1/M: otherwise its mean would be at most N/M + N/M. The actual simulated outer selector is valid on every outer input, so its unconditional probability of exceeding N/M is at most eta. Therefore

    Pr(sum x_v > 8N/M) <= M eta + N exp(-Lambda).

The enlarged selector takes exactly B sum x_v positions, proving (1). The argument is an exact block-balanced version of the useful occupancy-to-selector rounding in Li--Li Lemma 5.2, which we explicitly credit. Their arbitrary independent schedules in Lemma 5.3 may have enormous support or nonuniform occupancies. Here the block permutation and its hypergeometric exposure give a deterministic reservation capacity while maintaining the selector bound.

## 3. Fixed, explicitly constructed universal host

Suppose now that each realization of the outer law admits an assignment of proper subsets U_u of [k]={1,...,k}, such that for every oriented edge u -> v we have U_v not contained in U_u. The chosen assignment can depend on the complete outer input; the selector never receives it. Define mathcal R to be the 2^k-1 proper subsets of [k]. For every U in mathcal R, fix p(U) in [k] minus U, for example its least element. For each U,V in mathcal R with V not contained in U, fix p(U,V) in V minus U.

Here is a **single graph determined only by N,D,Lambda,k**, independent of the outer law and any learner:

* For each logical block u and U in mathcal R, create B distinct null vertices (u,U,0,j), j=1,...,B.
* For every pair of logical blocks u<w, and each pair U,V in mathcal R with V not contained in U, create Lambda distinct active vertices (u,U,w,V,j), j=1,...,Lambda.
* Put a forward edge from an active vertex (u,U,w,V,j) to every vertex whose block is w and whose own subset (second coordinate) is V. There are no other forward edges. The graph is undirected after forgetting orientations.

Color null vertices by p(U), active vertices by p(U,V). Source hue belongs to V; every vertex of own subset V has hue outside V. Thus every actual host edge is proper with these k hues, including all combinations incompatible with any one outer realization. There are no edges within any block. Moreover, every vertex has later edges to at most one block. A triangle would have a unique earliest block containing one triangle vertex; its two later triangle vertices would have to belong to the same block, where no edge exists. If two earliest vertices were in the same block they would not be adjacent either. Thus the host is triangle-free.

For a realization of the outer law, choose any one of its valid subset assignments. Assign each virtual position of block u to an unused host vertex of own subset U_u. If its slot designates a later neighbor w, use an active vertex of type (u,U_u,w,U_w,*); exactly Lambda positions have that slot, so exactly Lambda copies are available. If its slot is unused, use a null vertex: there are at most B such positions, and B copies. Choose indices by order of occurrence to make the mapping deterministic once the realization and its assignment are fixed. Every virtual position maps injectively, and two virtual positions form an edge if and only if their host images do. Indeed within a block neither has edges; across blocks the earlier virtual position is adjacent to the later block precisely when its slot designates that block, and all selected vertices there share the required own subset U_w. Null positions never have outgoing edges. This verifies the actual induced embedding, not merely a graph homomorphism, and does not need rejection, a tail bound on maximum occupancy, or matching of arbitrary hidden states.

Let G be this host. Denote R=2^k-1 and A=number of ordered pairs (U,V) in mathcal R^2 with V not contained in U. Its exact vertex count is

    |V(G)| = R N D Lambda + A binom(N,2) Lambda
           <= (R + A/2) N^2 Lambda.                   (4)

It even has a canonical labeled presentation and an explicitly known proper coloring. The graph can be enumerated in time polynomial in its actual vertex count (output adjacency lists or a matrix). If desired, one can retain only the logical pairs that are possible chronological edges in the outer support; the bound then replaces binom(N,2) by that cardinality. We do not need to compute this support.

Choose the random outer graph and the independent balanced schedule permutations, deterministically choose a valid hidden subset assignment, and present first the selected host images in their virtual order. Follow them by all unpresented host vertices in fixed order. The resulting law on complete host permutations is independent of any algorithm. The hidden subset assignment can be chosen by exhaustive search (existence suffices); exact induced embedding means that choosing it does not change the anonymous transcript of the hard prefix. All remaining vertices are genuine host vertices; this does not change the graph shown in advance.

A deterministic algorithm supplied G and its coloring is simply a deterministic rule of the anonymous prefix transcript with that fixed side advice. Its first-occurrence color indices on the hard prefix each define a valid selector for the enlarged law. If necessary extend the rule by any proper online choice on impossible transcripts; every realization embeds, so no such extension affects the hard-prefix play. A union bound over the first NB possible color indices and (1) shows that the number of colors on the hard prefix is at least M/8 with probability at least

    1 - NB (M eta + N exp(-Lambda)).                 (5)

The whole permutation has at least as many colors. Conditioning on an arbitrary randomized algorithm's independent tape proves the same probability and expectation lower bounds for it, under the same arrival-order law. In particular averaging yields some fixed permutation with the asserted expected cost for each algorithm.

Equations (1)--(5) are a general universal-host theorem, not specific to how the outer law is generated. Arbitrarily complicated correlated outer inputs and labelings are allowed. The only required information in a host vertex is the logical destination and its finite template label. Earlier recursive choices never enter the fixed host representation. This is why the construction pays a quadratic, rather than exponential, price in the logical outer size.

## 4. Inverse-profile consequence and application to three hues

Suppose the above subset-labeled laws have an attainable inverse profile rho > 0. Take Lambda=ceil(Y^4). Then (4) gives

    log |V(G)| <= 2 rho Y + o(Y),

while the logarithm of M/8 is Y+o(Y). The error bound in (5) tends to zero since log N, log B, log M are O(Y) and eta <= exp(-cY^4). Thus, for any fixed a < 1/(2rho), choose b strictly between a and 1/(2rho), and take Y=b log n. The host has at most n vertices for all sufficiently large n, and M/8 > n^a/(1-o(1)). Pad with isolated vertices to reach exactly n and append them at the end. The fixed graph, coloring, and final size are known to the learner. This proves an n^a lower bound on a known triangle-free k-colorable graph.

For k=3 the necessary subset-labeled outer law is not a new assumption. In Li--Li Section 5.6.2 (PDF p.26--27), the authors explicitly construct a law with a finite sinkless template mapping to N(I^3(A_3)), where A_3 is the three-element antichain, I is the poset of downsets, and N(P) has an arc a->b exactly when b is not below a. They then apply their Lemma 5.6 three times, each time removing one I-level by an edgeless-block substitution and increasing inverse profile by one. Stop after the first two applications. The penultimate law has a sinkless template mapping to N(I(A_3)). Since the template is sinkless, no vertex's image can be the full set [3]: it would have no outgoing arc in N(I(A_3)). The label alphabet is therefore contained in the seven proper subsets, and its chronological edges have exactly the noncontainment property in Section 3.

For clarity the strict numerical margin can be read directly from the prior's explicit inequalities, without extrapolating its stated final exponent. Li--Li Proposition 5.8 gives g_4>5/17, and Section 5.6.2 gives a center gain w>9/2. The inverse profile of the law before the three ideal reductions is at most

    1 + (1+1/w)/(1+g_4).

After two reductions it is at most rho = 3 + (1+1/w)/(1+g_4), hence strictly less than

    3 + (11/9)(17/22) = 71/18.

The strict inequality means there is an attainable rho strictly smaller than 71/18, so 9/71 is strictly below 1/(2rho). Applying the universal-host theorem at a=9/71 proves Section 1. The input profile / finite directed-template certificate is exactly the prior's result, not a claim that the ordinary adversarial unknown-graph profile is new. Its simpler Section 5.3 five edgeless reductions from the 1024-hue source likewise give a weaker positive exponent by the same theorem, even without the improved finite tripartite certificate.

## 5. Direct prior-art and scope gate (29 December 2026)

* Magnus M. Halldorsson, [Online Coloring Known Graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/download/1485/pdf), Electronic Journal of Combinatorics 7 (2000), R7, Section 1 and Theorem 6. This is the actual anonymous known-host game. Its nearly linear competitive-ratio lower bound uses a growing palette of order log n and clique blocks; it does not give a polynomial lower at a fixed palette of three or on triangle-free graphs. We credit its induced-host perspective.
* Sajad Faghfoor Maghrebi, [An n^(1/O(log* n)) Lower Bound for Online Coloring of k-Colorable Graphs](https://arxiv.org/pdf/2611.29672), v1, 22 November 2026, Theorem 1.3 and Sections 7--8. This is the direct equal-scope comparator: a single known triangle-free three-colorable graph, all arrival permutations, randomized expected cost, previous lower only n^(1/(log* n+3)) for sufficiently large n. Their reservation blow-up is statically one graph at each level, but has a subpolynomial tower barrier (Theorem 1.5). Our balanced virtual law is embedded in a fixed graph only at the last template stage, so the prior's repeated-reservation barrier does not apply.
* Xin Li and Yaqiao Li, [New stronger bounds for online coloring k-colorable graphs](https://arxiv.org/pdf/2611.39505), v1, 29 November 2026, Theorem 3 and Section 5. The unknown-graph adversarial-input exponent 18/89 and all the profile/ideal machinery used in Section 4 are theirs. Our contribution is the exact universal-host transformation and block-balanced selector argument; they do not supply a polynomial lower in the stronger single-known-graph model.
* [Online Graph Coloring with Random Arrivals](https://arxiv.org/abs/2610.23824), October 2026, is a different uniform-random-order model with polylogarithmic upper bounds. Our adversarially chosen arrival law is not uniform.

Direct searches of current arXiv primary literature and GitHub (including the above known-graph theorem and the recent polynomial unknown-graph result) found no later equal-scope fixed-three-color triangle-free known-graph polynomial lower; the exact equality of models is crucial. The new quantitative exponent is smaller than the unknown-graph bound, and neither a sharp optimal exponent nor a constructive algorithmic coloring upper is claimed.

## 6. Exact reproduction

`verify.py` is a standard-library exact finite verifier. It checks literal balanced schedules and hypergeometric bounds, actual fixed host adjacency/coloring/triangle-freeness, exhaustive small induced embeddings over legal outer labels/graphs/schedules, causal transcript invariance, the block-adaptive no-hit potential, the independently rounded selector's exact conditional expected counts, and the rational strict profile margin. These checks complement the general proof; they are not an empirical proof of the asymptotic statement. Run `bash replay.sh` for hashes and byte-identical JSON.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 881,733 exact controls/counters; these finite checks supplement the proof. This concerns anonymous vertex arrivals on a publicly known fixed graph and a fixed hard distribution of orders, not uniform random order. The exponent uses the explicitly stated current Li–Li preprint profile and is conditional on that named result.
