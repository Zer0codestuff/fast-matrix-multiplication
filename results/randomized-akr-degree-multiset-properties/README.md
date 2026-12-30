# Quadratic randomized query complexity for every monotone degree-multiset graph property

Research review, 2026-12-30. Abstract decision-tree lower bounds only. No graph implementation, property-testing guarantee, graph sampling procedure or measured GPU/LLM performance is claimed.

## 1. Main results and comparison

Let P be any nonconstant Boolean property of graphs on a fixed n-element label set, invariant under relabeling, monotone under edge insertion, and depending only on the multiset of vertex degrees. Graphs are simple and undirected. An adaptive query names two distinct labels and reveals the Boolean presence of their edge. There is no degree oracle, neighbor oracle or distance promise. The decision must be correct with probability at least 2/3 on **each** input.

**Theorem A.** For n ≥ 64, any such algorithm has worst-case query depth greater than floor(n²/2^24); its worst-input expected count is at least n²/2^30. Thus the randomized Aanderaa–Karp–Rosenberg conjecture holds uniformly for *all* edge-monotone degree-multiset graph properties. The trivial upper bound is n(n−1)/2.

**Theorem B.** The same estimates hold for simple bipartite graphs with two specified equal parts of n vertices each, for any nonconstant edge-monotone property determined by their two separate degree multisets. Queries are cross pairs only. The upper bound is n².

The assertions include every degree threshold (at least k vertices have degree at least d), arbitrary monotone combinations of thresholds, comparisons of symmetric monotone degree statistics, and predicates assumed monotone under actual edge insertions only, without requiring abstract coordinatewise monotonicity on all degree lists.

Primary prior gate: Stephanie S. Buss and Sam Buss, [Evasiveness of degree thresholds](https://hexagonmath.org/2612.11513v1), Dec 29 2026, [paper](https://hexagonmath.org/pdf/2612.11513v1), Theorem 1.1 and §5 Proposition 5.1 prove exact **deterministic** evasiveness of all degree thresholds and a cyclic fixed-point test for monotone degree-multiset properties. Their text does not state a bounded-error randomized lower bound. We do not claim priority for deterministic thresholds. Xiaoming Sun and Chengu Wang, [An Ω(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties](https://arxiv.org/abs/2612.06110v2), Dec 10 2026, [full paper](https://arxiv.org/html/2612.06110v2), Theorems 1–2 and §7, improve the general undirected and balanced bipartite randomized exponent (Dec 3 v1 gave Ω(n^(7/5))). Our result is restricted to propositions determined by degrees. Older primary comparator: Chakrabarti and Khot, [Improved Lower Bounds on the Randomized Complexity of Graph Properties](https://www.cs.dartmouth.edu/~ac/Pubs/rsa-randglb.pdf), 2006, general Ω(n^(4/3)(log n)^(1/3)) zero-error via packing; Goyal, Jayapaul and Raman, [Elusiveness of finding degrees](https://doi.org/10.1016/j.dam.2019.06.009), 2020, deterministic probes for specific degree-search/decision tasks. Current exact-scope searches in arXiv, Hexagon, GitHub and older query-complexity literature did not locate Theorems A/B for arbitrary degree-multiset predicates. The general randomized conjecture remains open. This is exact decision, not approximate property testing or degree estimation.

## 2. Two lower-bound devices

Fix the algorithm's random coins and treat its behavior as a deterministic adaptive tree. Repeated queries can be answered from their previous results. Along any run, let Q be the set of tested pairs and F ⊆ Q the positive answers. The tree may stop before its cap.

### 2.1 Single-edge comparison

Suppose a fixed graph has at least M possible pairs whose single-bit change reverses P. Pick a pair uniformly from them and compare the original input with the perturbed input. With at most q queries, the probability of discovering the pair on the original input is at most q/M. With the same coins on the two inputs, their transcripts and outputs agree unless the changed pair is queried. Thus if M ≥ n²/2^17 and q ≤ n²/2^24, the two mean acceptance probabilities differ by at most 1/128. Correctness with probability 2/3 on every input would require a difference of at least 1/3.

This also works if the original graph is drawn from any distribution of graphs with the same property value and the changed pair is chosen conditionally on that graph. It need not be uniformly distributed across graphs.

### 2.2 Sparse prescribed-degree exposure

Consider either one part of n vertices with a prescribed label-specific degree vector or two equal parts of n vertices with prescribed degree vectors on both parts, maximum degree 1 ≤ D ≤ n/32, and sum of all degrees in the ordinary case (or sum of degrees on one's side in the bipartite case) at least nD/2. Assume at least one simple realization exists. Draw the input uniformly from the finite set of all realizations. Any adaptive deterministic transcript of positive probability conditions this uniform distribution to the set of compatible realizations, including all positive and negative answers. No independence of degrees, edges or successive answers is assumed.

A vertex is cool at a query if incident to at most n/32 previously tested pairs. Stop tracking discoveries the first time |F| ≥ nD/64 (or after the actual budget). At an untested pair uv with both endpoints cool, before this stop, the conditional probability of an edge is at most 4D/n.

Ordinary case: Separate compatible graphs with uv present (set A) from those with it absent (set B). For each member of A consider oriented actual edges xy not in F. There are at least nD/2 − 2|F| > 15nD/32 oriented choices initially. Exclude choices having x in {u,v} ∪ N(u) ∪ N_Q(u), or y in {u,v} ∪ N(v) ∪ N_Q(v), where N_Q is neighborhood in the tested-pair graph. Each exclusion removes at most (2+D+n/32)D ≤ (2+n/16)D choices by the prescribed maximum degree. Therefore at least

    15nD/32 − 2(2+n/16)D = 11nD/32 − 4D ≥ nD/4

remain for n ≥ 64. Remove uv,xy and add ux,vy. All four endpoints are distinct, both new edges absent and untested, both removed edges untested (the only known-positive edges are F); every degree and every previous answer is preserved. The resulting graph is in B. For each B graph the reverse operation has at most D² candidates: choose x in N(u), y in N(v), which specify the whole preimage including the oriented edge. Double counting pairs of a graph and a valid switching gives |A|nD/4 ≤ |B|D², hence the probability bound. If A is empty it is trivial and if nonempty, B is nonempty by the same switching.

Bipartite case: Orient uv and xy from left to right. There are at least nD/2 − |F| > 31nD/64 free actual edges xy. Exclude x in {u} ∪ N(v) ∪ N_Q(v) or y in {v} ∪ N(u) ∪ N_Q(u), removing at most 2(1+n/16)D choices. Switch from uv,xy to uy,xv. The forward count is at least nD/4 for n ≥ 64, and the reverse count is at most D², preserving every degree and previous answer. This proves the claimed bound in both models.

For any tree of depth at most q call a vertex hot if eventually incident to more than n/32 tested pairs. The sum of tested degrees is at most 2q, hence at most 64q/n vertices become hot in either model. Every positive query not made at a cool pair touches a vertex that becomes hot. At most 64qD/n distinct such actual edges exist. Each tracked cool query has conditional expected positive increment at most 4D/n. Writing Z for the stopped count gives

    E Z ≤ 68qD/n,
    Pr(stop at threshold) ≤ 4352q/n².                       (1)

The hot bound is pathwise; the expectation over cool increments conditions on each adaptive transcript. We never apply a sparse probability estimate after the discovery threshold.

Now suppose every graph in the ensemble has the same value of P and at least nD/8 actual edges whose deletion reverses it. Conditionally on the graph pick a uniform such edge. The probability it is queried on the original run is at most

    Pr(stop at threshold) + (nD/64)/(nD/8)
    ≤ 4352q/n² + 1/8 < 1/6   for q ≤ n²/2^24.              (2)

The second term is valid conditional on any graph and coin sequence not hitting the threshold, because fewer than nD/64 positive edges have been examined. The same-coins coupling of §2.1 gives a difference of mean acceptances less than 1/6. No procedure for sampling the ensemble is required or claimed.

## 3. Dense realizations with many within-high edges

Let n ≥ 64, D > n/32, and suppose a realizable vector consists of degree D on a set H of size h ≥ n/4 and degree D−1 elsewhere. There is a realization with at least n²/2^17 actual edges having both endpoints high.

Choose a realization maximizing e(H). Set a = 1/4096 and suppose e(H) < an²/32. A high vertex is good if its degree within H is at most an. The total internal degree 2e(H) < an²/16 means fewer than n/16 highs are bad, so at least 3n/16 good. Every good x has a different good nonneighbor y in H, since 3n/16−1 > an. If a low neighbor s of x and a different low neighbor t of y were nonadjacent, we could replace xs,yt by xy,st, preserving all degrees and increasing e(H). By maximality, every low neighbor s of x is adjacent to all low neighbors of y other than itself. Because y has at least D−an low neighbors, the low-to-low degree of s is at least D−an−1; its total degree is D−1, so its high-neighbor count is at most an. This holds for every low vertex touching any good high. The incidences from good high vertices to low vertices are consequently at most an². But the good vertices supply at least

    (3n/16)(D−an) > (3n/16)(n/32−an) > an²

such incidences. Contradiction, and e(H) ≥ an²/32 = n²/2^17.

For bipartite graphs with high sets of the same size h ≥ n/4 on the two sides, and degree D there and D−1 elsewhere, maximize the count of high-high edges in a labeled realization. If this count is below an²/32, fewer than n/32 high vertices on each side have high-neighbor count above an. For any good left high x choose a good right high nonneighbor y; there are more than 7n/32 good vertices on each side. Any low right neighbor s of x is adjacent to every low left neighbor t of y, because the two-edge change xs,ty to xy,ts otherwise increases the objective. Then s has at most an high neighbors (in fact at most an−1). The preceding incidence contradiction applies using the good left highs and low right vertices. Thus the same lower count holds. These are existence arguments, not proposed optimization methods.

## 4. Finding a hard degree transition for an arbitrary property

For each number j of edges in the complete graph, there exists a realization with degrees differing by at most 1. Among all j-edge graphs minimize the sum of squared degrees: if u,v have degrees differing by at least 2, some neighbor w ≠ v of u is not adjacent to v, and replacing uw with vw strictly reduces the sum. Thus the balanced multiset b_j is well defined, with t=2j−nd vertices of degree d+1 and n−t of degree d, where d=floor(2j/n). Any labeling of that multiset can be obtained by relabeling.

Write M=n(n−1)/2. Nontriviality and monotonicity give P(b_0)=0, P(b_M)=1. If P(b_floor(M/2))=0, replace P(G) by its dual 1−P(complement(G)). The dual is edge-monotone, depends only on degree multisets, and has identical randomized query complexity (negate every query answer and final decision). The balanced complement relation between b_j and b_(M−j) ensures the new property is 1 on b_ceil(M/2). Otherwise leave P unchanged. In either case choose the first j+1 for which P(b_(j+1))=1. Then P(b_j)=0, j+1 ≤ ceil(M/2), so the average degree at j is less than (n−1)/2. No monotonicity of the balanced sequence itself is assumed.

### 4.1 Non-wrap transition

If t ≤ n−2, the transition raises two low degrees d to d+1, including t+2=n where all become d+1. Put D=d+1, h=t+2. YES has h highs of degree D and n−h lows of degree D−1=d. NO has h−2 highs and n−h+2 lows. In any NO graph, adding any absent low-low pair gives exactly the YES multiset. In any YES graph, deleting any actual high-high edge gives exactly the NO multiset. These assertions are literal, independent of how each multiset is realized.

* D ≤ n/32 and h < 3n/4: NO has l=n−h+2 > n/4 lows. At least l(l−1−d)/2 ≥ n²/64 absent low-low pairs for n ≥ 64. Use §2.1.
* D ≤ n/32 and h ≥ 3n/4: every YES has at least [hD−(n−h)(D−1)]/2 ≥ nD/4 high-high edges by comparing the high and low degree sums. Its total degree is at least nD/2: for D=1 this follows from h ≥ 3n/4; otherwise D−1 ≥ D/2. Use the uniform labeled YES ensemble and §2.2.
* D > n/32 and h < n/4: NO has l>3n/4 lows with d ≤ (n−1)/2. At least l(l−1−d)/2 ≥ n²/16 absent low-low pairs. Use §2.1.
* D > n/32 and h ≥ n/4: §3 gives a YES realization with at least n²/2^17 actual high-high edges. Use §2.1.

### 4.2 Odd wrap transition: a four-multiset obstruction

The remaining possibility t=n−1 requires n odd. Rename a=d+1. The NO multiset A has one vertex of degree a−1 and all others a; the YES multiset B has one of degree a+1 and all others a. Since 2j=na−1 and 2j/n<(n−1)/2, we have 1 ≤ a ≤ (n−1)/2.

There are two additional graphical multisets:
* C is obtained from A by adding any absent edge between two ordinary degree-a vertices. It has one degree a−1, two degrees a+1, n−3 degrees a.
* E is obtained from B by deleting any edge between two ordinary degree-a vertices. It has two degrees a−1, one degree a+1, n−3 degrees a.

These changes exist in every corresponding realization: there are at least (n−1)(n−2−a)/2 ≥ n²/8 ordinary-ordinary nonedges in A, and at least ((n−1)a−(a+1))/2 = ((n−2)a−1)/2 ≥ n(a+1)/8 ordinary-ordinary edges in B. From any realization of E, adding an absent pair between one of the two degree-(a−1) vertices and one of the n−3 ordinary vertices yields C. Such a nonedge exists since a−1<n−3. Consequently edge monotonicity entails P(E) ≤ P(C), so either P(C)=1 or P(E)=0 (or both).

If P(C)=1, the fixed A graph supplies at least n²/8 critical nonedges. Otherwise P(E)=0, and every B graph supplies at least nD/8 critical edges with D=a+1. For D>n/32 this is at least n²/256, giving §2.1. For D≤n/32 the total degree na+1 ≥ nD/2 since a≥1, and §2.2 applies to the uniform labeled B ensemble. This argument uses only edge monotonicity between graphical multisets, not abstract coordinatewise monotonicity.

Together the cases prove the depth assertion of A.

## 5. Balanced bipartite theorem

For a fixed number j of edges between two n-vertex parts, minimize sum of squared degrees over both parts. Transferring an edge from a greater to a smaller degree vertex on the same side (difference at least 2) preserves degrees on the opposite side and reduces the objective. The balanced degree multiset on each side consists of t=j−nd in [0,n−1] entries d+1 and n−t entries d=floor(j/n). Thus every such pair of balanced multisets is graphical. Choose the first false-to-true balanced transition after the same optional complement-and-negate dual (relative to all n² cross pairs), so j+1≤ceil(n²/2) and d<n/2. The transition increases one low degree on each side even when t+1=n.

Put D=d+1, h=t+1, the new high count on each side. NO has h−1 high vertices on each side, YES h. An absent low-low cross pair in NO is critical, and an actual high-high cross edge in YES critical. For D≤n/32,h<3n/4, the l=n−h+1>n/4 lows on each side have at least l(l−d)≥n²/64 absent pairs. For D≤n/32,h≥3n/4, the YES high left vertices have hD incident edges, of which at most (n−h)(D−1) meet low right vertices. There are at least nD/2 critical high-high edges; one-side degree sum is also at least nD/2. Apply bipartite §2.2. For D>n/32,h<n/4, NO low-low nonedges number at least l(l−d)≥n²/16; for D>n/32,h≥n/4, bipartite §3 gives at least n²/2^17 critical edges in some YES realization. Both dense cases use §2.1. This proves the depth assertion of B.

## 6. Expected count and scope

If n≥2^12, the cap L=floor(n²/2^24)≥n²/2^25 is positive. An algorithm whose worst-input expectation were below n²/2^30 can be truncated at L queries, answering arbitrarily at truncation. For every input truncation probability is at most 1/32. Its error therefore is at most 1/3+1/32; the two hard distributions above, whose values differ, would require a difference of mean acceptance at least 1−2(1/3+1/32)>1/6. The proved comparisons give a difference less than 1/6, contradiction. For 64≤n<2^12, every nonconstant Boolean property with pointwise error at most 1/3 requires probability at least 1/3 of making any query on some input (the no-query behavior is independent of the input), so the asserted expected lower bound is weaker. Constants are deliberately nonoptimized.

This leaves general randomized AKR unresolved. Exact deterministic evasiveness is not derived. Uniform distributions are finite mathematical lower-bound witnesses; no graph sampling algorithm is required. No GPU or LLM benchmark is implied.

## 7. Exact reproduction

The companion fixture enumerates literal small simple and bipartite graphs and degree classes, checks the balanced transition forms and odd-wrap realizability with actual edge changes, checks finite posterior switching counts and physical inverse maps, and checks large sparse exact forward counts and debit/truncation inequalities. These finite controls supplement rather than replace the proof. Standard-library Python only; no external data, matrix operations or graph solver. See replay.sh and SHA256SUMS.

