# Sharp probe exponent for local bounded-outdegree orientations in the adjacency-list model

## Statements and scope

The standard stateless local computation algorithm (LCA) has access to a fixed labelled simple undirected graph on n vertices. On a query consisting of an existing edge, it returns one of its orientations. Every invocation uses the same fixed random tape; invocations do not communicate. A degree probe or an indexed adjacency-list probe is one ordinary probe. Port orders can be arbitrary. The success requirement is that, with probability at least 0.9 over the shared tape, the orientations of **all** edges simultaneously have maximum outdegree at most r.

**Theorem 1 (sharp adjacency-list exponent).** There is an absolute c>0 such that, for integers 1<=a<=r<=c sqrt(an), orienting graphs of arboricity at most a requires Omega(an/r^2) ordinary probes per edge in the worst case, even with degree probes and advance knowledge of a partition into the labelled groups used in the proof. In particular for forests the optimal ordinary probe complexity is, up to logarithmic factors, n/r^2 for 1<=r<=c sqrt(n). For general arboricity the lower exponent matches the current ordinary-probe upper bound for r>=C a log n in the nontrivial range. The lower bound also holds for worst-case expected ordinary probe count, with a different absolute constant.

**Theorem 2 (mixed oracle barrier).** Suppose adjacency-matrix entries are also allowed, with Q_A the hard maximum number of ordinary probes per query and Q_M the hard maximum of matrix probes. In the same range, writing probe budgets plus one to allow zero probes of a given type,

    (1+Q_A)(1+Q_M) = Omega(an/r^2).

This is a necessary tradeoff, not a matching upper bound in the stronger matrix-access model. In particular we do NOT claim the quadratic ordinary-probe lower bound against arbitrarily many matrix probes. No online updates, numerical sparse-matrix algorithms, hardware timings, or graph optimization implementations are asserted. The matrix here means solely the Boolean edge-existence oracle from the published LCA model; no matrix arithmetic is used.

### Direct current comparisons

* Mitrović, Rubinfeld and Singhal, [Locally Computing Edge Orientations](https://arxiv.org/abs/2501.02136), ESA 2024, Theorem 3.1 gives Omega(sqrt(n)/r) even with adjacency-list, degree and adjacency-matrix probes. Proposition 3.4 gives Õ(n/r) ordinary probes for forests at smaller r, and Proposition 3.2 gives O(1) degrees-only for r>=sqrt(2an). Section 1.2.1 explicitly asks about the gap. We retain their hidden-star inspiration, but use uniform private-leaf placement, a neutral reference oracle and a separate accounting of probe types. Their **stronger** matrix-access lower bound is not replaced by a stronger same-model bound for equal probe budgets.
* Levi and Rushkin, [Improved Local Computation of Edge Orientation](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2026.75), APPROX/RANDOM 2026, Theorem 1 obtains O(an log^2(n)/r^2) ordinary probes when r>=C a log n. They explicitly describe the polynomial gap versus the 2024 lower bound. Combining our forest lower with their upper above logarithmic r, and reading the entire O(n)-edge forest below logarithmic r, gives the stated sharp power for all nontrivial forest r. Their expected cost over random vertices is not the same as the worst-case expected per-edge cost here.
* Direct primary searches through 2026-12-29 for adjacency-list-only lower bounds, mixed probe budgets, and matching local orientation exponents found no equal-scope theorem. The 2026 upper itself is not claimed new.

## 1. A padded-star distribution and its neutral coupling

First use arboricity one. Integers M>=s+1, D>=s, s>=2 specify M publicly known core vertices A, and L=MD-2 publicly known leaf-label vertices B. Thus the number of labels is M(D+1)-2. Additional vertices, if needed to reach n, are permanently isolated. Choose a hidden center z uniformly in A, then a uniformly random set C of s other core vertices. Connect z to C. For every core x, fill its degree to exactly D with distinct private leaves. Allocate uniformly the required number L-2(s-1)=MD-2s of labels from B to private-leaf slots, leaving the other 2(s-1) isolated. Use independently uniformly permuted adjacency ports at each core, conditional on its neighbors. All nonisolated leaves have degree one. This is a simple forest with exactly s red (core-core) edges.

Fix two distinct core labels u,v and condition on the query edge uv being red. The center is equally likely u or v; the other s-1 red neighbors S are a uniform (s-1)-subset of A minus {u,v}, independent of that fair choice. Here is a common reference experiment for the two conditional distributions.

Generate a neutral core graph with only the edge uv, fill all cores to degree D using all L private leaf labels in uniformly random order, and randomly permute each core list. This reference depends on u,v but not on S or the choice of center. To construct the actual world with center z=u or v, independently choose s-1 different non-uv slots of z (uniform), and for each x in S choose one uniformly random leaf slot of x. Pair the chosen slots of z uniformly with S. Remove those private leaf edges and make their leaf labels isolated; replace the two slots in each pair by the mutual red edge zx. The original uv stays unchanged.

There are exactly s-1 rewired leaf slots at z and one at each x in S. High degrees D and the unchanged uv are preserved. The chosen red ports are uniform, and conditional on all red ports the remaining leaf permutation is uniform over injections of the required number of distinct labels. Thus the actual world's marginal law is exactly the conditional padded-star distribution, not an independently altered or biased oracle. This is a coupling of **finite combinatorial oracles**, not a numerical or continuous model.

## 2. Transcript distance for adaptive probes

Fix any deterministic query algorithm, including a fixed value of its shared random tape. Run it on the neutral graph for the supplied edge uv. Its whole reference run is independent of the hidden choices S,z and of the slot replacements. Couple the actual run to it until the first changed reply (and continue the reference run regardless). A union bound over the reference-run replies is valid for adaptive algorithms, since before a changed reply the two query sequences agree.

Write q for the maximum ordinary probes and p for the maximum matrix probes. A cap at q,p can be enforced on the reference run even when the algorithm is only promised correctness on the actual class; the reference graph is itself a forest, and the same cap defines the transcript. We only need the following nonvacuous regime:

    q <= D/4, p <= M/4, M>=4, D>=4.

When either budget is larger, the stated lower inequalities hold directly with absolute constants.

**Ordinary probes.** Conditional on the entire neutral graph and its port orders, the chance that any specified core port changes is at most (s-1)/(D-1) <= s/(D-1). The degree of a core never changes. A probe of a neutral private leaf (degree or its only valid adjacency slot) can differ only if the corresponding core port was selected for replacement, with the same probability upper bound. Invalid ports and permanent isolated vertices never change. Therefore all q ordinary probes contribute at most q s/(D-1) to the probability of discrepancy. This argument allows arbitrary indexed leaf and core probes and arbitrary prior degrees.

**Matrix probes, core-core.** Other than uv, only pairs between one of u,v and an element of S can change. Since the entire reference run is independent of S, each such probe has discrepancy probability at most (s-1)/(M-2). All other core-core probes are unchanged.

**Matrix probes, leaf-core.** Neutral nonedges remain nonedges; the only changed answers in this class are deletion of a present private-leaf edge. If the neutral positive edge was already revealed by an ordinary list probe or previous positive matrix reply, any change is already charged to that earlier reply. We charge only a first revelation by a positive matrix probe. For a fixed adaptive prefix of neutral replies, suppose the algorithm tests pair (y,x), with y a leaf whose parent has not been revealed. Let U be the set of leaf labels mentioned earlier as query arguments or returned by a probe, excluding y. There are at most 2(q+p) such labels. The conditional neutral distribution consists of uniform leaf assignments to labelled core slots compatible with the prefix (including any reported ports, and random remaining core order). Let E be the set of core labels excluded as y's parent by earlier negative matrix replies; |E|<=p.

We count assignments under this conditional law where y belongs to x. Swap y with any as-yet-unmentioned leaf label z not attached to any core in E and distinct from y. This preserves the prefix: z has never been mentioned, no revealed port contains y or z, and y's negative matrix replies remain negative. There are at least L-2(q+p)-1-pD eligible z. For each resulting assignment, at most D possible z can undo the swap, since z must now occupy a slot of x. All port orderings are part of the uniformly weighted assignment and unchanged except for this swap. By double counting,

    Pr(parent(y)=x | neutral prefix) <= D/(L-2(q+p)-1-pD).

In the nonvacuous regime with M,D>=4, the denominator is at least MD/4 (a direct substitution of L=MD-2, q<=D/4, p<=M/4 gives an even stronger constant for sufficiently large M,D; the stated quarter bound holds for M,D>=4). Thus the probability of a fresh neutral positive reply is at most 4/M. A neutral positive reply can change only by being removed, whose probability conditional on the complete neutral assignment is at most s/(D-1)<=1. We can simply use 4/M as an upper bound on the discrepancy contribution of each fresh matrix probe. Matrix probes involving two leaves or permanent isolates never change.

Combining the three classes, from the neutral reference to EITHER actual world the probability of the first changed reply is bounded by

    epsilon <= q s/(D-1) + 6 p s/(M-2).                 (1)

The last constant is deliberately loose. It covers both matrix terms, including adaptive fresh revealed positives. With no matrix probes only the first term is needed, and no counting of neutral prefix assignments is needed. Note that conditioning on earlier **actual** non-discrepancies is unnecessary; the proof uses the unconditional common reference run for all candidate changes.

## 3. From an edge's indistinguishability to a global orientation lower bound

The reference run and its output are independent of which endpoint u,v is the hidden center. Thus it directs uv out of the center with probability exactly 1/2. Under the coupling its direction in the actual graph differs from this reference with probability at most epsilon. Averaging over the shared random tape preserves this lower bound, even though different output edges are correlated.

Now sample a uniformly random red edge of the actual graph. Its two endpoint labels have exactly the conditional distribution used above when those labels are fixed. Consequently the expected number of red edges directed out of the center is at least s(1/2-epsilon). If every vertex has outdegree <=r with probability 0.9, that same expectation is at most 0.9r+0.1s, since there are only s red edges at the center. For s>=16r and epsilon<=1/8 this is impossible.

For ordinary probes only, the coupled marginal remains valid for a truncated algorithm that may exceed the cap on some inputs; define a fresh output rule by stopping at the cap and using any fixed fallback orientation. If the original algorithm has worst-case expected ordinary probes <=t, then over the actual random graph, red query and random tape the probability of truncation is <=t/q by Markov's inequality. The lower bound on the original expected outward red count is therefore s(1/2-epsilon-t/q). Choosing a cap q a fixed small multiple of D/s and t<=q/16 still gives a contradiction. This proves ordinary lower bounds for worst-case expected probes, without assuming the truncated algorithm is globally successful.

## 4. Arboricity parameter and optimized budgets

For integer a>=1, replace every base vertex by a labelled group of a vertices. Replace each base edge by all a^2 edges between its endpoint groups. This graph has arboricity at most a: for each j=0,...,a-1, retain the edges from clone i to clone (i+j) mod a, using a fixed ordering of the base endpoints. In one such class, projection of each vertex's incident edges onto the base forest is bijective. A cycle in this finite lift would project to a nonbacktracking closed walk in a forest, impossible. Each class is therefore a forest, and the classes partition the edges. Permanent isolated labels may be added at the end.

Give the LCA full knowledge of the groups and port convention. Every clone's adjacency list consists of consecutive blocks of a neighbor clones, ordered by the base adjacency list, with known order inside each block. Hence each clone degree or indexed list probe is answered by at most one base probe. Every clone adjacency-matrix probe is answered by one base matrix probe (or immediately for same-group labels). This is an ordinary explicit graph, not a succinct input or an arithmetic encoding.

The red group star has a^2 s physical edges incident to the central group. Given any particular red physical edge of the queried two groups, the same neutral experiment couples the two hidden centers; all transcript bounds carry over exactly. Its expected direction out of the center group is >=1/2-epsilon. Summing over the red physical edges gives expected outgoing red count from the central group >=a^2 s(1/2-epsilon). Global success bounds it by 0.9 a r+0.1 a^2 s. Choose s=ceil(16r/a), so epsilon<=1/8 again contradicts success. The same truncation argument proves the worst-case expected ordinary bound.

For completeness let B=floor(n/a), and take c in the theorem sufficiently small so B>=1000 s^2 (changing the constant for finite rounding cases). We always choose M,D with M(D+1)-2<=B. For ordinary-only probes put M=s+1 (>=4) and D=floor(B/M)-1. Then D=Theta(B/s) and s/(D-1)=Theta(s^2/B). Formula (1) with p=0 yields q=Omega(B/s^2)=Omega(an/r^2). The bound on worst-case expected probes follows with the stated constant-loss truncation.

For arbitrary separate hard budgets suppose (q+1)(p+1)<=c0 B/s^2 with sufficiently small absolute c0. Choose M to be the nearest integer to sqrt(B(p+1)/(q+1)), and D=floor(B/M)-1. Since q+1,p+1 each are at most c0 B/s^2 and at least one, both M and D are at least 2s for c0 small enough, their product is Theta(B), and q<=D/4,p<=M/4. Rounding changes only absolute factors. Substituting these parameters in (1),

    q s/(D-1) + 6 p s/(M-2)
        <= C s sqrt((q+1)(p+1)/B) <= C sqrt(c0) <= 1/8.

This contradicts global success and proves the mixed-oracle product barrier. The optimum ordinary exponent for forests follows by the directly cited upper bound and full adjacency-list reading at r=O(log n); for that small-r regime n <= O(log^2(n)) n/r^2. The ordinary upper is not being extended to a matching mixed-oracle algorithm.

## 5. Exact reproduction

The accompanying default Python fixture uses integer arithmetic and exact finite counts. It enumerates complete labelled neutral port arrangements and literal rewiring choices on small padded stars, and compares their world-specific distributions with independent direct enumeration of actual red stars, including random isolates and port permutations. It also checks the assignment-swap counting inequality under adaptive-style negative query constraints, literal degrees and graph forests, the explicit a-fold lift and its partition into a forests on small cases, and the rounded integer mixed-budget parameter guards. Finite tests support the proof above; they do not prove the asymptotic statements by themselves. No hardware measurements.

## Independent reproduction and scope note

The original manifest was checked and a cold default Python replay reproduced the recorded evidence byte-for-byte. The ledger records 39,991,349 exact controls/counters; these finite checks supplement the proof. The ordinary adjacency-list lower matches the cited bound only in its stated range up to logarithmic factors. The extra mixed-budget statement concerns graph edge-existence probes, not a lower for unrestricted matrix-only algorithms.
