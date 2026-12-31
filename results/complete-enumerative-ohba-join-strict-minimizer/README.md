# Enumerative Ohba theorem for all finite graphs, with strict list minimizers

## 1. Statement and comparison

All graphs are finite, undirected, simple. For a graph H and assignment L of q-element sets of colors, P(H,L) counts the proper vertex colorings using those sets. P(H,q) is the corresponding count when every list is [q]; P_l(H,q) is the minimum over all q-list assignments. The join G ∨ K_p adds a p-clique and every edge between the clique and the original graph.

**Theorem.** Let G have n vertices. For n ≥ 2 and every integer p ≥ (100n)^(6n), the join J=G ∨ K_p is enumeratively chromatic-choosable:

    P_l(J,q) = P(J,q) for every positive integer q.

Moreover, for every q ≥ p+χ(G), the minimizing list assignments are precisely the constant assignments (all vertex lists are the same q-element set). In particular every nonconstant assignment at a colorable q gives strictly more proper colorings. For n ≤ 1 this assertion holds simply because J is complete (with the vacuous empty-graph convention).

This resolves Allred–Mudrock's Conjecture 6 in *Enumerative Chromatic Choosability* (arXiv:2505.05662v1, May 8 2025, §1.3, and Electron. J. Combin. 33(4), P4.6, 2026), and gives a uniform explicit sufficient join size exp(O(n log n)) plus the equality-case conclusion. The current direct follow-up, Allred et al., *Enumerative Chromatic Choosability of Complete Multipartite Graphs with Small Partite Sets* (arXiv:2611.28340v1, November 20 2026), restates the full question as Conjecture 2; its Theorem 3 and subsequent applications address certain uniquely colorable graphs only at the chromatic number. August's Zhang–Dong non-persistence theorem (arXiv:2608.19773v1, Theorems 6–7) shows that equality at one colorable list size alone need not persist to the next; that separate question is already solved. The theorem here treats every list size and does not infer persistence from a single equality. The October 2026 cone-of-theta-graphs result arXiv:2610.15132v1 is a special family. The December 11 2026 Zhao–Yan–Lu theorem arXiv:2612.35800v1, §1.2, supplies the separate large-list-size bound τ(G)≤ceil(8m/log(m+1)) for m≥1; it is credited and used solely for an already-large residual list size. The proof below does not use a graph optimization algorithm or the matching-counting machinery of the November paper, only elementary color-counting and averaging.

Direct primary sources:
- https://arxiv.org/html/2505.05662v1 (Conjecture 6)
- https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p6
- https://arxiv.org/html/2611.28340v1 (Conjecture 2 and Theorem 3)
- https://arxiv.org/html/2608.19773v1 (Theorems 6–7, distinct non-persistence)
- https://arxiv.org/abs/2610.15132
- https://arxiv.org/html/2612.35800v1 (large threshold result, §1.2)

Targeted current primary searches through December 31 2026 found no equal-scope general join theorem. This is a purely abstract graph-counting result. The sufficient p is intentionally loose; no optimal polynomial or sharp join-size threshold, hardware or measured acceleration is claimed.

## 2. Two literal extension products

Write q=p+r and fix a q-list assignment on J. Write X_v for the original-graph lists, and C_i for the list of clique vertex i, 1≤i≤p. All sets have size q. For each proper coloring f of G from the X_v, let S(f) be the set of its used colors, s=|S(f)|. Let E(f) count extensions to the clique. Precisely, these are injective choices from the p sets C_i minus S(f). For nonnegative integers a≥t write (a)_t=a(a−1)...(a−t+1), including (a)_0=1. The ordinary factor for a core coloring with s≤r colors is

    B_s=(q−s)_p,     B_s/(q)_p=(r)_s/(q)_s.                         (1)

If s≤r, every shortened list has size at least q−s. Thus E(f)≥B_s by choosing the clique colors in any order. If k of the clique lists omit at least one member of S(f), the shortened good lists have size at least q−s+1. Put the p−k other rows first, then the k good rows. At the j-th choice, at most j−1 prior colors can be forbidden. Multiplying the literal lower choices gives

    E(f) ≥ B_s (r−s+k+1)/(r−s+1)
         = B_s [1+k/(r−s+1)].                                   (2)

The ratio follows by telescoping the k consecutive last factors; for k=0 the bound is B_s.

If s>r, put h=s−r. Call a clique row good when it contains at most r members of S(f), so its shortened list has size at least p. If there are k good rows with k≥h, put the p−k other rows first. Each of those has shortened size at least p−h, and the good rows have size at least p. The same choice product is

    E(f) ≥ (p−h)_(p−k) k!
         = (p−h)! k!/(k−h)!
         = p! binom(k,h)/binom(p,h).                               (3)

When k<h we use only E(f)≥0. We only apply (3) with h≤p. In particular with s=r+1, the bound is valid for every k including zero and is E(f)≥p! k/p. These are counts of distinct literal clique assignments, with no assumption that the clique row lists coincide.

Uniform ordinary colorings satisfy

    P(J,q)=(q)_p P(G,r).                                           (4)

We shall divide all assignment counts by (q)_p and compare to P(G,r).

## 3. Large residual r, and the bounded remaining range

For q<p+χ(G), the ordinary count is zero and hence so is the minimum, since the identical assignment is permitted. Hence suppose r≥χ(G). The case n≤1 is complete: for a clique on N vertices and q≥N, the sequential list count is at least (q)_N. If two lists differ, choosing those two vertices first gives strictly more choices for the second vertex on at least one first choice; all later factors are positive, proving strictness.

Let n≥2 and R=8n²+2. The cited December threshold result with m=|E(G)| shows P_l(G,r)=P(G,r) for all r≥R. Indeed log(m+1)≥log 2>1/2 for m≥1, so ceil(8m/log(m+1))≤16m+1<R; an edgeless graph is immediate. For each clique coloring, each residual core list has size at least r. Restricting to arbitrary r-subsets gives at least P(G,r) proper extensions. Thus (4) follows by the clique lower count.

For strictness in this range, different clique lists already give strictly more than (q)_p clique colorings, by the complete-graph argument. If all clique lists equal C but a core list X_v differs from C, choose a color c∈C minus X_v and use it in one of the clique slots; this clique coloring exists because p≥1 and q≥p. Its residual list at v has size at least r+1, and all other sizes at least r. For arbitrary residual lists of sizes r+d_v≥r, independently averaging over their uniform r-subsets gives

    P(G,residual) ≥ P_l(G,r) prod_v (r+d_v)/r.

Indeed each given residual proper coloring belongs to a uniformly chosen product of r-subsets with probability prod_v r/(r+d_v). This is Allred–Mudrock's Lemma 25 counting inequality, also proved here for clarity. When some d_v>0 it is strictly greater than P(G,r)>0. All the other clique colorings still have the baseline number. Consequently the equality classification holds for r≥R.

For the rest assume 1≤χ(G)≤r<R. We have p≥(100n)^(6n)>R, q=p+r<2p, q≥8n², and P(G,r)≤R^n. For equal-size sets define distance d(A,B)=|A minus B|=|B minus A|; it satisfies the triangle inequality. Divide cases by whether two core lists have distance at least q/(2n).

## 4. Far core-list discrepancies

Suppose d(X_u,X_v)≥q/(2n) for some pair. For each clique row i mark precisely the core vertices v with d(X_v,C_i)≥q/(4n). Every row has some marked vertex by the triangle inequality. Among the at most 2^n mark patterns choose one nonempty marked set M occurring on at least p/2^n clique rows, the set I of those rows.

Choose any proper partition of G into χ(G) nonempty independent blocks (only its existence is needed). Split each marked vertex into a singleton, leave the unmarked portion of each block together, deleting empty portions. The resulting s' blocks are independent, 1≤s'≤n, with at most χ(G) unmarked blocks. For each unmarked block, the intersection of its lists has size at least 3q/4: choose one row of I, then each unmarked list omits fewer than q/(4n) of that row's q colors, so all of them share at least q−n q/(4n) colors in that row. This is an intrinsic bound on the intersection.

Let F be the literal assignments of distinct colors to these s' blocks, chosen from their list intersections. Each is a proper core coloring, and |F|≤q^(s') (each list intersection has size ≤q). For any row i∈I, count the members whose marked singleton colors are all outside C_i. Choose marked colors first. Each marked list offers at least q/(4n) colors outside C_i. Avoid the at most n previously used colors; since q≥8n², at each marked choice at least q/(8n) remain. Then choose distinct colors for the unmarked blocks from their intersections. Their size is ≥3q/4; avoiding prior colors leaves at least q/(8n) as well. At least (q/(8n))^(s')≥(8n)^(-n) q^(s') literal assignments are obtained for every i∈I.

For f∈F let k(f) count the rows i∈I where all its marked colors are outside C_i. Summing these actual incidences gives

    sum_{f∈F} k(f) ≥ a p q^(s'),     a=(16n)^(-n).

Since each k≤p and |F|≤q^(s'), at least b q^(s') members have k≥bp, where b=a/2: otherwise the sum would be less than (b+b)p q^(s'). For every such member at least one used color is absent in all k rows, and at most χ(G)≤r of its used colors belong to any of these rows, because all marked colors are absent.

If s'≤r, use (2), keeping only the additional term, and (1). Normalized by (q)_p, the count from these members alone is at least

    b q^(s') [(r)_(s')/(q)_(s')] bp/(r−s'+1)
      ≥ b² p/R > R^n ≥ P(G,r).                                    (5)

Here (q)_(s')≤q^(s'), (r)_(s')≥1, r−s'+1≤R. If s'>r, take h=s'−r≤n. Our size bound ensures bp≥2n. For k≥bp the ratio in (3) is a product of h factors, each at least k/(2p)≥b/2. Then, using binom(q,r)≤q^r, the normalized count of the good members alone is at least

    b q^(s') (b/2)^h / binom(q,r)
      ≥ b (b q/2)^h ≥ b² q/2 > R^n.                              (6)

We used h≥1 and bq/2≥1. This is strictly above the ordinary normalized count.

## 5. Near core lists: deficit and surplus

Now every two core lists have distance <q/(2n). Let Π be the set of partitions π of V(G) into nonempty independent blocks with s(π)≤r. A proper core coloring using at most r colors is uniquely specified by its equality partition π∈Π and distinct labels on the blocks, each from its list intersection. For a block B let

    I_B=intersection_{v∈B} X_v,   d_B=q−|I_B|,   D_π=sum_{B∈π} d_B.

For each B, by fixing a representative of B and deleting colors missing in another member, |I_B|≥q−(|B|−1)q/(2n)>q/2. For π with s blocks let N_π be the actual number of assignments of distinct labels to its blocks. A sequential count gives N_π≥prod_{j=1}^s(q−d_{B_j}−j+1). The factors are positive because q≥8n². Telescoping the product difference against (q)_s gives

    (q)_s − N_π ≤ D_π q^(s−1).                                   (7)

This uses that all factors are at most q; the actual N_π itself may exceed the ordinary count. Every such coloring extends with at least B_s choices by (1). The uniform normalized count is sum_{π∈Π}(r)_s=P(G,r).

Let M0=max_{π∈Π,B∈π} d_B(r)_{s(π)}, and interpret it as zero if all deficiencies vanish. All partitions together have at most n^{n+1} block occurrences (a partition of n labeled vertices is determined by the map giving the least vertex in each vertex's block, hence at most n^n partitions, each at most n blocks). Since (q)_s≥(q/2)^s, (7) and (1) show

    sum_{π∈Π} N_π B_s/(q)_p
       ≥ P(G,r) − 2^n n^{n+1} M0/q.                              (8)

If M0>0, fix a maximizing pair (π,B), s=s(π), d=d_B>0, and let t=|B|≥2. Write U=union_{v∈B} X_v. If |U|=q+e, each X_v omits exactly e colors of U; hence |I_B|≥q+e−te and e≥d/(t−1). Thus for every clique row C_i,

    |U minus C_i| ≥ d/(t−1) ≥ d/n.                               (9)

For each color c in U minus C_i fix one supporting v∈B. Split v off B and give it c. The other s blocks (the remainder of B and the unchanged original blocks) have list intersections of size at least q/2; choose distinct colors for them, avoiding c, sequentially. There are at least (q/4)^s such assignments because at most n colors have been forbidden at any step. Each is a proper core coloring with exactly s+1 colors, and its used color c is absent from row C_i. Among this construction for a fixed i, any literal resulting coloring is counted at most twice: if |B|>2 its singled-out vertex is uniquely identifiable by the two equality blocks within B; if |B|=2 either singleton could be the singled-out one. Given that vertex and its color the other labels are determined.

Let F* be the total set of proper core assignments arising from splitting one vertex off this particular B and choosing distinct labels on the resulting blocks (no restriction to a particular i). For f∈F*, k(f) counts all clique rows missing at least one of its used colors. Summing the foregoing literal witness counts and using s≤n yields

    sum_{f∈F*} k(f) ≥ p c_N d q^s,    c_N=1/(2n 4^n).             (10)

If s<r, F* uses s+1≤r colors. These assignments were already counted with their baseline B_(s+1) in (8); we add only the bonus in (2), not that baseline again. By (1), their additional normalized extensions sum to at least

    [(r)_(s+1)/(q)_(s+1)] [p c_N d q^s/(r−s)]
       ≥ (p/q)c_N d(r)_s = (p/q)c_N M0
       ≥ c_N M0/2.                                               (11)

If s=r, instead they use r+1 colors and were not counted at all in (8). Apply (3) with h=1, including k=0. Their normalized contribution is at least

    c_N d q^r / binom(q,r) ≥ c_N d r! = c_N M0.                   (12)

Since q>2·2^n n^{n+1}/c_N, either surplus is strictly greater than the possible aggregate deficit in (8). Hence P(J,L)>P(J,q) whenever M0>0 in this near case.

If M0=0, (8) provides the ordinary lower bound directly. For strictness, fix any π∈Π (e.g. a χ(G)-partition). Each block's lists must be identical because its intersection has size q. Every color in each of the core lists occurs in some proper core assignment with this partition: assign that label to its block, and choose distinct remaining block labels greedily; all sets have size q≥s. If a color in a core list is missing from some clique row, that assignment has k≥1 in (2) and gives strictly positive surplus on top of the full baseline (8). Otherwise each clique list contains the union of all core lists. Every list has the same size q, so core and clique lists must all be exactly identical. Constant lists give equality by definition.

## 6. Uniform numerical guards

Here are explicit loose guards sufficing for every inequality above. For n≥2 put P0=(100n)^(6n), R=8n²+2, b=1/[2(16n)^n], c_N=1/(2n4^n). We require

    P0>R,      P0≥8n²,     bP0≥2n,     b²P0/R>R^n,
    b²P0/2>R^n,            P0>2·2^n n^{n+1}/c_N.

They follow immediately from R≤9n², b≥(32n)^(-n), and n≥2. In more detail, the first two are trivial. The bound b²P0/R≥(100n)^(6n)/[(32n)^(2n)9n²] exceeds (9n²)^n, since the quotient after dividing by (9n²)^n is [100^6/(32²·9)]^n n^(2n−2)/9>1. This also implies b²P0/2>R^n (R≥2), and bP0≥2n since b≤1 and R^n≥2n. The final right side equals 4n^{n+2}8^n; P0 is strictly larger for n≥2. All conditions persist with p≥P0 and q≥p. This completes the proof, with a nonoptimized sufficient p=exp(O(n log n)).

## 7. Exact checks

The accompanying standard-library verifier independently counts small literal clique extensions, proper core colorings and full joined assignments; checks all eligible partition products, actual split-color incidences and multiplicities, actual far type incidences, and the exact large integer guards. These controls are reproducible finite tests of the proof ingredients, not an exhaustive enumeration at the huge sufficient p. The mathematical argument above supplies the universal conclusion. No real data, GPU/LLM benchmark, graph-processing optimization, or numerical solver is used.
