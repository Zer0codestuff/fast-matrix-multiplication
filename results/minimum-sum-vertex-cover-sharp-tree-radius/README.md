# Minimum Sum Vertex Cover on trees: sharp radius-two/radius-three complexity threshold

Research checkpoint, 2026-12-29. Standalone exact graph-combinatorial result; no numerical, hardware, scheduling-system or approximation-ratio claim.

**Theorem.** For finite simple unweighted trees, Minimum Sum Vertex Cover (MSVC) is NP-complete, even on trees having radius at most three (hence diameter at most six). The reduction has an integer threshold of polynomial magnitude and no weighted edges. Conversely, MSVC on a tree of radius at most two can be solved exactly in linear time. Thus the radius threshold is sharp. In particular this resolves the longstanding tree complexity question negatively unless P=NP.

The distinction matters: minimum vertex cover itself is linear-time on trees, whereas the latency objective that orders the vertices is not. This theorem does not show hardness at bounded maximum degree, hardness of approximation, or a tight ETH exponent.

## 1. Objective and star-assignment identity

Write `pos(v)` for the one-based position of a vertex in a permutation. The objective is

    cost(pos) = sum_{uv in E} min(pos(u),pos(v)).

An assignment chooses exactly one endpoint for each edge. Let d_v be the number of edges assigned to v, and for j>=1 put

    N_j = #{v:d_v>=j},
    F(d) = sum_{j>=1} N_j(N_j+1)/2.

Equivalently, if d_(1)>=d_(2)>=... are the counts in descending order, F(d)=sum_i i*d_(i). The equality follows by summing the contributions of the individual count levels.

The minimum of F over all edge assignments equals MSVC. In one direction any assignment yields a permutation by sorting its assigned counts in descending order, and the actual cost is at most F: every edge is covered by the time its assigned endpoint occurs. In the other direction any permutation yields the assignment to earlier endpoints with sum of position times count equal to its actual cost. Sorting those counts cannot increase this sum. Both directions apply to arbitrary finite graphs and include zero counts.

A useful exchange rule is independent of every other count: transferring one unit from a vertex with count a>=1 to a *distinct* vertex with count b>=a strictly decreases F. Indeed N_a decreases by one and N_(b+1) increases by one, so

    F_new-F_old = N_(b+1)+1-N_a <= -1,

since both vertices were counted in N_a but neither in N_(b+1). If b=a-1 the two counts simply swap. If b<a-1 the reverse transfer satisfies the strict-decrease condition, so the forward transfer strictly increases F. These statements require only that the new counts are nonnegative; all uses below are physical edge reassignments.

Consequently any pendant edge can be assigned to its non-leaf endpoint without increasing F (its leaf has count one before the transfer). This is true even when the non-leaf endpoint initially has count zero.

## 2. A physical binary gadget and the radius-two algorithm

Consider a center c with b pendant leaves, and d neighbors v_1,...,v_d, each with a_i private leaves, where the a_i are nonnegative integers in ascending order. Normalize the private leaf edges toward their centers. Freeze all other edge assignments in the graph, with the additional condition that any edges incident to c outside this gadget are not assigned to c and no other edge meets a spoke. If r of the d spoke edges are assigned to c, the center receives b+r and the spoke counts are a_i for selected spokes and a_i+1 for the others.

**Fixed-r minimization.** There is an F-minimizing choice of r smallest a_i. If a smaller a_i is not selected and a larger a_j is selected, switch their spoke-edge assignments. This transfers one count from the first spoke (a_i+1) to the second (a_j), so it decreases F if a_j>a_i and preserves F if equal. Repeating the exchange yields a prefix of the sorted a_i. The center count stays fixed throughout.

**Binary endpoint lemma.** Suppose additionally that consecutive a_i differ by at most one. Among these prefix choices, step r-1 to r transfers a unit from the spoke with count a_r+1 to the center with previous count b+r-1. Thus F increases, stays fixed, or decreases according as b+r-(a_r+1) is negative, zero, or positive. This last number is nondecreasing in r. The sequence of F values is therefore first nondecreasing and then nonincreasing, with possible equality steps. Its minimum occurs at r=0 or r=d. The exchange rule and this monotonicity hold with all other counts frozen at arbitrary values, even if those counts overlap the gadget's levels.

A tree of radius at most two has a center c with every other vertex a neighbor of c or a private leaf of one such neighbor. Use b=0, including direct leaves of c as spokes with a_i=0. First normalize all distance-two edges. The fixed-r argument applies without the consecutive-gap assumption. Compute the initial histogram N_j for c count zero and spokes a_i+1, in O(n) by a count-frequency array and suffix sums. Counting-sort the a_i, then scan all r=1,...,d. Each step changes just N_r and N_(a_r+1), one by +1 and one by -1 (cancel if equal); update the two triangular terms of F in constant time. Retain the minimum over r including zero. Construct the selected prefix assignment, count-sort vertices by assigned counts, and output the corresponding permutation. The star-assignment identity proves exactness. Finding a center by leaf peeling and verifying the radius takes linear time. A singleton is trivial. All counts and costs fit O(log n)-bit words, so this is linear time in the usual word model.

## 3. Exact-cover reduction: mirror-level binary variables

Use the NP-complete Restricted Exact Cover by 3-Sets problem (RXC3). A universe U={1,...,m}, m=3q with q>=1, is given with three-element sets S_1,...,S_M, each element occurring in exactly three sets. Counting incidences gives M=m=3q. The question is whether a subcollection covers every element exactly once, necessarily using q sets. Gonzalez (1985), Appendix A, Theorem A.1, establishes NP-completeness of this restricted problem. All gadget sizes below are polynomial in q, irrespective of how integer labels are encoded.

Fix b=2 and d=2m+6. There are d consecutive count levels

    ell_j = b+j       (j=1,...,d),
    j* = d+1-j.

Define the six tail indices P={1,2,3,d-2,d-1,d}; the other 2m indices encode two labels per universe element: j_e=3+e and j_e*=d+1-j_e. These are all distinct, partitioning the interior indices into m pairs.

For each S create a fresh center c_S with b private leaves and d fresh spokes. Each spoke has a_i private leaves. The multiset of a_i+1 consists of:
- one copy of each of the 2m interior levels ell_j;
- one extra copy of each of the two mirrored levels for each of the three elements e in S.

There are exactly d spokes, and the sorted a_i have consecutive gaps at most one. The binary endpoint lemma applies. In the baseline state r=0 the center receives count b and each spoke receives a_i+1. In the active state r=d the center receives count b+d while each spoke loses one. Hence the active state changes the threshold histogram by

    Delta N_(ell_j) = +1 if j is a tail,
                     -1 if j is one of the six labels of S,
                      0 otherwise.

Indeed the center alone adds one to every threshold from b+1 through b+d, while each spoke loses one precisely at threshold a_i+1. No threshold outside this interval changes.

Add q+1 fixed stars with ell_j pendant leaves for each tail index j. Each fixed star's center receives its pendant edges. Their purpose is to set every baseline tail's exact-count multiplicity to q+1.

**Make a single tree.** Include a fresh hub z and connect it by a single edge to each variable center and each fixed star center. Give z L=b+d+2 private leaves. This is a finite simple connected acyclic graph; every vertex is at distance at most three from z. First normalize all pendant edges inward (note that the spokes in this construction have strictly positive leaf counts). Now every non-hub endpoint of a hub connector has total degree at most b+d+1, while z has assigned count at least L, regardless of connector assignments. Transfer every connector not yet assigned to z toward z. By Section 1 these are strictly improving transfers. This does not change any original gadget counts relative to their disconnected versions.

Now apply the binary endpoint lemma to each variable in turn, freezing all the other counts. Each replacement is nonincreasing in F. Thus from EVERY physical edge assignment we can reach a normalized binary assignment with no greater F. Conversely every binary choice defines a physical edge assignment. The global minimum is exactly the minimum over binary selections. There is no assumption of uniform gadget choices, a predetermined optimal permutation, or independence of their costs.

The vertex and edge counts are O(q^3): O(q) gadgets with O(q) spokes each having O(q) leaves, plus O(q) fixed stars of O(q) leaves and the hub. Hence this is an explicit ordinary unweighted graph, not a succinct graph or a reduction using large numerical weights.

## 4. Exact objective equation and threshold

Let N_j^0 denote the baseline threshold counts when each variable is inactive, with all normalized connectors assigned to z. To avoid index ambiguity, set n_j^0=#{vertices with assigned count exactly ell_j}. Its values over the d consecutive levels are

    n_j^0 = C=M+3=3q+3 for the interior,
            T=q+1 for the tails.

The interior count is M baseline spokes (one per variable) plus the three set occurrences of that element. Every mirror pair has the same exact-count multiplicity.

Let H denote the number of vertices with count above ell_d (exactly the hub in this baseline) and D=sum_{j=1}^d n_j^0. For every j, the two suffixes of this mirror-symmetric exact-count array satisfy

    N_(ell_j)^0 + N_(ell_(j*))^0 = 2H+D+n_j^0.

Proof: reverse the second suffix using symmetry; it is a prefix through j. The interval is covered once plus the common level j. The vertices above the interval contribute 2H.

For any active subcollection A, let t=|A| and c_e=#{S in A:e in S}. Then sum_e c_e=3t. Changes to the literal histogram are t at each of the six tails and -c_e at the two labels of element e, and zero elsewhere. The sum of the changes is zero. Let F_0 be the exact baseline F (including the hub and all lower nonzero levels) and K=2H+D. Expanding each triangular term gives

    F-F_0 = sum_j N_(ell_j)^0 Delta_j + (1/2) sum_j Delta_j^2
          = 3t(K+T) - (K+C) sum_e c_e + 3t^2 + sum_e c_e^2
          = -(6q+6)t + 3t^2 + sum_e c_e^2.

The last line uses C-T=2q+2. Completing squares yields the exact identity

    F = B + 3(t-q)^2 + sum_{e in U}(c_e-1)^2,       (1)
    B = F_0-3q^2-3q.

All quantities are integers. The hub's large count and all unaffected thresholds are included in F_0; they cancel only in the difference calculation.

If RXC3 is YES, activate an exact cover. Its physical assignment attains F=B, and sorting its counts gives an ordering of cost at most B. Equation (1) and the all-assignment endpoint reduction establish that no ordering has smaller cost. If RXC3 is NO, every binary choice has strictly positive square penalty; as every physical assignment is dominated by a binary choice, every ordering costs at least B+1.

The threshold B is polynomially bounded: F_0<=n|E|<n^2 and the subtraction has magnitude O(q^2). The map is polynomial-time and uses no weighted values. A permutation is a polynomially verifiable certificate. This proves NP-completeness on trees of radius at most three and, together with Section 2, the sharp radius boundary. The reduction also proves NP-hardness for forests and treewidth-one graphs and uses no hypothesis stronger than the standard source NP-completeness theorem.

## 5. Direct prior-art gate and scope

- [Gonzalez, *Clustering to minimize the maximum intercluster distance*, TCS 38 (1985), 293–306](https://sites.cs.ucsb.edu/~teo/papers/TCS-ktmm.pdf), Appendix A Theorem A.1, directly proves RXC3 NP-completeness. Only that theorem is imported.
- [Biniaz, De Carufel, Maheshwari, Odak, Smid, *Minimum Sum Vertex Cover via Minimum Vertex Cover*, ISAAC 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ISAAC.2026.11), [full primary text, arXiv:2609.27117v1](https://arxiv.org/html/2609.27117v1). Section 1 identifies exact complexity on trees as a longstanding open problem and specifically explains why treewidth-one complexity is unresolved. Theorem 1 supplies approximation bounds including 4/3 for subcubic trees; Theorems 16 and 22 supply separator exact algorithms and hardness for planar graphs respectively. The star-cover viewpoint in Section 3 (partitioning edges among centers and ordering decreasing sizes) is credited. The new argument supplies the arbitrary-assignment identity, physical binary gadget, mirror-level square construction, connected radius-three reduction, and radius-two threshold algorithm, not another approximation of their bound. This reduction has unbounded degree and is consistent with the paper's results.
- [Aute and Panolan, *Parameterized algorithms for minimum sum vertex cover*, TCS 2025](https://doi.org/10.1016/j.tcs.2024.115032), Introduction explicitly leaves trees open; they give exact algorithms in different parameters.
- [Zhang and Cao, *Minimum Sum Set Cover: Structures and Algorithm*, arXiv:2605.21920v1](https://arxiv.org/html/2605.21920v1), general optimal-prefix structure, not the tree decision classification.

Primary arXiv, 2025–26 literature and relevant public GitHub searches were checked before and after the proof through the date above. No equal-scope tree NP-hardness result was found; this is a novelty assessment, not a guarantee of absence. No claim concerns bounded-degree trees, a new ratio, practical runtime speedups, or an exact GPU implementation.

## 6. Reproduction

The companion exact integer verifier tests the assignment/permutation identity on literal small trees, endpoint and prefix exchanges with arbitrary external histograms, explicit YES/NO restricted-cover tree instances at radius three, all their binary assignments against equation (1), physical ordering costs, all-radius-two optimization on small examples, and normalization of actual nonbinary edge assignments. These finite checks are controls, not a replacement for the universal proof. `bash replay.sh` checks the committed evidence byte-for-byte, and `sha256sum -c SHA256SUMS` checks all files.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 13,888,471 exact controls/counters; these finite checks supplement the proof. The tree radius boundary is for exact unweighted MSVC (unbounded degree). The hardness is not an approximation or ETH lower bound.
