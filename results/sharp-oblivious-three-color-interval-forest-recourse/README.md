# The exact adversary gap for fully dynamic three-color interval forests

## Result and scope

The input is a fully dynamic family of nonempty half-open real intervals, of depth at most two and population at most N. Updates are single interval insertions and deletions. The algorithm must display a proper color field on every live interval after each update, from a fixed palette of three colors. Recourse counts surviving old intervals whose displayed colors change (counting a new interval's first assignment costs at most one more). We distinguish an oblivious update tape, fixed independently of the algorithm's random bits, from an adaptive adversary that can see the displayed coloring.

**Theorem.** Against an oblivious tape there is a randomized algorithm with O(N^(1/3)) expected recourse at every update and O(N^(1/3) log(N+2)) expected comparison-RAM update time, using O(N+1) ordinary words, with known population cap N. These expectations are unconditional at each index of an arbitrary fixed tape, not conditional on a revealed history. The algorithm is always correct. Conversely, there is a single explicit deterministic periodic update tape (with an initial leaf bank, population cap N, and arbitrary duration) on which EVERY sequence of proper displayed three-colorings, even one chosen with knowledge of the entire tape, incurs Omega(N^(1/3)) amortized recourse. The lower is pathwise and thus applies to randomized algorithms. No randomization is used in the adversary's tape.

Together with the previously proved deterministic O(sqrt N) worst-case upper and adaptive Omega(sqrt N) amortized lower in [the interval-coloring palette-threshold packet](../sharp-fully-dynamic-interval-coloring-palette-threshold/README.md), this gives a strict, tight polynomial separation: Theta(N^(1/3)) randomized expected amortized recourse for oblivious updates versus Theta(sqrt N) for adaptive updates, or for deterministic algorithms on worst-case fixed tapes. For the latter, run the adaptive lower against the deterministic policy and fix the resulting tape in advance; its realized colors are unchanged. The new randomized upper also bounds the worst fixed update index in expectation. The known cap can be removed for an amortized result by geometric population epochs (Section 2.4). The fixed-tape lower extends to k+1 colors at all depths k>=2 through k-2 permanent universal intervals; no matching upper is asserted for k>2.

The new upper uses degree-dependent random separators whose eligibility is a function only of the current graph and independent per-identity marks. The new lower uses a **fixed color-blind two-block sweep**, then a fixed sequence of parity toggles. The sweep forces a long robust monochromatic run OR a genuine leaf-recoloring debt, without inspecting any displayed color or changing the update tape. This is not a probabilistic transfer of the earlier adaptive adversary, nor a lower for ordinary edge updates. Both the exponent and the absence of an adaptive adversary are essential conclusions.

## 1. Geometry and locally mutable spine

We recall the interval-forest lemmas from the preceding packet, for completeness. The intersection graph is a forest: a cycle's interval with minimum right endpoint has its two cycle neighbors intersecting it and each other just to the left of that endpoint. The induced subgraph of vertices of degree at least two in each connected component is a path (or singleton or empty). Indeed it is connected in a tree; among three pairwise disjoint neighbors of an interval, the middle one lies inside that interval, so any other neighbor of the middle one would create a triangle. Thus at most the extremal two neighbors are nonleaves. Call these paths the spine. Every remaining nonisolated vertex belongs either to a two-vertex component or is a leaf of one spine vertex. Write w(v) for the number of leaf neighbors of a spine vertex v. The sets of leaves of distinct spine vertices are disjoint, and the sum of w(v)+1 over all spine vertices is at most N.

A legal insertion of I meets a family of previously pairwise disjoint neighbors. Only the first and last of them in geometric order can be nonisolated beforehand; all the other ones are inside I and were isolates. The reverse applies to deletion: only the extreme two old neighbors can be spine vertices. Every surviving vertex's total degree changes by at most one; a surviving vertex crossing the spine boundary has degree 1 or 2 on both sides. Therefore only O(1) spine records (including the directly inserted/deleted interval, changed endpoints of spine edges, changed w(v), and old nonisolated neighbors with category changes) need creation, deletion, or modification per update. A surviving spine vertex's leaf load changes by O(1): its degree changes by at most one and the number of its spine neighbors is always in [0,2]. The same statements hold for endpoint ties under the given half-open convention.

We use the following literal color convention:
* isolates have color 1, each two-vertex component has colors 1 and 2;
* an independent set of selected spine vertices, called separators, has color 1;
* the other spine vertices have colors 2 and 3, alternating inside the paths between separators;
* each leaf of a separator has color 2, each other spine leaf has color 1.

Every such assignment is proper. No implicit renaming of a large interval set is permitted.

## 2. Randomized upper

### 2.1. Independent degree-priced eligibility

Let R be any positive integer at most N+1, with the optimizing choice R=ceil((N+1)^(1/3)). Choose Q to be a power of two at least 4(N+1) and less than 8(N+1). At each interval identity's insertion draw its own independent uniform integer U_v in [0,Q-1], carried unchanged for its lifetime, even when it is not on the spine. On a given current spine define

    p_v = floor(Q min(1/4, R/(w(v)+1)))/Q.

A spine candidate is v with U_v < Q p_v. The separator predicate is: v is a candidate and neither of its at most two spine neighbors is a candidate. (Missing neighbors are always noncandidates.) This is an independent set in the spine. On any predetermined snapshot, all current U_v are independent uniform integers because the tape does not depend on them. In particular the probability of separation is at most p_v, and its load satisfies

    w(v) p_v <= R.                                          (1)

No conditional randomness of this kind is asserted given the prior displayed colors. The finite rational p_v are at most 1/4 and at least half the unrounded probability, since the latter is at least 1/(N+1) and Q>=4(N+1). In particular

    p_v >= R/[2(4R+w(v)+1)].                                 (2)

The use of an ordinary O(log(N+2))-bit uniform integer avoids real random numbers, approximate probability comparisons, and any bit packing.

### 2.2. Exact local update and repair

For a single physical update, form a deterministic set D0 consisting of the O(1) changed spine records of Section 1, including endpoints of every added/deleted spine edge, new spine vertices, and those whose leaf load changes; include removed spine identities in the corresponding old set. Enlarge by taking their old and new spine neighbors that exist on the relevant spine. Let D be the resulting surviving/current spine set. Both cardinalities are bounded by an absolute constant d0. They depend on the input geometry alone, not on random flags. Every changed candidate predicate is at a changed record, and every changed separator predicate is at such a record or one of its old/new neighbors. Therefore every current spine vertex outside D has unchanged status (candidate/selected) and unchanged incident spine edges, except possibly an edge to a vertex in D, whose endpoints are included as described.

A good separator is a current selected vertex outside D. It is an unchanged old separator. For each v in D, extend along each direction of its current spine until the first good separator (excluded) or the path end. Include v. Take the union of these contiguous repair segments, merging when they overlap or are adjacent. Color each selected vertex inside the union with 1, and each maximum intervening run with alternating 2,3 in a canonical orientation. Every outside neighboring vertex of such a segment, if any, is a good separator, so no orientation constraint is imposed by an old 2/3 boundary. Nothing elsewhere changes. No two selected vertices are adjacent, and every unchanged old spine edge not touched by the union remains proper. This works even if a long dense run contains no separator, or if several dirty selected vertices lie in the same segment.

Normalize actual leaf colors at the constant number of old/new spine identities in the changed/enlarged sets which were or are selected. For any surviving such identity enumerate its current leaf neighbors when necessary; for a deleted selected center enumerate the old ones before deletion. It is also harmless to enumerate old leaf lists of all old selected dirty centers before modification. All other retained center statuses are unchanged. When a formerly isolated interval becomes a leaf of a nonselected newly inserted center, no color change is needed; likewise old leaves of a removed nonselected center become isolates of already correct color 1. Changes between spine and leaf (and the at most constant number of exceptional two-vertex component changes) concern only O(1) further vertices and may be repaired explicitly. If a surviving separator only gains/loses one leaf, normalizing its incident leaves is covered by the same enumeration. This maintains every color convention above after each completed update. Intermediate writes within one update need not maintain a proper coloring at every individual write.

The sets of potentially enumerated centers are deterministic bounded-size sets. For any such center v surviving on the spine both before and after, its two loads differ by O(1). Since the probability of its old or new selected status is bounded by the correspondingly priced p_v, (1) shows

    E[(w_old+w_new+O(1)) * 1{selected before or after}] = O(R+1).

An identity present on just one side as a spine vertex has O(1) load on the other side if it remains live (a category transition), or zero if newly inserted/deleted. The same charge applies. Hence expected leaf enumeration and leaf/exceptional actual recolorings are O(R+1), even when a physical update changes arbitrarily many isolate/leaf incidences. We never assume the selected event independent of the coloring of its neighbors; only the deterministic supersets and the probability of eligibility are used.

### 2.3. Distance to the next good separator

Fix a tape, an update index, its current deterministic spine graph and D. Consider a segment of t consecutive spine vertices along one direction out of a dirty vertex, not including its starting vertex. If it exists, discard the at most d0 dirty vertices, leaving a set A of at least t-d0 candidates for GOOD separators. For each member of A, the separation predicate has probability at least (3/4)^2 p_v = 9 p_v/16, since the two neighbors' independent candidacy probabilities are <=1/4. Among the three residue classes of spine position modulo three, select one whose p_v sum on A is largest. Its tests depend on disjoint triples of U values and are independent. Thus

    P(no good separator in the segment)
       <= exp(-(3/16) sum_{v in A} p_v).

By (2), Cauchy--Schwarz, and disjointness of leaves, writing a=|A|,

    sum_{v in A} p_v >= R a^2/[2(4Ra+N)].

For t>=2d0 (enlarge the constant for t=0), this gives

    P(no good separator in t consecutive positions)
       <= exp(-c R t^2/(N+4Rt))

for an absolute c>0. If a path ends earlier, the extension is already shorter, so the same bound applies to the tail of the random extension length. For t<=N/R, the denominator is at most 5N, and the sum of these tails is O(1+sqrt(N/R)) by comparison with the Gaussian integral. For t>N/R it is at most 5Rt, and the sum is O(1) by a geometric comparison. There are only O(1) extension directions. The expected number of spine vertices in the entire union, including the dirty vertices, is consequently O(1+sqrt(N/R)). Together with the leaf ledger this is O(1+R+sqrt(N/R)) actual expected recourse. Taking R=ceil((N+1)^(1/3)) proves the claimed upper.

This argument is deliberately unconditional for a fixed update index. A history-dependent adversary can choose its update based on the separators, invalidating the deterministic triple set and price ledger. We do not claim a conditional-on-history bound, worst-case bound on each random run, or high-probability latency.

### 2.4. Explicit comparison-RAM implementation and unknown cap

The ordinary two endpoint search trees and spine pointer records in Section 2.3 of the preceding interval-forest packet already give the O(log(N+2)) physical update and changed-record identification without reporting mass incidences. For clarity: degree of [l,r) equals #{start<r}-#{end<=l}-1 (remove the last minus one if not yet inserted). An augmented start-key balanced BST stores maximum right endpoint, so it finds the first and last intersecting interval by canonical prefix subtrees and descent in O(log(N+2)). The same queries after excluding an identity enumerate t actual intersections in O((t+1)log(N+2)). Compute the old and new constant spine record candidates from the extremes, and query the degree-1/2 category crossings and their remaining neighbors. As in that index, no per-leaf degree metadata is bulk-updated. For a spine vertex store its leaf count, its one/two path neighbors, U_v, candidate/selected flags, and actual color field. Compute changed flags at the changed records and one-hop neighbors without reporting long leaves. Candidate probabilities are exact rational thresholds using ordinary count-sized integers. All comparisons can alternatively use an integer cross-multiplication of O(log N)-bit values (constant number of ordinary words).

The path segment visits are followed on actual pointers, merged and normalized in O(log(N+2)) work per visited vertex even if temporary dictionaries are used. Enumerate only the leaf lists charged in Section 2.2; each reported neighbor is tested for its category using the stored spine flag/endpoint counts, and each actual changed color written to its own record. Exceptional isolated/small-edge states are identified by the same bounded lists. The indices store O(N+1) ordinary words, plus temporary lists no larger than O(N+1); initialization costs O(N log(N+2)) by an ordinary sweep. Thus the same expectation gives O(N^(1/3) log(N+2)) work per update. This invokes only the public explicit endpoint data structure, not an implicit coloring or graph-edge scan.

If a fixed cap is not available, use population epochs with doubling/halving hysteresis, cap a constant-factor bound on the population throughout an epoch, and independently redraw marks/rebuild all actual colors at epoch resets. The epoch boundaries depend only on the oblivious tape. Such a rebuild costs O(N_current) colors and O(N_current log(N_current+2)) work, paid by the Omega(N_current) physical updates since the previous reset (using the usual sufficiently separated geometric thresholds; treat small populations separately). This gives the same amortized orders, not a worst fixed-index guarantee including rebuilds.

## 3. The lower: a fixed-tape sweep that doesn't know the colors

All parameters and interval cuts below are chosen before the coloring trajectory. Let q be a sufficiently large integer, M=16 ceil(q^2/16), and set L=q M. Create L permanent disjoint leaf intervals, in q consecutive groups of M. Index leaves j=0,...,L-1 and give them literal coordinates [4j+2,4j+3). For any pair of integer leaf indices 0<=a<b<=L, a center covering exactly leaves a,...,b-1 is the interval [4a,4b+1). Centers corresponding to adjacent disjoint consecutive subranges overlap just on a leaf-free contact [4b,4b+1). Whenever two adjacent centers are present, that contact witnesses their edge, and no point has depth three. A path of such adjacent centers has no other center-center edges. Distinct insertions use fresh identities, including reinsertions of the same coordinates.

Every phase starts and ends with only the L leaves. Its update tape is identical each time, made of the following fixed operations, deleting old centers before inserting replacements:

1. Insert the one center covering all L leaves, then delete it.
2. For every internal grid cut s in {M/16,2M/16,...,L-M/16}, in increasing order, insert the two centers corresponding to [0,s), [s,L) in leaf-index coordinates; then delete both. Thus each sweep state consists of adjacent centers covering the entire leaf bank, and there are exactly 16q-1 possible cuts. No color information is read.
3. Insert the q group centers, one covering each consecutive group, forming a spine path. For each interior group index i=1,...,q-2, and for each of its 15 internal grid cuts, perform this parity toggle: delete its old center; insert the two centers covering respectively the left and right parts of that group at the specified grid cut; then delete both and reinsert the original whole-group center as a fresh identity. The other q-1 centers stay live with their exact identity and geometry throughout this toggle. At the end delete all the q group centers.

Every primitive is a single ordinary interval insertion/deletion; the tape preserves depth at most two at all snapshots. The maximum number of live intervals is at most L+q+1. The number of updates in a complete phase is

    2 + 4(16q-1) + 2q + 6*15*(q-2) = O(q).

The phases can be repeated arbitrarily many times, independently of any policy.

### 3.1. Robust majority words and the color-blind sweep

At the start of a phase, choose for each group i one label c_i occurring on at least M/3 of its leaves. This is solely an analysis witness, NOT part of the update policy. If the total actual leaf recolorings during the phase are at least M/100, the target Omega(q^2) phase bound already holds. Otherwise each group retains some leaf of its initial color c_i at every snapshot, and any subrange having >=M/12 initial c_i leaves retains some such leaf, even inside a sweep or incomplete toggle.

The single center covering all leaves would be impossible if the word c_0,...,c_(q-1) contained all three labels: each remains present on a leaf it intersects. Thus in a phase with fewer than M/100 leaf recolorings, the word uses at most two labels.

If a group has >=M/3 initial leaves of its chosen label, there exists one of its 15 grid cuts with >=M/12 initial chosen-color leaves on EACH side. Indeed cumulative count starts at zero and rises by at most M/16 at a grid step. The first grid cut reaching M/12 has left count at most M/12+M/16, hence right count at least M/3-M/12-M/16 >= M/12; it is a strictly internal cut. Both subranges therefore retain that label throughout a low-leaf-recourse phase.

A word over two labels with at least two transitions contains an A...B...A subsequence with A != B, from three distinct group indices in that order. Split the middle B group at a grid cut with the preceding robust property. During step 2 the corresponding two sweep centers on its left and right both meet an A-colored robust group and a B-colored robust subrange. Both must therefore avoid A and B, yet the two centers meet each other. They cannot use the same remaining third color. This is a contradiction.

Consequently any coloring trajectory with fewer than M/100 leaf recolorings in this entire phase has an initial majority word containing at most a single transition. It has a contiguous run of at least q/2 consecutive group indices with the same robust label c. This conclusion requires neither learning that run nor choosing an update contingent on it.

### 3.2. The parity toggles pay on the long run

Fix that run and consider any of its middle half of indices (rounding away at most a constant number of indices). Each such i has at least q/8-O(1) other run groups to its left and to its right, before reaching its run ends, so i is an interior index of the whole path for sufficiently large q. Step 3 tests every internal grid cut of i. At least one such test splits i into two subranges each initially containing >=M/12 leaves of color c, as in Section 3.1.

At the snapshot before that test deletes i's old center, all the old run centers avoid c, and hence form a genuinely alternating path on the other two labels. At the snapshot after inserting both replacement centers, they too avoid c, and the run is now one longer path. Its two portions of old centers strictly to the left and strictly to the right of i have survived with all their original internal edges. The parity between the two exposed old neighbors was determined by two edges through the old center; after replacement it is determined by three edges through the two new centers. One old portion must reverse its two-color orientation. Therefore at least q/8-O(1) surviving old center identities change their displayed colors between these two snapshots. Those changes occur during that test's three physical updates, regardless of earlier preparation of colors, or of any relabeling during deletion of the old center. Restoring the original whole-group geometry after the test is not counted in this lower charge. No charge uses a deleted center's color or any new center's first assignment.

There are Omega(q) such indices in the middle half, and their chosen successful test windows are disjoint. They force Omega(q^2) actual center recolorings in the phase. If instead the phase ever reached the leaf threshold, it already forced M/100=Omega(q^2) actual leaf recolorings. The argument works on every trajectory, including a policy with full foreknowledge of the entire fixed tape, and does not assume that recomputation, leaf queries, or arbitrary other work consumes a recourse charge.

### 3.3. Repetition and universal interval extension

Each phase has O(q) updates and cost Omega(q^2) actual recolorings, with L+q+1=Theta(q^3) live identities. Generate the leaf bank once with L initial insertions, then repeat whole phases arbitrarily often; the initialization cost is negligible in the long-run amortized bound. For every large enough N select q of order N^(1/3) with L+q+1<=N. All updates are fixed integer-coordinate interval operations. The pathwise lower holds for every possible realized random color trajectory, on this same tape independent of the algorithm.

The argument also extends to k+1 simultaneously available labels with k-2 permanent universal intervals, chosen long enough to contain every construction interval. These contribute k-2 to depth and use distinct labels, leaving at most three available to all other intervals. At any low-leaf-recourse phase the robust majority labels remain present on nonuniversal leaves, and thus remain disjoint from the universal labels. The one-center and two-center sweep contradictions apply irrespective of changes in the free set. During a parity toggle, if the two-label set (excluding c) available on the nonuniversal chain changes between the initial and final snapshots, one of the original labels is absent and at least half the centers of either sufficiently long old portion have changed color. Otherwise the same parity reversal argument applies. Thus Omega((N-k)^(1/3)) recourse (for N sufficiently larger than k) is forced on a fixed tape with depth k and k+1 colors. No randomized upper in this larger-depth model is claimed. The depth-two lower even permits changing color names over time, provided there are at most three simultaneously: in a low-leaf phase the robust colors remain in use, and the same free-label-set reasoning applies.

## 4. Current primary prior art, meaning and evidence

The earlier public packet [sharp fully dynamic interval coloring palette threshold](../sharp-fully-dynamic-interval-coloring-palette-threshold/README.md), including its depth-two result, gave the adaptive sqrt(N) frontier and the exact fixed-depth minimum palette for subpolynomial adaptive amortized recourse. We explicitly reuse its elementary spine lemma, color convention and comparison search-tree index; none of those is newly claimed. The earlier threshold result did NOT establish an oblivious randomized exponent or a color-blind lower. Its adaptive group selection and bridge parity tests depend on the displayed colors.

* [Barba et al., Dynamic Graph Coloring, Algorithmica 81 (2019), Section 4.1/Lemma 6](https://link.springer.com/article/10.1007/s00453-018-0473-y), [author preprint](https://arxiv.org/abs/1708.09080): the n^(1/3) recourse lower for three-color forests is for EDGE updates. Its adversary builds a configuration by inspecting current color schemes. We credit its blocked-color idea. It neither gives the explicit fixed-tape depth-two interval insertion/deletion lower proved here nor the matching oblivious randomized upper of our model. We do not infer implications for its edge-update model.
* [Bosek et al., Recoloring Interval Graphs with Limited Recourse Budget, SWAT 2020](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SWAT.2020.17), Thm 2 and Thm 5, and [Bosek--Zych-Pawlewicz, ESA 2022](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2022.25): the unit-interval k+1 upper and insertion-only general-interval bounds are in distinct regimes. Our arbitrary-length lower intervals explicitly span many small leaves.
* [Solomon--Wein, Improved Dynamic Graph Coloring, ESA 2018](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2018.72), randomized extra-palette tradeoffs are for general graph edge updates and many colors; they do not supply a literal three-color matching exponent here.
* [Dynamic (Delta+1)-Coloring Against an Adaptive Adversary, arXiv:2610.26182](https://arxiv.org/abs/2610.26182) concerns maximum-degree palettes, not a fixed three-color palette for interval forests with unbounded maximum degree. Its bounded-recourse randomized result is not contradicted.

Direct current December 2026 targeted primary and repository searches for randomized/oblivious three-color interval recoloring, explicit recourse and fully dynamic general intervals found no later equal-scope theorem. The mathematical new components are the inverse-leaf-load independent random guard and square-mass tail, and the fixed two-block sweep coupled to repeated parity toggles. This is a complete new exponent and adversary-separation theorem in the stated combinatorial model, not an actual GPU/register-allocation benchmark, numerical performance claim, or general edge-update result. 

The exact fixture verifies physical interval operations and depth, constant affected-record geometry, literal local mark repair and color writes on actual update tapes, finite rational eligibility/price and disjoint-triple probability inequalities, simultaneous two-side grid witnesses, all small majority-word obstructions, and parity changes of surviving old center identities. These are finite reproducibility controls supporting the proofs, not a substitute for them.


### Release verification

Conservative significance assessment: **9/10**. Complete sharp randomized oblivious recourse exponent for arbitrary depth-two intervals, and strict polynomial separation from the previously proved adaptive frontier. The fixed-tape lower is even valid offline. Does not close intermediate palettes at higher depth or measure GPU performance.

Original source manifest SHA-256: `8aa139e9dbb7863a9f842b1e67d650e123df2e0063a3f3bd50b14715bb4c4768`. The original source and any earlier sibling remain unchanged. The proof and current primary comparators were checked, and a fresh default-Python replay produced byte-identical evidence. The verifier, evidence and replay script are literal frozen source bytes. This note is editorial; exact finite controls supplement rather than replace the proof.
