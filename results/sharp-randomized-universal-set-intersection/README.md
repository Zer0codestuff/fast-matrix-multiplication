# Randomization does not remove the universal logarithmic barrier for comparison set intersection

Candidate theorem, 29 December 2026. Pure unsorted two-list comparison algorithm; no hashing, word packing, communication, cryptography, actual user data, or hardware performance claim.

## 1. Models, statement, and primary prior art

An input consists of two lists A,B of N named positions each, with arbitrary repeated keys in a totally ordered universe permitting 2N distinct values. The only operation on key values is ternary comparison, within either list or across lists. The output is any equal cross-list pair, or a correct declaration that none exists. Every algorithm, even one tailored to a profile, must be correct on every input. Randomized exact algorithms have independent private randomness; cost is expected number of comparisons, with finite expectation on all inputs. Non-comparison processing is unrestricted.

The unordered profile P specifies the multiset of pairs of multiplicities (a_x,b_x) across all distinct values x. The ordered profile specifies their sequence in increasing value order, but not the input position permutation. These are precisely the color-preserving equality graph and order graph, respectively, in ESA 2026. For X either profile type let
```
U(R,X) = max over inputs with profile X of E[comparisons of R],
Opt(X) = inf over correct randomized R' of U(R',X).
```
The fixed algorithm R receives the lists (and N), not the profile. A comparator R' in the profile-specific infimum may be tailored to the profile, but its correctness is not promised-input correctness.

**Theorem.** For both unordered and ordered profiles, the infimum over correct randomized comparison algorithms of sup_X U(R,X)/Opt(X) is Theta(log(2+N)). In particular, even a computationally unbounded Las Vegas algorithm cannot have a constant, or sublogarithmic, universal competitive ratio. This remains true for a family with B consisting entirely of distinct keys and exactly one shared key, each profile admitting an O(N)-comparison deterministic algorithm. One profile-independent randomized algorithm achieves O(log(2+N)) simultaneously for *all* two-list multiplicity profiles in both models. Its upper guarantee also holds for arbitrary two unequal positive lengths, with log of their combined length; the lower already holds for equal lengths.

Direct prior: van der Hoog, Rotenberg and Rutschmann, ESA 2026, [paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.101/LIPIcs.ESA.2026.101.html), [arXiv 2511.02954](https://arxiv.org/abs/2511.02954), §2 assumes deterministic algorithms and notes qualitatively different behavior with randomization. Appendix C, Lemmas 20–22, establishes the deterministic Theta(log N) universal and ordered ratios. In particular we use and explicitly credit the exact distinct-size A-class family and its tailored median-tail-sort-scan algorithm from Lemma 22, and the sample-doubling sorting idea from Lemma 20. Their comparison-answer adaptive adversary does not establish a randomized lower against fixed inputs, and their deterministic upper analysis does not compare to the randomized profile oracle. Our new lower uses a single oblivious planted-boundary distribution, an anchored comparison-forest entropy budget, and a first-hit calculation for adaptively sampled internal vertices. Our upper uses the first-touch distribution of a randomized comparison oracle. Searches of current arXiv/2025–26 and the unsorted comparison universal setting found no equal-scope randomized theorem. Sorted-list intersection, query data structures, and communication models are different and not addressed here.

## 2. Upper bound against the randomized oracle, all profiles

Fix an arbitrary profile X with a nonempty intersection. Choose a correct comparator R' with U(R',X)<=2 Opt(X); if needed use a value arbitrarily close to the infimum. Take any representative input of X, and independently uniformly permute the positions of its two lists. (An ordered profile is preserved as well as an unordered one.)

Consider the run of R' truncated at T=ceil(8 Opt(X)) comparisons. By Markov it obtains an equal cross-list pair with probability at least 3/4. It has touched at most 2T distinct positions in either list. Conditional on the original list contents and previous first touches, the next fresh position named by the algorithm in each list has a uniformly random unused underlying occurrence: an unexposed uniform position permutation remains uniform on the unexposed labels, independent across the two lists. In particular this remains valid if the fresh label selection is adapted to previous comparison results, auxiliary computation, and random coins. One can equivalently give the algorithm the next occurrence from an independently drawn random permutation of each list on every first touch (including two fresh labels in one comparison, exposed in a fixed order). This equivalence is a coupling of abstract random *input permutations* only.

If a cross-list equality is detected within T comparisons, both occurrences lie in the prefix of length min(N,2T) of their respective permutation. Thus independent uniform samples of that size from both lists contain a cross-list equal pair with probability >=3/4, regardless of relative order of the key values. In fact the probability of such a sampled match depends only on the two-list multiplicities and not on the ordering of distinct keys. This conclusion therefore holds for every representative of the profile.

The profile-independent algorithm repeatedly samples r occurrences from each list independently and uniformly without replacement, for r=1,2,4,... (cap at N), sorts the color-labeled union of the samples, and checks its equal runs for at least one key of each color. A cross-color equal run yields an actual witness, verified directly if needed. If r=N and no pair is found it declares no intersection. All trials use fresh independent randomness. Sorting and scanning cost O(r log(2+r)) comparisons. For r>=min(N,2T), every trial succeeds with probability at least 3/4 on the chosen nonempty profile, by monotonicity of the match event under extension of uniform permutation prefixes. The cost before the first such scale is O(T log(2+N)). Later scales double the work at most a constant times 2 per exponent (or bound every trial by O(r log(2+N))); survival probability decreases by at least 1/4 per scale. The expected total is O(Opt(X) log(2+N)); if the capped full sample is reached sooner its deterministic cost meets the same bound.

For an empty-intersection profile, every position of both lists must be touched before a correct no-answer in the comparison model: changing any otherwise untouched value to a value of the opposite nonempty list leaves all comparison outcomes identical but changes the answer. Thus Opt(X)>=N. The algorithm's total cost is O(N log(2+N)) and the ratio is again O(log(2+N)). For unequal positive lengths n,m, sample min(r,n) and min(r,m) and cap at max(n,m); the no-answer lower is (n+m)/2. This proves the simultaneous upper.

## 3. Fixed hard profiles, tailored algorithms and a planted distribution

For all sufficiently large N let k=floor(N^(1/3)). There are k candidate values a_1,...,a_k in A of multiplicities 1,2,...,k, and one dominant private value a_0 of multiplicity N-k(k+1)/2>N/2. For each profile i, the list B consists of N distinct values, exactly one of which equals a_i. Every other B value is private. These are the unordered profiles of ESA 2026 Appendix C Lemma 22. The tailored algorithm from that lemma obtains the dominant value by worst-case linear median selection, filters it from A, sorts the remaining O(N^(2/3)) entries, and finds the only tail class of size i. It scans B against a representative of that class. It verifies a witness if found and, if its assumptions fail or none is found, falls back to sorting both lists; so it is correct on *all* inputs. On each specified profile it always finds the intersection in O(N+N^(2/3) log N)=O(N) comparisons. The same algorithm is available for any more restrictive ordered profile with that unordered profile.

The new distribution fixes A with a_0<a_1<...<a_k and any permutation of its entries. Even revealing to the lower-bound algorithm the complete relative A ordering and multiplicities for free is allowed. Partition N distinct strict B values into k rank blocks, of sizes b_j in {floor(N/k),ceil(N/k)} summing to N. Place all values of block j strictly between a_{j-1} and a_j, thus the top value beta_j of block j is directly adjacent in distinct-key order to a_j. Uniformly permute the N B values among its named positions. Choose J uniformly from {1,...,k}, independently of the permutation and algorithm randomness, and replace beta_J by a_J. This is a fixed distribution over valid inputs, not an adaptive adversary.

In particular it preserves the strict surrogate comparison outcomes on all pairs except a cross-list comparison of the B label carrying beta_J to any A label carrying a_J, which now returns equality. Among B all comparisons are unchanged and keys remain distinct. All comparisons within A retain their actual fixed outcomes including repeated-key equalities. Because the strict surrogate has no cross-match, a correct algorithm cannot claim a cross-match without a direct equality. Run the algorithm with the same coins on the strict surrogate for at most T comparisons. A successful planted execution within T necessarily corresponds to a direct comparison of that boundary label to the corresponding A candidate anchor in this same strict run. Hence it suffices to upper-bound that probability.

For each i, the order profile of the planted input is fixed across all input permutations: the relative block ordering, multiplicities and single shared value are all fixed. The following lower applies to the worst expectation within at least one of these *ordered* profiles as well as the unordered ones.

## 4. Anchored comparison-forest entropy budget

In a strict run define an internal comparison as either (i) comparing two distinct B labels whose surrogate ranks belong to the same block j, or (ii) comparing a B label in block j to any A label of value a_j. In either case count the incident B labels. Let V_j be the number of distinct B labels incident to such comparisons in block j, and V=sum_j V_j.

**Lemma.** For any T-comparison truncated algorithm on the strict distribution,
```
E V <= C T/log(2+k)
```
with absolute C. The algorithm's fixed coins or profile-independent revealed A information do not affect the bound.

For fixed coins every strict transcript has length at most T, and has at most two branches at each comparison involving distinct B labels or a B-A pair, because its outcomes are strictly ordered. Comparisons among A labels have predetermined answers (including equals), and a repeated comparison of the same B label with itself gives a fixed response and is never internal. Thus there are at most 2^T strict transcripts. For each transcript the list of compared endpoint labels is fixed; collapse all A labels of a_j to a single anchor j. Ignore A_0 and all A-A comparisons.

The internal-edge graph has vertices consisting of B labels and the k possible anchors, and each component containing an internal edge lies in a single block with at most one anchor. An unanchored nontrivial component with v B vertices has a spanning tree with v-1>=v/2 edges. An anchored component with v B vertices has a spanning tree with v edges. Consequently V>=2a implies that some subset of a compared edges (after collapsing anchors) is an acyclic forest of distinct edges each satisfying its required block constraint, with at most one anchor per component. It suffices to union bound over the at most 2^T subsets of each transcript.

Reveal the B ranks of a *fixed* such forest under a uniformly random B permutation. Start anchored components at their known anchor, unanchored components at an arbitrary B root. Reveal fresh B labels in parent-before-child order. Every edge imposes one constraint on a new B label: it must be in the parent's block, or the prescribed anchor block. A root of an unanchored component has no constraint. With a<=N/4, at most 2a B labels are revealed, and each constrained reveal has conditional probability at most max_j b_j/(N-2a)>=0 and <=4/k. Therefore, for a<=floor(N/4),
```
Pr[V>=2a] <= min(1, 2^(2T) (4/k)^a).
```
No independence of forest constraints or transcripts is used. The result integrates over independent random coins.

For completeness summing this bound gives the claimed expectation without an additive term that could matter at very small T. For bounded k use V<=2T. Otherwise put L=log2(k/4)>0, and let T>=1 (T=0 trivial). If T>=NL/64 then V<=N suffices. For smaller T, the geometric tail after a>=ceil(4T/L) is summable, within the valid a<=N/4 range for sufficiently large N. The additional tail above N/2 is bounded by N times the value at a=floor(N/4), which is exponentially small. If T>=L/8, the resulting additive constant is O(T/L); if 1<=T<L/8, V<=2T<N/2 and the whole sum starting at a=1 is O(2^(-3L/4))=O(T/L). Finite small N is covered by increasing the universal constant. This gives EV=O(T/log(2+k)).

## 5. Adaptive boundary hazard and completed lower

Fix the membership of all B labels in the k blocks, the strict ordering inside every other block, and algorithm coins. All comparisons of a B label in block j to a different block or to an A key outside block j have answers predetermined from the revealed membership, regardless of its position inside block j; comparisons to a_j are strictly below on the strict surrogate and are counted internal. The only possible information about relative order within block j is through comparisons that count both incident labels as internal vertices.

Consequently, when a new label becomes an internal vertex in block j, its hidden strict rank among the b_j ranks in the block is uniform among the unused ranks conditional on the complete rank assignment to earlier such internal vertices. Its adaptive selection can depend on previous comparisons, but those reveal nothing about ranks of unused labels within j. For a comparison of two new labels, order their exposures by identifier; the second is uniform among the remaining ranks since both endpoints were chosen before either rank exposure. This argument may equivalently pre-sample a uniform random permutation of block j's ranks and consume the next fresh one at each internal-vertex exposure, independently of exterior randomness. No conditioning on a successful equality transcript is done.

Let H_j denote the event that the unique top-rank label beta_j is ever an internal vertex by the budget T. Until the first hit the next new exposed label has conditional probability 1/(b_j-t+1) of being beta_j at exposure number t. Up to floor(b_j/2) exposures this is <=2/b_j. Summing the probability of a first hit at each such step gives at most 2 E[V_j]/b_j. A later hit requires at least floor(b_j/2)+1 exposures, of probability at most 2 E[V_j]/b_j by Markov. This proves
```
Pr[H_j] <= 4 E[V_j]/b_j
```
including b_j=1 (the statement is then trivial). It holds after averaging all the conditioning. The step events are counted only when an exposure actually occurs; no independence between stopping rules and ranks is assumed.

By §3 a successful planted execution by T implies H_J in the strict run. J is independent of every strict-run comparison and coin. Since b_j>=N/(2k), the entropy budget yields
```
Pr[success by T]
 <= (1/k) sum_j Pr[H_j]
 <= (8/N) E V
 <= C' T/(N log(2+k)).
```
This bound holds for every truncated comparison algorithm, with no computational limitation or worst-case arrangement assumed. The profile distribution was fixed before all comparison choices.

Let R now be any randomized correct algorithm. If each of the k planted ordered profiles had worst expected cost <=M, truncating R at max(1,ceil(8M)) comparisons would detect a cross equality on this distribution with probability at least 7/8 by Markov. The bound just proved forces M=Omega(N log(2+k))=Omega(N log(2+N)). Therefore at least one profile has worst expected cost this large. Its profile-specific correct tailored algorithm uses O(N) comparisons. It follows that sup_X U(R,X)/Opt(X)=Omega(log(2+N)), for either type of profile. Combined with §2 this proves the sharp randomized competitive ratio. The construction also shows why the old adaptive comparison-answer argument is not needed for randomization.

## 6. Reproduction

A standalone Python standard-library fixture checks literal equality preservation on planted strict orders and their physical A/B comparisons, anchored forest probabilities on finite permutations, adaptive internal exposure hazards exactly by finite rank-allocation recursion, and actual profile-free random sample sorting plus profile-tailored comparison control. It is an exact finite verification, not a proof replacement and not a performance benchmark. Run `bash reproduce.sh` for the deterministic evidence. No external input, model data, or held research is used.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 14,465,500 exact controls/counters; these finite checks supplement the proof. The sharp universal ratio is against randomized, profile-tailored Las Vegas comparison-only algorithms; no hashing or integer key arithmetic.
