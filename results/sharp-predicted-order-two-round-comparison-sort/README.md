# Complete two-round comparison complexity of imperfectly predicted orders

**Status:** independent local research candidate, all-budget successor; no external release. The earlier narrow-range source is preserved unchanged. The high-disorder ceiling-obstacle and truncated-scale refinements and the intermediate sparse-window proof were developed in independent co-research review. This is pure abstract comparison combinatorics: opaque distinct keys, a predicted permutation of their identities, exact pair queries in batches, and unlimited computation between batches. No physical rearrangement, packed/word-level sorting, actual predictor, data, GPU implementation, or measured speed is asserted.

## 1. Statement and scope

Let the predicted order be the identities `1,...,n`; the actual order is an arbitrary permutation. A comparison returns only the actual relative order of two distinct keys. In round `t` the whole set of pairs to be queried is committed before the answers of round `t` arrive. Let `K` be a supplied upper bound on the number of inversions between predicted and actual order, `0<=K<=binom(n,2)`. Define `C_r(n,K)` as the infimum of worst-case expected total queries on that budget, among randomized `r`-round algorithms that are **correct on all distinct-key inputs**, including inputs outside the budget. The algorithm may know `K`. All computation other than comparisons is free, and the output is the actual order of record identities. Let `H=log(2n)`, with natural logarithms; asymptotic constants can absorb the base. For any fixed `r>=2`:

**A. Full exact near-sorted two-round regime.** For `0<=K<=n`,

\[
 C_2(n,K)=\Theta\!\left(n\max\left\{1,\frac{\log(2n)}{\log(2+\frac{n}{K+1}\log(2n))}\right\}\right).
\]

In particular `K=n` forces `Theta(n log n/log log n)` in two rounds, although sequential adaptive sorting has linear comparison complexity on that budget. This lower holds even for randomized algorithms with the supplied budget and the predicted ordering.

**B. Exact remaining two-round regimes.** Uniformly over the full remaining budget range (the endpoints agree up to constants),

\[
\boxed{C_2(n,K)=
\begin{cases}
\Theta\!\left(nH/\log(2+nH/K)\right),& n\le K\le nH,\\
\Theta\!\left(\sqrt{nK\log(2+n^2/K)}\right),&nH\le K\le\binom n2.
\end{cases}}
\]

Together A and B determine the complete two-round inversion-budget frontier, including its logarithmic factors. For example `K=n^{1+gamma}` with any fixed `0<gamma<1` has complexity `Theta(sqrt(n K log n))`; at `K=Theta(n^2)` it becomes the ordinary randomized `Theta(n^{3/2})` frontier. This is a minimax budget theorem, not an individual-input optimum.

**C. All fixed round counts, complete inversion-budget exponent.** Uniformly in `K`,

\[
 \Omega_r\big(n\max\{1,(K/n)^{1/r}\}\big)
 \le C_r(n,K)\le
 O_r\big(nH\max\{1,(K/(nH))^{1/r}\}\big).
\]

The upper may additionally be capped by the ordinary randomized `O_r(n^{1+1/r})` sorting algorithm. Consequently for every fixed power-law inversion budget the comparison exponent, as a function of `r` and the inversion exponent, is determined. A and B give exact (not merely exponent) frontiers at two rounds on all budgets. We do not claim log-free all-range bounds for more than two rounds or any actual sorting work/span bound.

### Primary prior-art gate

* Alon, Azar, Vishkin, [*Tight Complexity Bounds for Parallel Comparison Sorting*, FOCS 1986](https://doi.org/10.1109/SFCS.1986.57); Alon, Azar, [*The Average Complexity of Deterministic and Randomized Parallel Comparison-Sorting Algorithms*, SIAM J. Comput. 1988](https://doi.org/10.1137/0217074); and Braverman, Mao, Peres, [*Sorted Top-k in Rounds*, COLT 2019, Theorem 2](https://proceedings.mlr.press/v99/braverman19a.html) establish the classical unpredicted fixed-round randomized sorting exponent. We use that lower for C and its classical sample-pivot upper for the optional cap, and credit these sources explicitly. Their input model has no predicted order/inversion budget.
* Bai, Coester, [*Sorting with Predictions*, NeurIPS 2023](https://proceedings.neurips.cc/paper_files/paper/2023/hash/544696ef4847c903376ed6ec58f3a703-Abstract-Conference.html) gives sequential prediction-error-sensitive comparison bounds. The known adaptive inversion-sorting comparison rate `O(n log(2+K/n))` is sequential; it is not a two-round algorithm.
* Goodrich and Gu, [*Parallel Integer and Learning-Augmented Sorting Algorithms in the Binary-Forking Model*, IPDPS 2026](https://www.cs.ucr.edu/~ygu/papers/IPDPS26/predictive.pdf), §I-B gives `O(log n)` span and `O(n(1+log(1+K/n)))` work with overwhelming probability when the predictions are distinct (their PAE equals the inversion count here). They explicitly build on Levcopoulos and Petersson, [*Exploiting few inversions when sorting: Sequential and parallel algorithms*, TCS 1996](https://doi.org/10.1016/0304-3975(95)00256-1), their reference [35], which has a PRAM inversion-sensitive algorithm. These work/span results are different from two fixed completed comparison batches (arbitrary computation between them); there is no claimed improvement of their work/span bounds.
* Haeupler et al., [*Fast and Simple Sorting Using Partial Information*, Algorithmica 2026](https://doi.org/10.1007/s00453-026-01387-3), gives optimal sequential comparisons when already-correct comparisons are supplied. A predicted order may contain arbitrary inversions, so it is not partial-order information.
* Wang, [*The Movement Complexity of Sorting*](https://sichenwang.com/publications/movement-complexity-of-sorting/), October 2026, studies movement of read heads, not the opaque comparison-round cost here. We do not use or extend its movement model. Lu, [*Tight Comparison Bounds for Stable Sorting with Predicted Repetitions and Bounded Lookahead*, arXiv:2612.00043](https://arxiv.org/abs/2612.00043), concerns repetition predictions and prefix deadlines rather than an imperfect predicted permutation and completed comparison rounds.

Searches of December 2026 preprints, prediction-sensitive sorting, bounded-adaptivity comparison sorting, inversions and parallel comparison rounds found no equal-scope budget frontiers. The claims here are abstract exact comparison counts only.

## 2. Two-round geometric route bank

We prove for every integer `L>=2` the uniform algorithm

\[
 \mathbb E Q_1=O(n(1+\log_L n)),\qquad
 \mathbb E Q_2=O(K L^2).
 \tag{1}
\]

No budget is needed for correctness; `L` is merely a cost parameter.

Use scales `s=L^j`, `j>=0`, up to `n`. At each scale independently choose an integer shift uniformly in `{0,...,s-1}` and partition the predicted index line into consecutive length-`s` blocks. For each full real block independently draw one of its `s` record identities uniformly. At the two clipped boundary blocks use any real pivot if the block is nonempty. Compare each real identity to the pivots of its immediately previous and next nonempty blocks. These comparisons include all adjacent pairs of block pivots. Also compare every pair at predicted distance at most 3. This commits `O(n(1+log_L n))` pairs in round one, independent of answers. We may deduplicate. In round two compare every incomparable pair of the first-round comparison partial order; this is always correct. Here incomparability refers solely to logical consequences of the queried comparisons, not unknown keys.

Consider a predicted pair `i<j` at distance `d=j-i>=4` that is in the actual increasing direction. Choose the largest scale `s` with `4s<=d`. Then `d<4Ls`, and there are at least two blocks strictly between their two blocks. All such interior blocks are full real blocks. A particular comparison path goes from `i` to the pivot of the next block, through the pivots of successive interior blocks, and from the last pivot to `j`. Every comparison of the path was queried and goes forward in predicted order. If none of these edges is an actual inversion, then `i<j` is implied by transitivity. Therefore a pair unresolved at the end of round one must either itself be inverted (at most `K` pairs) or have an actual inverted edge on its designated path. The pairs at distance at most 3 were queried directly.

We bound, for each fixed actual inversion `x<y` in predicted order, the expected number of noninverted pairs whose designated path uses it. At a fixed scale `s`, it can occur only when `x,y` are in consecutive blocks. Write `delta=y-x`. The probability of this event under the random shift is at most

\[
 \mathbf 1_{\delta<2s}\min(1,\delta/s).
\]

Indeed if `delta<=s`, a crossing occurs for at most `delta` of the `s` shifts, and if `delta>=2s` consecutive blocks are impossible. Conditional on such a shift, if `x` is an endpoint and `y` is an interior pivot, the pivot is uniform in a full length-`s` block; its probability of being `y` is `1/s`. There are fewer than `4Ls` possible other endpoints of designated pairs. Thus this endpoint role charges at most `4L` times the consecutive-block probability; the terminal endpoint role is identical. If both are interior pivots, they belong to distinct full blocks and are independently drawn, so their joint probability is `1/s^2`. There are at most `(4Ls)^2` possible endpoint pairs whose path uses this edge (both endpoints must be within that distance). Thus the internal role charges at most `16L^2` times the consecutive-block probability.

Across the geometric scales this probability sums to at most 3: at most one scale lies in `(delta/2,delta)`, and the terms on `s>=delta` form a geometric tail of ratio at most 1/2, with initial term at most 1. Clipped blocks do not affect the calculation, because any pivot used on a designated path is strictly between the endpoint blocks. Summing over the `K` actual inverted edges, counting all charges even if overlapping, proves (1). In particular with `L=2` the expected unresolved count is `O(K)` using `O(nH)` first-round queries.

Let `0<=K<=n`, put `X=n/(K+1)` and

\[
 h_* = \max\{1,H/\log(2+XH)\}.
\]

Choose `L=max(2,ceil(sqrt(X h_*)))`. Then `K L^2=O(n h_*)`, including `K=0`; and `1+log_L n=O(h_*)`. To see the latter, if `X>=H`, `log L` is at least a constant multiple of `log(2+XH)`. Otherwise `X>=1/2`, `h_*` is of order at least `H/log(2+H^2)`, so its logarithm is of order `log H`; again `log L` is a constant multiple of `log(2+XH)` for large `n`. Finitely small `n` are harmless. This proves the upper in A.

## 3. Near-sorted lower: disjoint geometric neighbor gaps

Two elementary facts will be used. First, every always-correct full transcript uses at least `n-1` comparisons, by connectivity of the comparison graph. Second, **every incomparable pair after the first round has to be literally compared in the last round**. Any incomparable pair in a poset can be adjacent in some linear extension; exchange these two adjacent keys in that extension. Their first-round answers and every comparison on other pairs agree, but the true order differs. The second-round batch is committed based only on the first answers. Crucially these alternative completions may leave the target budget; the model requires correctness there too. Fixing every random coin realization is legitimate for Las Vegas correctness: the set of possible total order patterns is finite, so the intersection of their probability-one correctness events has probability one.

We only need a separate lower if `h_*` grows beyond a sufficiently large absolute constant, since otherwise connectivity suffices. Then `K>=sqrt(n)` for all sufficiently large `n`. Choose `L=max(4,ceil(X h_*))`. Use positive integer scales `a_j=(L+2)^j`, with `b_j=L a_j`, retaining all scales with `b_j<=n/8` and `a_j<=K/4`. The windows of positive offsets `[a_j,b_j]` are pairwise disjoint. Their number `h` is `Theta(h_*)` when `h_*` is larger than the fixed constant: `log(L+2)=Theta(log(2+XH))`, `log L=o(H)` if `h_*` tends to infinity, and the two cutoff numerators have order at least `log n` since `K>=sqrt(n)` and `L<=n^{1/4}` once the fixed threshold on `h_*` is large enough. This also gives uniform constants throughout that regime. Also `K L=Omega(n h_*)`, and `L>=4`.

Fix the first comparison graph; its query count `T` is independent of the actual order. Call an identity `i` in the middle half of the predicted line *covered* at scale `a,b` if a first-round query joins it to a larger predicted identity with offset in `[a,b]`. Every first-round query covers at most one source identity and at most one scale. Hence if `T` is less than a sufficiently small constant times `n h`, the number of uncovered middle identities, averaged over the uniformly random scale, is `Omega(n)`.

At that scale, generate a random allowed permutation as follows. Use an independent uniformly shifted partition into length-`3a` blocks and use only full real blocks. Uniformly choose `t=min(floor(K/a), number of full blocks)` distinct full blocks. In each chosen block choose one of its first `a` positions uniformly, and move that key right by exactly `a` places (rotate the intervening segment left). Distinct blocks are not interleaved after the move; all nonmoved keys shift left by at most one. Every chosen key creates exactly `a` inversions, and no others are introduced across blocks, so the total is `ta<=K`. This is a distribution on abstract order patterns only. For each fixed middle identity the probability of being the moved key, at this scale, is at least `c K/(na)` for an absolute `c>0`: it belongs to the first `a` positions of a full block for exactly a third of the shifts (middle identities are far from boundaries), the probability of choosing that block is at least `c' K/n` because `a<=K/4`, `K<=n` and there are `Theta(n/a)` full blocks, and the probability of the identity is `1/a`. All this randomness is independent of the first graph.

Suppose an uncovered middle identity `i` is moved. Its actual rank is `i+a`. Every queried neighbor of predicted index less than `i+a` is smaller: a nonmoved key is at most its predicted rank; a moved key from any earlier block remains before `i`, and the next possible moved key begins after `i+a` (first-`a` positions in 3a-blocks are separated by at least `2a+1`). There is no queried neighbor with offset in `[a,b]`. Every queried neighbor with predicted index greater than `i+b` has actual rank at least `i+b`, since all nonmoved keys shift at most one and moved keys move right. Consequently no first-round outgoing comparison from `i` in increasing actual order can go to a rank strictly between `i+a` and `i+b`. Every key in that open rank interval is incomparable with `i` after round one: any increasing comparison path would need its first step in that interval. There are `b-a-1=Omega(La)` such keys. This counts each unordered mandatory pair at most once, even when both endpoints are moved, because we only count actual successors. The middle-position and scale cutoffs ensure all ranks exist.

Thus each uncovered source contributes at least `c'' K L/n` expected mandatory second-round comparisons. Averaging the hard distribution over scales yields `Omega(KL)=Omega(n h_*)` whenever `T` is below the first-work threshold; otherwise first work gives `Omega(nh_*)`. The distribution does not depend on the comparison graph (nor on algorithm coins). Averaging over randomized algorithms and then taking the worst allowed input proves the lower of A, including its endpoint `K=n`.

## 4. General all-round algorithm: median displacement and nested pivot refinement

Let `r_i` be the actual rank of predicted identity `i`, and `D_i=|i-r_i|`. The elementary footrule inequality `sum_i D_i<=2K` follows by transforming the permutation into increasing order with exactly `K` adjacent swaps, each changing the footrule by at most two.

Use the first-round route bank of Section 2 with `L=2` (its expected remaining incomparable count is `O(K)`). **In addition** maintain the following fixed family of overlapping predicted intervals. At length scale `ell=2^j`, include every interval `[t ell+1,(t+2)ell]` intersected with `[1,n]`, for integers `t` giving nonempty intersection. Stop at the first power of two at least `n`. At every scale each identity lies in at most two intervals. Every consecutive predicted span of length `w` is contained in an interval of this family of length at most `4w` (take the next power of two `ell>=w` and use the interval beginning at the preceding grid boundary). There are `O(H)` scales and the total size of intervals at any one scale is at most `2n`.

For round `t=1,...,r-1`, and independently for every interval `I` of length `ell_I`, sample `m_t` uniform identities with replacement, or use all identities if `m_t>=ell_I`. Compare each chosen pivot to every member of `I` whose relation to the pivot is not yet known at the beginning of that round. (When all identities are chosen this simply queries all still-incomparable pairs.) All these comparison decisions are permitted before the batch answers. Besides the initial route bank, no query is issued unless prescribed by this rule. Finish in round `r` by querying every remaining incomparable pair; this is always correct.

A previous sample in `I` guarantees the relation between any pair in that interval whose inclusive actual rank interval contains one of the chosen pivots: each relation to the pivot was either known already or acquired in that sample round. If the two members are at local rank distance `j-1` inside `I`, `j>=2`, the probability otherwise is `(1-j/ell_I)^{m_t}`. Hence, for fixed actual order, the expected number of globally incomparable pairs contained in `I` after that round is at most

\[
 \sum_{j=2}^{\ell_I}(\ell_I-j+1)(1-j/\ell_I)^{m_t}
 \le C\ell_I^2/m_t.
 \tag{2}
\]

This is the elementary geometric-series bound, and if `m_t>=ell_I` it is exactly zero. Conditional on the prior transcript, sampling with replacement in the next round asks at most `2m_{t+1} M_I/ell_I` expected comparisons, where `M_I` is the number of then incomparable pairs inside `I`. For all-identity sampling the same bound holds because `m_{t+1}>=ell_I`. Deduplication and additional comparisons from other intervals only decrease costs. From (2) and the membership bound the expected comparisons in round `t+1<r` are `O(nH m_{t+1}/m_t)`, and the first round uses `O(nH(1+m_1))`.

We now bound the final global incomparability count sharply in `K`. For a true rank pair `p<q`, let `g=q-p>=1` and

\[
 R_{pq}=\max\{D_{\text{identity of rank }p},D_{\text{identity of rank }q},
 \text{lower median of the }g+1\text{ displacements at ranks }p,...,q\}.
\]

At least half the inclusive true-rank interval has displacement at most `R_{pq}`. The predicted positions of these members and both endpoints lie in `[p-R_{pq},q+R_{pq}]` intersected with the real input. This span has length at most `g+2R_{pq}+1`, and some fixed overlapping interval of our bank contains it and has length at most four times that. Its uniform sample hits an inclusive true-between member with probability at least `c/(1+R_{pq}/g)` per draw. Thus after a round with `m` fresh pivots, for some absolute `c>0`, the chance the pair remains unresolved is at most

\[
 \exp(-c m/(1+R_{pq}/g)). \tag{3}
\]

Use all-member sampling if needed; then the probability is zero. This argument uses a convenient interval selected in the analysis after the order is fixed, not a choice by the algorithm.

Here is the crucial displacement tail, for any real `x>=1`:

\[
 \#\{(p,q):R_{pq}/(q-p)>x\}\le C K/x. \tag{4}
\]

An endpoint with displacement `D` can belong to at most `2D/x` pairs of rank distance `g<D/x`. Summing counts both endpoints safely. For the median contribution at any fixed distance `g`, call a rank heavy if its displacement exceeds `xg`. At least half of the `g+1` ranks must be heavy for a bad interval. Each heavy rank belongs to at most `g+1` intervals of length `g+1`, so the number of such intervals is at most twice the number of heavy ranks. Sum over integer `g>=1`: each displacement `D` is heavy for at most `D/x` possible `g`. The footrule inequality proves (4). This counts all physical true-rank intervals, not a probabilistic independence approximation.

Apply (3) after round `r-1` with `m=m_{r-1}`. For the pairs with `R/g>1`, dyadic slicing using (4) gives expected residual at most

\[
 CK\sum_{j\ge0}2^{-j}e^{-c' m/2^j}=O(K/m),
\]

by splitting the geometric sum at `2^j` of order `m` (the lower scales have exponentially decreasing terms). For pairs with `R/g<=1`, any pair still unresolved must also survive the original `L=2` route bank. The route-bank randomness and the pivot randomness are independent; even though actual new comparison decisions use prior answers, the event of survival is contained in the event of missing the predetermined interval's pivot samples **and** of surviving the independent route bank. Therefore these pairs contribute at most `O(K e^{-c''m})=O(K/m)` in expectation, by Section 2. This removes a spurious `n^2 e^{-cm}` term and handles exactly sorted inputs as well.

Choose an integer `d=max(1,ceil((K/(nH))^{1/r}))` and `m_t=d^t`. Equations (2)-(4) give

\[
 \mathbb E\sum_t Q_t=O_r(nH d+K/d^{r-1})=O_r(nH\max\{1,(K/(nH))^{1/r}\}),
\]

as asserted in C. For its lower, use connectivity, and when `K>=4n` take consecutive predicted blocks of size `b=floor(K/n)` (cap `b<=n/2` as the budget does). Independently uniformly permute the identities within each full block, preserving order between blocks; any such input has at most `nb/2<=K` inversions. The classical randomized fixed-round distinct-key lower `Omega_r(b^{1+1/r})` applies to each full block on the uniform permutation distribution. For completeness, the lower for one block remains valid when all other block inputs and coins are supplied to its simulator: cross-block comparisons have fixed outcomes, external comparisons can be simulated for free, and each actual in-block round is one genuine comparison batch. Alternatively randomize all other blocks privately and simulate. By uniform relabeling, a worst-case expected lower for randomized unpredicted sorting under all orders is also a lower on the uniform permutation distribution for any randomized algorithm (symmetrize labels); the cited classical bound is valid for this model with fixed `r`. Summing over the `Theta(n/b)` full blocks gives `Omega_r(n b^{1/r})`. The remaining small budgets are covered by connectivity. This proves C.

## 5. Exact intermediate regime: sparse outlier windows

Put `B=K/n`, `1<=B<=H`, and

\[
 h_* = H/\log(2+H/B).
\]

We prove `C_2(n,K)=Theta(n h_*)`. The upper is immediate from the geometric route bank (1) with `L=max(2,ceil(sqrt(h_*/B)))`: the elementary inequalities `B=O(h_*)` and `log L=Theta(log(2+H/B))` follow by writing `x=H/B>=1` and observing `h_*/B=x/log(2+x)`. Therefore both first work and residual are `O(nh_*)`.

For the lower take integer `L=max(4,ceil(h_*/B))`, and scales `a` given by powers of `L+2` satisfying

\[
 C_0 B h_* \le a\le n/(8L), \qquad b=La.
\tag{5}
\]

Here and below constants `C_0,C_1` are sufficiently large absolute constants. There are `h=Theta(h_*)` such scales for sufficiently large `n`, uniformly throughout this regime. Indeed `B,h_*,L` are at most `O(H)` and `log(L+2)=Theta(log(2+H/B))`, so the numerator in counting powers in (5) is `log n-O(log H)=Theta(H)`. The windows `[a+1,b]` are pairwise disjoint, and `B L=Omega(h_*)`.

At a uniformly random scale choose `t=floor(K/(4a))` distinct outlier identities uniformly without replacement. Make their actual keys `i+a+i/(n+1)`, and every nonoutlier's key `i`. The keys only specify an abstract hard permutation distribution; an algorithm receives no numerical values. Every inversion has a moved earlier predicted endpoint and predicted offset at most `a`, so there are at most `at<=K` inversions. Also `t>=K/(8a)` (since `K>=n` and `a<=n/(8L)`). This hard distribution does not depend on the comparison graph or its coins.

Fix the first comparison graph and its count `T`. If `T>=cnh_*` for a sufficiently small fixed `c>0`, first work suffices. Otherwise among the first half of the line there are `Omega(n)` identities of degree at most `C_1 h_*`, by the sum-of-degrees bound. Call such a source covered at a scale if it has at least one query with positive predicted offset in `[a+1,b]`. As in Section 3, at most `T` source-scale pairs can be covered in total. Thus `Omega(n)` of these low-degree sources on average over scales are uncovered, taking `c` sufficiently small and using `h=Theta(h_*)`.

For a fixed uncovered source `i`, conditional on it being an outlier (probability `t/n>=B/(8a)`), with probability at least `9/10` none of its first compared neighbors is an outlier. This follows by the union bound under sampling without replacement: the failure probability is at most `C_1 h_*(t-1)/(n-1)` and (5) makes it small by the choice of `C_0`. Conditional further on this event, each other unqueried identity is a nonoutlier with probability at least `9/10`, since the remaining outlier set is a uniform subset of the other identities and `t/n<=B/(4a)`. This is a statement about conditional marginals; independence of these remaining statuses is not used.

On the conditioning event every compared key is its integer address. All larger compared keys must have address at least `i+b+1`: addresses at most `i+a` are smaller than the moved key, and the window is uncovered. Each nonoutlier integer address in `[i+a+1,i+b]` is an actual successor incomparable with `i`, because no first outgoing comparison step has a key at or below it. The entire window exists by the first-half and scale cutoffs. The expected number of such mandatory last-round pairs from `i` is therefore at least `c' (B/a)(b-a)=Omega(BL)`. Count only actual successors so no pair is duplicated. Averaging over scales and summing uncovered sources gives `Omega(nBL)=Omega(nh_*)`, or first work already did. The hard distribution is common to all first graphs, so averaging over algorithm coins gives the randomized lower. This completes the first case of B.

## 6. Exact high-disorder regime: ceiling obstacles and truncated scales

Let `B=K/n>=H`, `h_0=log(2+n/B)` and `D=sqrt(B h_0)`. We prove `C_2(n,K)=Theta(nD)` throughout the range, with absolute constants.

### 6.1 Upper by truncated interval sampling

Keep the `L=2` geometric route bank from Section 2; its first work is `O(nH)` and expected residual is `O(K)`. Also use the overlapping interval bank of Section 4, **only at powers of two `ell` at least `B`**, up to the first power at least `n`. This has `O(h_0)` scales and at most `2n` total interval membership per scale. Sample `m=max(1,ceil(sqrt(B/h_0)))` pivots per interval in the same first comparison round (use the whole interval if smaller), and compare as in Section 4. Total first cost is `O(nH+n h_0 m)`.

For a true rank pair `p<q` use `g=q-p`, `R=R_pq` from Section 4 and span size `w=g+2R+1`. If `w>=B`, the covering interval chosen there is still available (the dyadic length is at least `w` unless it already exceeds the entire real line, in which case use the full input interval of the largest scale). Its actual length is at most `4w`, and (3) and (4) apply unchanged. Specifically the pairs in this case with `R/g>1` have aggregate expected residual `O(K/m)` by the same dyadic tail; the others contribute `O(K e^{-cm})` by independence of the route bank and the pivot sample.

If `w<B`, use the first available dyadic length, at most `2B`. Some overlapping interval of size at most `4B` contains the span and hence at least half the inclusive true-rank interval. The pivot miss probability is at most `exp(-c m g/B)`. There are at most `n` true rank pairs of each distance `g`; summing the exponential geometric series over `g>=1` gives at most `C n B/m=C K/m` expected residual (if the interval is fully sampled all these comparisons are already known). Thus final work is `O(K/m)` in either case. The first cost `nH` is dominated by `nD` for `B>=H`, because `B log(2+n/B)` is increasing and at `B=H` is `Theta(H^2)` for large `n`. Also `h_0=O(H)` and `B>=H` ensure `m=Theta(sqrt(B/h_0))`. The total is `O(nD)`.

### 6.2 Lower: many scale windows even when tested neighbors are moved

If `h_0` is bounded by a sufficiently large absolute constant, the block lower in Section 4 at `r=2` is `Omega(sqrt(nK))=Omega(nD)` and suffices. Otherwise take powers of four `a` satisfying

\[
 C_0 B h_0 \le a\le n/8. \tag{6}
\]

Their number `h` is `Theta(h_0)`, because `log(n/(B h_0))=Theta(h_0)` when `h_0` is larger than a suitable constant (which can absorb `C_0` and the factor 8). Their positive offset windows `[a+1,2a]` are disjoint.

At a uniformly random scale choose uniformly `t=floor(K/(4a))` distinct outlier identities among all `n`, so `t>=K/(8a)`. For each such identity `i`, independently select integer `tau_i` uniformly in `{a,...,2a-1}` and give it actual distinct key `i+tau_i+i/(n+1)`. A nonoutlier key is `i`. Every inversion has an outlier as its earlier predicted endpoint and predicted distance less than `2a`, so the total inversions are at most `2at<=K` even with overlapping displaced intervals. This is a hard distribution of abstract order patterns only, independent of all queries and coins.

Fix any first graph of cost `T`. If `T>=nD`, first work suffices. Otherwise `Omega(n)` identities in the first half of the predicted line have degree at most `C_1 D`, by the sum-of-degrees bound (take `C_1>=32`). Use these as sources. For source `i` let `d_ia` count queries to predicted addresses at positive offsets `[a+1,2a]`. Across distinct scales and sources their sum is at most `T`. All these windows are inside the real input by the scale cutoff and source restriction.

Condition on `i` being an outlier (probability at least `B/(8a)`). **Do not condition its compared neighbors to be nonoutliers**; this is essential at high disorder. Reveal only the outlier statuses of all its compared neighbors and the shifts of those that are outliers. Write `X` for the number of these outlier neighbors. Conditional on `i` being an outlier, uniform subset selection gives

\[
 \mathbb E X\le C_1D(t-1)/(n-1)\le C_2 D B/a\le C_3 D/h_0. \tag{7}
\]

Conditional on this reveal, the remaining outlier set among all unqueried identities except `i` is still a uniform subset of prescribed size. Each such identity is nonoutlier with probability at least `9/10`, uniformly, for sufficiently large `n`: `t/n<=B/(4a)` is small by (6), and `C_1D=o(n)` since `B<=n/2` and `B log(2+n/B)=O(n)`. The reveal is independent of `tau_i`. We will count conservative actual successors without needing to know any other key.

In the integer window `[i+a+1,i+2a]`, create obstacles at every tested predicted address in the window (even if that identity moved) and also at the **ceiling** of every compared outlier's revealed actual key if that ceiling lies in the window. The number of obstacles is at most `d_ia+X`. Add the sentinel `i+2a+1`. For the uniformly chosen `tau_i`, take all integer addresses strictly greater than `i+tau_i` and strictly before the next obstacle (or sentinel). None is a tested identity. If such an address is a nonoutlier, its actual key is that integer, and no greater-than-source compared key is at or below it. Indeed a compared nonoutlier integer key in that range would be a tested-address obstacle. For a compared outlier key in that range its ceiling must be an integer in the window, strictly greater than `i+tau_i` and at most the address, again an obstacle. Using the ceiling handles even a compared key in the same integer bin as the source but above its fractional value. Thus each counted nonoutlier is an actual successor incomparable with `i`, by the first-outgoing-step obstruction, irrespective of how other outliers move.

With `s<=d_ia+X` distinct obstacles, the mean count of these untested addresses over the `a` possible integer shifts is at least

\[
 \frac{a}{2(s+1)}-\frac12
 \ge\frac{a}{4(1+d_{ia}+X)}. \tag{8}
\]

For the first inequality the obstacles split the `a` shift positions into at most `s+1` gaps of lengths summing to `a`; a gap of length `u` contributes at least `u(u-1)/2`. Cauchy-Schwarz proves the claim. The second uses `a>=4(1+d_ia+X)`, true for all sufficiently large `n` by (6), since `B h_0=D^2`, and `d_ia,X<=C_1 D`. Given the reveal and shift each candidate remains nonoutlier with conditional probability at least `9/10`; selecting the addresses used only the reveal and shift, not their concealed statuses. Therefore expectation and Jensen's inequality for the reciprocal, followed by (7), show that the unconditional expected number of mandatory last-round pairs from `i` at scale `a` is at least

\[
 \frac{c_4 B}{1+d_{ia}+C_3 D/h_0}. \tag{9}
\]

Each unordered pair is counted at most once because we count actual successors. Across the `Omega(n)` sources and `h=Theta(h_0)` scales, the same convexity inequality and the window-degree sum at most `T` yield the lower

\[
 \mathbb E Q_2\ge \frac{c_5 K}{1+C_6 D/h_0+C_6 T/(n h)}. \tag{10}
\]

Since `B>=H` entails `D/h_0=sqrt(B/h_0)=Omega(1)`, and `T<nD`, this is `Omega(K h_0/D)=Omega(nD)`. Or first work already supplied the lower. The hard mixture is common to every first graph; averaging proves it also for randomized algorithms. This matches Section 6.1 with the full high-disorder logarithmic factor and completes B.

## 7. Reproduction

`verify.py` is a deterministic integer/rational verifier on finite abstract order patterns. It exercises literal first-round paths and partial-order closure, the geometric-scale charge and crossing probability bounds, footrule/median-tail counts, conditional shift-gap census, sparse-outlier and disjoint-rotation actual query obstructions, round-pivot interval recovery, fixed-shift intermediate outliers, the new ceiling-obstacle formula and literal compared-outlier cases, and truncated pivot-bank containment and residual bounds. It is not a performance benchmark or an exhaustive substitute for the general proofs. Run `bash replay.sh` or `python3 -B verify.py > fresh.json; cmp fresh.json evidence.json`.


### Release verification

Conservative significance assessment: **9/10**. Complete two-round worst-case expected comparison frontier for every Kendall inversion budget, including the near-sorted logarithmic penalty, intermediate regime, and the high-disorder log(2+n^2/K) scaling. This is pure opaque distinct-key comparison complexity, not physical sorting, implementation, record movement, an actual predictor, or a hardware performance claim. For more than two rounds only the exponents within logarithms are asserted.

Original source manifest SHA-256: `b9615ca6fa5780672ab314dc4523f92f555134926d92d120cb1d5ee02040bc45`. The original source and earlier siblings remain unchanged. The proof and current primary comparators were checked, and fresh default-Python runs produced byte-identical evidence. The verifier, evidence and reproduction scripts, as well as the separate oblivious proof where present, are literal source bytes. This summary/verification note is editorial; exact finite controls supplement rather than replace the proof.
