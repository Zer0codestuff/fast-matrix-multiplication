# Sharp perfect-versus-level-constrained Littlestone dimension: an exact asymptotic logarithmic gap

## 1. Main result and model

Let H be any nonempty multiclass concept class on a domain X with arbitrary label alphabet Y. A shattered Littlestone tree is a complete binary tree with instances at nonleaf nodes, two distinct class labels on the outgoing edges of each such node, and a hypothesis realizing every root-to-leaf path. Its maximum depth is LD(H). A level-constrained tree has one common instance at each depth (the edge labels may vary), and its maximum depth is LLD(H). The perfect Littlestone dimension PLD(H) is the largest d such that the restriction to some d domain points shatters a Littlestone tree of depth d. These are precisely the definitions in Hanneke and Shaeiri, NeurIPS 2026, arXiv:2612.00319v1.

Write

    F(d) = min { LLD(H) : PLD(H)=d }

where the alphabet and domain may vary; all constructions witnessing the minimum bound below are finite. Then

    F(d) = (1+o(1)) d / log_2 d     as d -> infinity.        (1)

More precisely, for every class with finite d=PLD(H)>=2,

    LLD(H) >= ceil((d-1)/log_2 d);                           (2)

and for each fixed delta>0 and every sufficiently large d there is a class H on d points with exactly 2^d distinct hypotheses, over at most 2^(d+1)-2 labels, satisfying

    LD(H)=PLD(H)=d, LLD(H)<ceil((1+delta)d/log_2 d).          (3)

Such a class can be constructed deterministically in time 2^{O_delta(d)}, polynomial in its explicit output size, using integer/rational arithmetic. The leading constant one in (1) is for logarithms base two. No optimal fixed-alphabet ratio, hardware speed, or exact minimax mistake/regret constant is claimed.

This resolves the full extremal relation studied in Hanneke--Shaeiri Theorem 1.4 and Proposition C.8: their lower bound on LLD in terms of PLD is of order sqrt(d/log d), and their explicit multiplicative separation is 3m versus 2m. We replace this by the asymptotically sharp d/log_2 d frontier and give a matching unbounded logarithmic separation. It concerns the dimensions of adaptive-order versus known-order concept learning; it is not the different comparison between ordinary LD and transductive mistake counts.

## 2. Word-family extraction: universal lower bound

Fix a shattered perfect binary tree T of depth d on a set of d instances. Every root-to-leaf path uses each of those instances exactly once. Indeed if an instance occurred again on a path, its earlier edge label would fix its label under every hypothesis consistent with that prefix, and the two distinct outgoing labels of its later node could not both be realized.

For every rooted subtree S of T, recursively define a family W(S) of finite words over its instance labels. At a leaf let W(S)={empty word}. If its root instance is x, and its left and right subtrees are S0,S1, let

    W(S) = W(S0) union W(S1)
           union { x w : w in W(S0) intersection W(S1) }.    (4)

Every word in W(S) is the level-instance sequence of a shattered level-constrained tree extractable from the original subtree S. The induction is literal: a word from one child is already extractable there. If w can be extracted from both children, attach their corresponding trees beneath the root x, retaining its two original distinct outgoing edge labels. A path in the extracted tree is realized by a hypothesis extending the corresponding original path, so shattering is preserved. Skipped nodes need not be tested. For the empty word no test is required.

The root instance x never occurs in either child subtree, since a root-to-leaf path cannot repeat it. Hence the final family in (4), whose words begin with x, is disjoint from the union of the two child families. In particular

    |W(S)| = |W(S0) union W(S1)| + |W(S0) intersection W(S1)|
           = |W(S0)| + |W(S1)|.

Inductively |W(T)|=2^d. All its words have distinct entries, and all their lengths are at most LLD(H). If l=LLD(H), counting words over d letters now gives

    2^d <= sum_{j=0}^l (d)_j <= sum_{j=0}^l d^j
        <= 2 d^l,                                           (5)

where (d)_j is the falling factorial. Taking logarithms proves (2). The implicit bound (5) is available at every finite d, without using the weaker asymptotic estimate. This counting argument preserves the entire family of extractable words, rather than selecting a single common word at each bottleneck level.

## 3. Random prefix-identifying concept class

Take the full binary tree of depth d, with leaves indexed by bit strings in {0,1}^d. Assign an instance from [d] to each nonleaf node as follows. In increasing order of depth, independently at each node conditional on its ancestors' assignments, choose uniformly from the instances not already used on those ancestors. Thus on each root-to-leaf path the instance labels form a uniform random permutation of [d]. Conditional on the assignments on any prefix-closed set of nodes, the remaining child subtrees have independent such choices, with their inherited sets of available instances.

Give every original directed tree edge a different label ID, for example the integer heap index of its child (root index one). For each original leaf a, define the hypothesis h_a:[d]->Y by setting h_a(x) to the ID of the edge taken on that leaf's path at the unique node with instance x. Different leaves give different hypotheses because their first diverging edge IDs differ on the same instance. The original tree is shattered by these hypotheses with these edge labels. Consequently LD(H)=PLD(H)=d, as no shattered tree over d points can exceed depth d.

The globally unique labels enforce the following crucial chronological property.

**Lemma.** In any level-constrained shattered tree for this class, with common instance word w=(x_1,...,x_r), every realizing original leaf has those r instances in strictly increasing order of their original node depths.

Proof. Observing h_a(x_i) specifies the original edge taken at that coordinate, and thus fixes the entire original path prefix through that edge for every hypothesis satisfying the observed label. If some later x_j along the contemplated leaf already occurred on that fixed prefix, its label would be the same under every hypothesis consistent with the earlier observed label, including those consistent with all intervening tests. At the level-constrained node for x_j it would then be impossible to realize both distinct outgoing labels. This contradicts shattering. Therefore x_j occurs strictly deeper than x_i, for each i<j. This proof includes non-sibling labels on a level-constrained split; it does not assume that the new tree is a literal embedded subtree of the original tree.

## 4. Many-leaf common-suffix obstruction and sharp leading constant

Fix a positive integer t, write k=2^t, and consider a level-constrained shattered tree of depth r>t in the above class. Select one realizing original leaf for each of the 2^t different first-t paths in the level-constrained tree, extending those paths arbitrarily to depth r. These k original leaves are distinct. Their first-t observed label sequences are pairwise different.

Let v=(x_{t+1},...,x_r) be the common suffix word, of length s=r-t. Call an original nonleaf node **shared** if at least two of these k original leaf paths pass through it. For each chosen leaf a, the shared nodes on its path form an initial segment ending at its last divergence node (with some other chosen leaf). Thereafter its nonleaf tail is disjoint from all other chosen tails.

We claim that every instance in v occurs strictly after all shared nodes on each chosen path, in the order specified by v. To prove this, fix a and choose another chosen leaf b whose common path of nodes with a is as long as possible (including their divergence node). Their first-t level-constrained label sequences differ, so for some j<=t their unique original edge IDs at x_j differ. On a's original path the occurrence of x_j must be at or after their divergence node: all edges strictly before it are shared and have identical IDs. By the chronological lemma, every x_i for i>t occurs strictly after that x_j, hence after the last shared node. The same argument applies to every chosen leaf. This proves the claim without requiring that all divergence nodes have the same instance or depth.

For a fixed k-subset of original leaves and a fixed ordered word v of s distinct instances, define a bad witness to mean: each of the k paths contains v, in order, wholly within its private tail after the shared nodes. The preceding argument says that every level-constrained shattered word of length r creates such a bad witness.

Condition on all instance labels of the shared nodes of this fixed set of paths. These nodes form a prefix-closed rooted set. If any of the shared prefixes contains an instance of v, the bad event is impossible. Otherwise each private tail has all the s instances of v available. Its instance sequence is a uniform random permutation of its remaining available set, independent across the k disjoint tails. A fixed ordered list of s specified elements appears in the specified relative order with probability exactly 1/s!, regardless of the total length of a tail. This is simply the uniform relative order of those elements. We obtain the unconditional bound

    Pr(fixed bad witness) <= 1/(s!)^k.                     (6)

There are at most (2^d)^k possible k-subsets of original leaves (this generous bound suffices) and at most d^s suffix words. Therefore the expected number of bad witnesses is at most

    2^{dk} d^s / (s!)^k.                                  (7)

This argument differs essentially from a bound on a single embedded subtree: the first-t shattering paths give independent private tails after their actual shared prefixes, including splits whose labels come from different original nodes.

Fix delta>0, and choose the constant t so large that k=2^t satisfies k/(k-1)<1+delta. Take r=ceil((1+delta)d/log_2 d) and s=r-t. For sufficiently large d, 1<=s<d and r<=d. The factorial estimate log_2(s!)=s log_2 s-O(s), with s=(1+delta+o(1))d/log_2 d, yields

    log_2(s!)=(1+delta+o(1))d,
    s log_2 d=(1+delta+o(1))d.

Hence the logarithm base two of (7) is at most

    [ k - (k-1)(1+delta) + o(1) ] d,

which tends to minus infinity linearly in d. In particular for every sufficiently large d there exists a realization of T with zero bad witnesses. Such a realization admits no level-constrained shattered tree of depth r. The class has LD=PLD=d by construction, proving (3).

Together with (2) this gives the exact asymptotic leading constant in (1). The old square-root relation was not the actual worst-case exponent: the maximum possible ratio PLD/LLD at PLD=d is (1+o(1)) log_2 d.

## 5. Deterministic output-polynomial construction

The preceding existence proof can be derandomized by exact conditional expectation, polynomial in the explicitly printed hypothesis array, for each fixed delta>0. Here are the details to ensure this is not a nonconstructive appeal to an inaccessible objective.

Choose constant t,k as above. The integer s can be chosen as the least positive integer with s+t<=d and

    2^{dk} d^s < (s!)^k.                                    (8)

At all sufficiently large d such s exists, and the preceding proof bounds s+t by ceil((1+delta)d/log_2 d). This criterion uses integer arithmetic only. Enumerate every bad witness (a k-subset of leaves and a suffix word of length s); there are 2^{O_delta(d)} because k is fixed and s=O_delta(d/log d).

Assign node instance labels in breadth-first order, choosing at each step among the still-available instances on the ancestor path. At any already assigned prefix-closed set of nodes, the conditional probability of a fixed bad witness can be computed exactly as follows:

* Form the shared node set and the k private tails for that fixed leaf subset. If any assigned shared node has a label in v, probability is zero.
* Process all unassigned shared nodes in ancestor-before-descendant order. Conditional on avoiding v at preceding shared nodes, all s specified instances remain available at this node. A node at original depth j therefore avoids v with probability (d-j-s)/(d-j). If d-j<=s this probability is zero (or impossibility has already occurred). Multiply these factors across the unassigned shared nodes. The factors depend only on depths, not on the particular allowed assignments.
* In each private tail the assigned nodes form an initial segment, since the partial assignment is prefix-closed. Read the subsequence of their labels that belong to v. If it is not an initial segment of v in the specified order, probability is zero. Otherwise, if its length is a, the remaining required s-a labels are all available in that tail, and their relative order probability is 1/(s-a)!. Multiply over the k tails. If part of the shared prefix has not yet been assigned, that tail has no assigned nodes, and this factor is simply 1/s!.

Conditional on avoiding v in all shared nodes, the random private suffix choices are disjoint and independent. Thus the product in this procedure is exactly the conditional probability, including cases with some original paths fully assigned. Conditional expectation is the sum of these probabilities over the fixed bad-witness bank.

There are at most k shared nodes of any given depth, so the denominators of their product divide (d!)^k. The same holds for the k private-tail factorial factors. A common denominator (d!)^{2k} suffices for all terms at a given d; the bit length is O_delta(d log d). The sum has at most 2^{O_delta(d)} terms, so its numerator also has polynomial bit length in d for fixed delta. At each node the average of these conditional expectations over its legal instance choices equals the current conditional expectation. Choose a minimizing candidate (use a fixed tie-breaking order). Initially the expectation is below one by (8), and it never increases. At completion it is a nonnegative integer, hence zero. Now print all 2^d rows of edge labels, with d entries per row.

The algorithm uses 2^d-1 node assignments, at most d trials per assignment, and 2^{O_delta(d)} bad witnesses with each exact probability computed in poly_delta(d) time. This is 2^{O_delta(d)} total bit time, polynomial in the explicit class array length d 2^d and its logarithmic label widths, for each fixed delta. The coefficient in this polynomial can depend on delta. For the sharp asymptotic statement it suffices to take arbitrary fixed delta>0, not to promise a uniform polytime exponent while delta tends to zero.

## 6. Direct prior art and precise consequences (29 December 2026)

* Steve Hanneke and Amirreza Shaeiri, [A Theory of Adversary-Directed Online Learning](https://arxiv.org/pdf/2612.00319), NeurIPS 2026, v1 (30 November 2026), Theorem 1.4 / Theorem C.7 and Proposition C.8. The original exact definitions are their PLD and LLD; the earlier universal bound is floor(sqrt(2(d-1)/log_2 d)), and their displayed explicit separation has PLD=3m, LLD=2m. Their proof of the former extracts one ordered word at a time by pigeonhole. Equations (4)--(7) retain the entire extractable-word family and then use independent tails of many actual witnessing leaves. The proofs here are independent of their learnability theorem and require no unproved assertion.
* Hanneke, Raman, Shaeiri and Subedi, [Multiclass Transductive Online Learning](https://arxiv.org/abs/2411.01634), NeurIPS 2024, introduced level-constrained dimensions in the fixed announced order with arbitrary label spaces. It does not characterize the extremal relation to the later perfect dimension.
* Chase, Hanneke, Moran and Shafer, [Optimal Mistake Bounds for Transductive Online Learning](https://arxiv.org/abs/2512.12567), NeurIPS 2025, gives the quadratic gap between ordinary Littlestone dimension and worst-order transductive mistake bounds (binary classes on potentially much larger domains). That is not our dimension comparison: our new witnesses have LD=PLD=d on exactly d contexts and use a growing multiclass label space. No claim is made to improve their binary transductive mistake theorem.
* Current 2026 work on polynomial Shelah 2-rank/threshold-dimension comparability (e.g. [arXiv:2612.17912](https://arxiv.org/abs/2612.17912)) concerns a different combinatorial parameter. Current direct arXiv/GitHub searches for sharp PLD--LLD/permutation-tree separation found no later equal-scope relation.

The lower bound applies to every concept class over arbitrary alphabets, and the extremal examples are deterministic finite tables for any fixed accuracy of the leading asymptotic coefficient. In binary classification PLD and LLD agree with VC dimension, so the examples necessarily use the richer multiclass alphabet. We do not assert the logarithmic extremal ratio for a fixed alphabet of size three or four. Nor do we equate LLD with the exact worst-order mistake bound; the theorem is the sharp combinatorial dimension frontier underlying the recent comparison of adaptive and fixed arrival order.

## 7. Exact finite reproduction

`verify.py` exhaustively generates small full permutation trees, constructs literal unique-edge hypothesis tables, tests actual level-constrained shattering by splitting version spaces on labels, verifies the extractable word counts / actual realizability / chronology and many-leaf tail obstruction, independently checks the exact conditional witness probability against all random tree completions for small prefix assignments, and executes a small conditional-expectation assignment process. It also checks the large integer criterion (8) at selected powers of two. This tests each finite component of the proof; it does not infer asymptotic bounds from experiments. Run `bash replay.sh` for hashes and byte-identical JSON.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 361,285 exact controls/counters; these finite checks supplement the proof. The asymptotic extremal result allows a growing multiclass label set, and is about dimensions rather than exact realized regret.
