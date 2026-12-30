# Sharp binary adaptive-order versus fixed-order learning

## Result and scope

This resolves Open Problem 1 of Devulapalli and Hanneke, *The Dimension of Self-Directed Learning* (ALT 2024), in the strongest possible fixed dimension, namely two. It also gives the sharp finite-ground-size tradeoff, even against a privately randomized nonadaptive order.

The setting is a finite binary concept class $\mathcal H\subseteq\{0,1\}^{X}$. Before prediction the learner receives an arbitrary set $S\subseteq X$, with one prediction and full true-label feedback per point. A target $h\in\mathcal H$ fixes all labels. A self-directed learner chooses the next unused point after its previous feedback. A fixed-order learner must choose the entire permutation of $S$ before any labels, but its predictions may still depend on all preceding feedback. Write $M_{\rm sd}(\mathcal H)$ and $M_{\rm best}(\mathcal H)$ for their respective optimal deterministic worst-case mistake bounds, maximized over finite $S$. Write $M_{\rm best}^{\rm rand}(\mathcal H)$ for the corresponding worst-target expected mistakes, allowing private randomness in both the order and predictions, with the target fixed before that randomness. No distinction is needed between a worst fixed target and a realizable adaptive adversary for deterministic policies.

**Theorem.** For every integer $n\ge0$, there is a finite *binary* class with
$$
M_{\rm sd}=2,\qquad M_{\rm best}=n+2.
$$
There are finite binary classes on $N$ points with $M_{\rm sd}=2$ yet $M_{\rm best}^{\rm rand}=\Omega(\log N)$ along an unbounded sequence of ground sizes. In fact for all integers $2\le d\le N$,
$$
\sup_{|X|=N,\,M_{\rm sd}(\mathcal H)=d} M_{\rm best}^{\rm rand}(\mathcal H)
\asymp
\sup_{|X|=N,\,M_{\rm sd}(\mathcal H)=d} M_{\rm best}(\mathcal H)
\asymp d\log(eN/d)
$$
with absolute constants. For $d=1$, the deterministic fixed-order value is exactly one, by the already-known minimal-dimension equivalence; the randomized expected value is between one half and one. For $d=0$ both values are zero.

The new mechanism is an order-universal bank of threshold classes on a linear hypergraph. The positive labels of two distinct hyperedges can meet at only one point. This lets adaptive ordering discover the true hyperedge and the last positive endpoint concurrently, in two mistakes, on **every** subset of points. Independent local threshold orders make every global order incur logarithmic loss on a constant fraction of hyperedges. The latter guarantee uses actual random-search-tree height and mistake-word counting, not merely a different bad target selected after seeing the private order.

No computationally efficient construction of the universal bank is claimed: a probabilistic existence proof and finite exhaustive deterministic search suffice. This is an information-theoretic learning result, not a practical model-training or hardware-speed claim.

## 1. Linear hyperedges give an adaptive two-mistake policy

Let $\mathcal E$ be any finite family of subsets of $X$ with pairwise intersection of size at most one. Give every $e\in\mathcal E$ an arbitrary internal linear order $\pi_e$. Let $\mathcal H_0$ consist of all indicators of initial segments of these ordered hyperedges, including the empty and complete segments; the label is zero off the chosen edge.

For any input subset $S\subseteq X$, predict zero until observing the first positive point $x$, if any. This costs at most one mistake. The true edge belongs to the family of edges containing $x$. Those edges are pairwise disjoint outside $x$. Discard already-queried points. Process each of these candidate edges in any fixed sequence, visiting its remaining points in **decreasing** internal order, predicting zero throughout until the next positive point $y$. Points in no candidate edge can be safely predicted zero.

If no further positive occurs, there is no further mistake. Otherwise $x,y$ identify a unique edge $e$. Because the remaining points of $e$ were visited in decreasing internal order, all currently unqueried points in $e$ precede $y$ in $\pi_e$, while all unqueried points outside $e$ have label zero. Predict precisely these third-phase labels, without any further mistake. This works even if $S$ omits arbitrarily many points of each edge, and even if many candidate edges contain $x$. It does not identify a target on unqueried points *outside the supplied pool*, which is not required.

To force exactly two, adjoin two new private points $P$, disjoint from $X$. Extend every member of $\mathcal H_0$ by zero on $P$, and add all four arbitrary binary assignments on $P$, each zero on $X$. Call the union $\mathcal H_2$. Process $S\cap X$ first using the preceding policy. If any positive was observed, the private labels are all zero. Otherwise the first phase cost zero and at most two mistakes are needed on the private points. The private pair is shattered, so $M_{\rm sd}(\mathcal H_2)=2$. Consequently its VC dimension is exactly two: a shattered set of size three would force three self-directed mistakes.

## 2. A random local order is hard for every predictor under a fixed external order

Consider an $L$-point line with unknown prefix length $t\in\{0,1,\ldots,L\}$, chosen uniformly. Fix a query permutation on the line. The decision tree for the unknown prefix length, suppressing deterministic queries (those whose outcomes are already determined by the previous labels), is the Cartesian binary-search tree of the query priorities in line order. In detail the root is the earliest queried position; its two outcomes restrict $t$ to the left or right interval of possible prefix lengths, and the next nontrivial query is the earliest position in that interval. There are exactly $L+1$ external leaves, one per $t$. If its maximum number of nontrivial queries on a path is at most $H$, then each deterministic predictor has at most
$$
\sum_{j=0}^{r}\binom Hj
$$
these leaves with at most $r$ mistakes on the nontrivial queries. Indeed record the mismatch bits along the successive nontrivial queries; two distinct leaves' mismatch tapes first differ at their first divergent label response, because the prediction there is the same. Pad each tape by zeros to length $H$. Different leaves cannot be proper prefixes of each other's decision paths, so the coding remains injective. Additional deterministic queries and outside-line predictions cannot reduce these mistakes. In particular this lemma is valid even when told the chosen line, and after conditioning every bit of a randomized prediction policy.

Now let $r\ge1$, $m=16r$, $L=2^m$ and $H=8m+8$. For a uniformly random query permutation, the Cartesian tree height is at most $H$ with probability at least $3/4$. To see this directly, for each key $j$ count the records of new minimum priority in the scan $j,j-1,\ldots,1$, and in $j,j+1,\ldots,L$. Denote these counts by $R_j^-,R_j^+$. Each scan has uniform relative order. Its record indicators are independent Bernoulli variables of means $1/i$: this follows from the independent uniform insertion ranks of each item among the first $i$ items, whose Cartesian product is in bijection with permutations. Thus $\mathbb E 2^{R_j^\pm}\le L+1$. The left (right) ancestors of $j$ are exactly the records to its left (right), excluding $j$ itself, since a key is an ancestor precisely when its priority is the minimum over the interval between it and $j$.

With $B=4m+4$, the probability any scan has $R\ge B$ is at most
$$
2L(L+1)/2^B \le 1/(4L^2)\le1/4.
$$
Off this event all key depths are at most $2B-4$, and external-leaf path heights at most $2B$. For the mistake count at this height, put $z=r/H\le1$; the binomial theorem gives
$$
\sum_{j\le r}\binom Hj\le z^{-r}(1+z)^H\le (eH/r)^r< (3\cdot136)^r<2^{9r}< (L+1)/2.
$$
Consequently on every such good order, every prediction strategy has expected mistakes at least $r/2$ under uniform prefix length. This conclusion handles any randomized strategy, by fixing its seed in the preceding counting argument. The only necessary lower-bound randomness is the true prefix length, not an adversarial choice after a learner's order.

## 3. Simultaneously hard for all orders on the same ground

Take an integer prime $q$ with
$$
128L(m+1)\le q\le256L(m+1).
$$
Such a prime exists by Bertrand's postulate. Identify $L$ distinct elements $i=0,\ldots,L-1$ of the field $\mathbb F_q$. Let
$$
X=[L]\times\mathbb F_q,\qquad
e_{a,b}=\{(i,a+ib):0\le i<L\},\qquad a,b\in\mathbb F_q.
$$
The family has $q^2$ distinct edges, each of size $L$; two different degree-at-most-one affine functions agree at most once. The ground cardinality is $N_0=Lq$.

Choose each internal order $\pi_e$ independently uniformly. For any fixed global permutation $\sigma$ of $X$, its restrictions expressed in the random orders $\pi_e$ are independent uniform query permutations on each edge. Overlap of edges does not affect that independence, as only the independent internal-order choices are random here and $\sigma$ is fixed. Section 2 makes each edge good with probability at least $3/4$. Hoeffding's inequality shows that fewer than half the $q^2$ edges are good with probability at most $\exp(-q^2/8)$.

The logarithm base two of $N_0$ is at most $3m+9$, since $N_0\le256L^2(m+1)$. Also $q/(8L)\ge16(m+1)>3m+9$. Therefore the union bound over all global permutations gives
$$
N_0!\exp(-q^2/8)\le 2^{N_0\log_2 N_0-q^2/8}<1,
$$
using $e>2$. There is a fixed choice of internal orders with at least half the edges good for every global order. This is a finite existential construction. A deterministic exact (possibly enormous) implementation enumerates internal-order tuples and tests all permutations, using the height predicate. There is no efficiency claim about finding the bank.

On this fixed class choose the hidden target by first drawing the edge uniformly and then its prefix length uniformly. This prior is common to **every** fixed-order algorithm. For each realized permutation, conditioning on its independent private randomness for choosing that permutation leaves the target prior unchanged. Grant the predictor knowledge of the edge after its permutation is committed (this only helps). All off-edge labels are deterministically zero, and conditional on that edge the prefix is still uniform. Section 2 applies to each of the at least half good edges, for every prediction strategy. The expected number of mistakes is at least $r/4$ on this same prior, including for a randomized fixed-order learner. Averaging over the hidden targets yields a fixed target whose expected mistakes are at least $r/4$.

Adding the private shattered pair of Section 1 does not spoil this lower bound: take the target prior supported on the original edge-prefix concepts and hence zero on the pair. Every fixed order on the enlarged ground induces a fixed order of the original points, and the extra feedback gives no information. We have constructed a class with $M_{\rm sd}=2$ on $N_r=Lq+2$ points and with $M_{\rm best}^{\rm rand}\ge r/4$. Here $N_r\le256\cdot 2^{32r}(16r+1)+2$ and $N_r\ge128\cdot 2^{32r}(16r+1)+2$. Thus the separation is logarithmic in ground size, not merely unbounded with a much larger factorial construction.

## 4. Exact named open problem and sharp joint size/dimension frontier

For any finite class on a domain containing the private pair, restrict its domain to a sequence of nested sets starting with just that pair, adding one point at a time. $M_{\rm best}$ is nondecreasing along this sequence because its definition takes a worst subset. It increases by at most one each time: if a new subset contains the newly added point, use an optimal fixed order of the other points and put the new point last; at most one additional mistake results. The adaptive value is still exactly two on each restriction of our construction: the private pair gives the lower bound and Section 1 the upper. The starting $M_{\rm best}$ is two. Taking $r\ge4(n+2)$ makes the final $M_{\rm best}\ge n+2$. An intermediate restriction therefore has exactly $M_{\rm best}=n+2$. This proves the literal quantifiers of ALT24 Open Problem 1 with $d=2$. Their Theorem 9 rules out $d=1$, making two the minimum possible.

For the full finite-size frontier, a class of self-directed dimension $d$ has VC dimension at most $d$. Sauer–Shelah bounds its cardinality by $\sum_{j=0}^d\binom Nj\le(eN/d)^d$ for $1\le d\le N$. Ordinary halving makes at most $\log_2|\mathcal H|$ mistakes in *any* fixed order. This proves the stated joint upper bound for both deterministic and randomized values.

For the lower bound when $d\ge2$, let $k=\lfloor d/2\rfloor$ and reserve one singleton for an independent arbitrary bit when $d$ is odd. On $k$ disjoint blocks put independent copies of the class in Section 3, with each block size $N_r\le\lfloor (N-(d\bmod2))/k\rfloor$. Choose $q$, for each $r$, to be the least prime in its stated range, and take the largest available $r\ge1$ satisfying the block budget. Pad unused points by constant zero. The adaptive learner processes blocks separately for at most $2k+(d\bmod2)=d$ mistakes on any subset. The private pairs of all blocks together with the optional bit form a shattered set of size $d$, so the self-directed dimension is exactly $d$.

Choose the hidden targets independently under the product of the fixed priors of Section 3 (and, if included, a fair independent bit). Conditional on the fixed global query permutation and on all *other* blocks' true targets, the queries outside a given block carry no information about its own hidden edge and prefix. The prediction strategy on that block, however interleaved with other blocks, is still a valid prediction strategy with a fixed induced order, and Section 3 gives expected mistakes at least $r/4$ there. Sum over blocks. In the case $r\ge1$, maximality of $r$ and the displayed upper size bound on $N_{r+1}$ give $\log(eN/d)=O(r+1)=O(r)$ with an absolute constant; hence the lower bound is $\Omega(d\log(eN/d))$. If even the $r=1$ block does not fit, $N/d$ is bounded by an absolute constant. Instead take an arbitrary assignment on $d$ designated points and pad with zero; independent fair bits give $d/2$ expected mistakes for any order and any predictions, matching the needed asymptotic bound in this regime. This also covers the endpoint $d=N$. For $d=1$ the known Theorem 9 gives the deterministic upper one and a single ambiguous point gives randomized lower one half.

The construction therefore realizes the full worst-class size-dependent frontier for every dimension, with the jump between dimensions one and two. It does not claim that self-directed dimension, by itself, specifies the fixed-order value of each individual class.

## 5. Prior and exact checks

* [Devulapalli and Hanneke, ALT 2024, direct paper](https://proceedings.mlr.press/v237/devulapalli24a/devulapalli24a.pdf), §5.1.1, Theorem 9 and Open Problem 1. Their Theorem 10 uses a *multiclass* label revealing a complete permutation; this does not yield the binary case. Their cited Ben-David et al. (1995/1997) separation for a particular pool does not give the uniform-over-subsets separation. We use exactly their worst-over-subsets model.
* [Chase, Hanneke, Moran and Shafer, arXiv:2512.12567](https://arxiv.org/abs/2512.12567), compares **adversarial** online and transductive orders (quadratic Littlestone/transductive gap). It does not compare the learner's own adaptive choices to its best fixed sequence.
* [Self-Directed Apple Tasting, arXiv:2611.06677](https://arxiv.org/abs/2611.06677) concerns different partial feedback. No apple-tasting result is claimed here.
* Sauer–Shelah, Bertrand's postulate and Hoeffding's inequality are classical ingredients; they are credited, not new.
* Current direct arXiv, proceedings and public GitHub searches through Dec 30, 2026 for a resolution of the binary best-sequence versus self-directed question, linear-hypergraph constructions, and randomized private fixed-order separation found no equal-scope result. Searches used the actual full-information definitions, not transductive adversarial-order or label-query models.

The exact replay is a finite control, not a substitute for the existence and asymptotic proofs. It checks literal affine-edge incidence, actual threshold supports, the adaptive physical traversal on arbitrary subsets with private points, concrete small universal-order obstruction, all small priority permutations and their ancestor-record distributions, literal binary prediction decisions and padded mismatch-word injections, binomial/Hoeffding union-bound guards and product size regimes. The deterministic finite search for a full asymptotically large universal bank is intentionally not run.
