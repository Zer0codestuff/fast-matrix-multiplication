# The sharp two-round comparison complexity of arbitrary multisets

**Status:** independent local research candidate; no external release. This is the abstract comparison-round model on opaque keys. We compute the weak order (the ordered equality classes of record identities). We do not rearrange data, implement an in-place partition, use packed operations, or claim GPU timing.

## 1. Result and precise scope

An algorithm receives \(n\) opaque keys in arbitrary positions, from an unlimited totally ordered domain, and may query the ternary comparator \(<,=,>\). It proceeds in \(r\) rounds: an entire round's comparison set is committed before any answers from that round arrive. Computation other than comparisons is free. The algorithm must recover the weak order correctly on **every** input, including inputs outside the profile where its cost is evaluated. We take the infimum of worst-case expected total comparisons among such Las Vegas algorithms. Algorithms may be tailored to the target profile. No actual key access or promise-only correctness is allowed.

Write an ordered multiplicity profile \(s=(s_1,\ldots,s_q)\) with positive integers summing to \(n\), in increasing order of distinct key values. Let
\[
S_{ij}=\sum_{k=i}^j s_k,
\qquad w_{ii}=\binom{s_i}{2},\quad w_{ij}=s_i s_j\ (i<j),
\qquad
\Phi_s(m)=\sum_{1\le i\le j\le q}w_{ij}\left(1-\frac{S_{ij}}{n}\right)^m.
\]
Define
\[
F(s)=\min_{m\in\mathbb Z,\ m\ge1}\{nm+\Phi_s(m)\}.
\]
All asymptotics below are for \(n\ge2\).

**Theorem A (complete two-round profile).** For every ordered multiplicity profile the optimal expected two-round cost is \(\Theta(F(s))\), with universal constants. For an unordered profile the answer is \(\Theta(\max_\pi F(s_\pi))\), where \(\pi\) ranges over orders of its multiplicities. In particular:

* For uniform multiplicities \(s_i=n/q\), the cost for \(2\le q\le\sqrt n\) is \(\Theta(nq\log(2+n/q^2))\); for \(q\ge\sqrt n\) it is \(\Theta(n^{3/2})\). For \(q=1\) it is \(\Theta(n)\).
* Over arbitrary profiles with exactly \(q\) distinct keys, for \(2\le q\le n\), the worst-case complexity is
\[
\boxed{\Theta\!\left(n\min\{\sqrt n,(qn)^{1/3}\}\right).}\tag{1}
\]
This means an algorithm correct on every input can attain that bound uniformly over all profiles with \(q\) distinct keys (using \(q\) as cost advice), and some profile forces it even with that profile as advice. In particular just two distinct values can force \(\Theta(n^{4/3})\) work in two rounds, in contrast to \(\Theta(n\log n)\) when both classes have equal multiplicities.

**Theorem B (all fixed round counts, homogeneous exponent).** For every fixed \(r\ge2\), for equal class sizes \(s=n/q\), where \(q\mid n\), the optimum obeys
\[
\Omega_r\!\left(n\min\{n^{1/r},q^{1/(r-1)}\}\right)
\ \,\le\,\ \mathrm{Opt}_r
\ \le\ O_r\!\left(n\min\{n^{1/r},q^{1/(r-1)}\log(2n)\}\right).
\tag{2}
\]
Thus for every fixed round count and any power-law number of classes the comparison exponent is determined exactly. The logarithmic gap for general \(r\ge3\) is not claimed closed. Theorem A closes the entire profile asymptotics at two rounds, not merely the exponent.

**Theorem C (sharp universal price of no multiplicity advice).** Let one two-round algorithm receive only \(n\), not the profile or its order, and require simultaneous guaranteed competitiveness against the profile-tailored all-input-correct infimum. The least worst-case ratio, over all multiplicity profiles, is
\[
\boxed{\Theta\!\left((n/\log(2n))^{1/3}\right).}\tag{2a}
\]
This holds for both ordered and unordered profile benchmarks. In particular there is a polynomial universal adaptivity price even with randomization, and it is sharp including the logarithmic factor.

### Primary prior-art gate

Checked direct primary sources and searched current December 2026 preprints on multiset sorting in comparison rounds, repeated keys, duplicate-sensitive parallel sorting, and bounded adaptivity.

* Alon, Azar and Vishkin, [*Tight Complexity Bounds for Parallel Comparison Sorting*, FOCS 1986](https://doi.org/10.1109/SFCS.1986.57), Alon and Azar, [*The Average Complexity of Deterministic and Randomized Parallel Comparison-Sorting Algorithms*, SIAM J. Comput.](https://doi.org/10.1137/0217074), and Alon and Azar, [*Sorting, Approximate Sorting, and Searching in Rounds*, SIAM J. Discrete Math. 1988](https://doi.org/10.1137/0401028): the classic distinct-key rounds tradeoff; randomized sample pivots and distinct-key lower bounds. The ordinary all-distinct exponent and the basic sample-pivot upper-bound mechanism are credited to this literature. The new conclusions concern actual multiplicities, all-input correctness, and exact two-round profile complexity.
* Rajasekaran, [*An optimal parallel algorithm for sorting multisets*, Information Processing Letters 1998](https://www.sciencedirect.com/science/article/pii/S0020019098001033): multiset algorithms in the arbitrary CRCW PRAM at logarithmic/polylogarithmic time, not the fixed-round comparison model or the arbitrary profile extremal law above.
* [*Sorting in One and Two Rounds Using t-Comparators*, DISC 2024](https://doi.org/10.4230/LIPIcs.DISC.2024.27): simultaneous comparison of multiple distinct items as a primitive; different parameter and not the multiset profile above.
* Lu, [*Tight Comparison Bounds for Stable Sorting with Predicted Repetitions and Bounded Lookahead*, arXiv:2612.00043](https://arxiv.org/abs/2612.00043), November/December 2026: predictions and prefix deadlines, with a different strict comparator and online constraint; not round-adaptive profile complexity. We do not use or extend its physical output mechanisms.

No equal-scope multiplicity-sensitive fixed-round result was found. All results below are in exact comparison counts; there is no claimed hardware speedup or implementation.

## 2. A two-round algorithm and its exact expected proxy

Draw \(m\) input positions independently and uniformly with replacement. In round one compare each distinct drawn pivot with every input key (at most \(nm\) comparisons). The answers give the pivot equality classes, their order, and all key classes relative to them. In particular every key equal to a pivot is completely classified, and all other keys fall in the strict gaps between consecutive pivot values, including the two unbounded gaps.

In round two compare every pair of records in each strict gap. The comparisons determine all still-unresolved equality/order relations. This is correct for all inputs with no knowledge of the actual profile. A pair whose actual classes are \(i\le j\) lies in a single strict gap precisely when **no sample is from the inclusive interval of classes \(i,\ldots,j\)**. This event has probability \((1-S_{ij}/n)^m\), and the number of such unordered pairs is \(w_{ij}\). Linearity gives exactly \(\Phi_s(m)\) expected second-round comparisons. Choose any minimizer for the target profile. It exists since \(nm\to\infty\). This proves the upper bound in Theorem A and explains the particular proxy; there are no hidden round dependencies.

## 3. Complete two-round profile lower bound

### 3.1 An off-profile certificate observation

For an actual first-round transcript, collapse equality components and orient strict comparisons. The directed strict-order graph is acyclic. If two components are incomparable in its transitive closure, some linear extension puts them adjacent. Assign distinct rational keys to the components in that order. Exchanging the two adjacent values preserves every first-round outcome and every comparison outcome elsewhere, except comparisons between these two components. Consequently the second-round set of an always-correct two-round sorter must contain a comparison between them. The case used below is particularly simple: both components are singleton record identities.

More explicitly, if two record identities \(u,v\) have no first-round edge between them and **none of their compared neighbors has actual class in the inclusive interval between their classes**, then both are singleton equality components and no strict directed path can connect them. A monotone path between their classes would have to remain in that inclusive interval. Thus the literal pair \(\{u,v\}\) must be compared in the last round, even if they had equal keys on the target input. The alternative completion above need not have the target multiplicities; this is exactly why all-input correctness is important.

Every complete correct transcript has at least \(n-1\) comparisons. Otherwise its undirected comparison graph is disconnected, and one component's keys can be separated entirely above or below the others without altering any answers within components.

We may fix random coins when proving a lower bound. If correctness is stated almost surely for each input rather than for every coin realization, the finite number of weak-order patterns suffices: choose one representative for each pattern and intersect their probability-one correctness events.

### 3.2 Uniform assignment and low-degree pairs

Fix the ordered profile \(s\). The hard distribution is a uniform random permutation of the multiset. Equivalently assign distinct hidden slots \(1,\ldots,n\) uniformly to the record identities, and map each consecutive block of \(s_i\) slots to class \(i\). This is only an analysis device.

For a fixed coin outcome the first-round undirected comparison graph \(G\) is fixed. Let \(T\) be the number of comparisons in that round (repetitions cannot help). We may suppose \(n\ge4096\) and \(T<n^{3/2}\); otherwise the desired bound follows from the profile-uniform \(O(n^{3/2})\) algorithm established in Section 4, with fixed small \(n\) covered by universal constants and the connectivity lower bound.

Set \(a=\max(1,\lceil4T/n\rceil)\). By the sum of degrees, at least \(n/2\) vertices have degree at most \(a\). There are at least \(n^2/16\) unordered nonedges with both endpoints in this set (subtract at most \(T<n^{3/2}\) edges). For such a pair \(u,v\), the distinct union of its neighbor sets excludes \(u,v\) and has size \(t\le2a\le n/4\).

Conditional on the pair belonging to classes \(i,j\) (unordered), let \(C=n-S_{ij}\). Its other \(n-2\) slots are a uniform assignment, so the exact probability that all its \(t\) neighbors have class outside the inclusive interval is
\[
p(C,t)=\frac{(C)_t}{(n-2)_t},\tag{3}
\]
where \((x)_t=x(x-1)\cdots(x-t+1)\) and the probability is zero for \(C<t\). These are actual neighbor sets, not assumed independent edges.

Put \(m=12a+2\). If \(C\ge4a\), then \(C\ge2t\) and
\[
p(C,t)\ge (C/n)^m.\tag{4}
\]
Indeed if \(C\le n/2\), each factor is at least \(C/(2n)\ge(C/n)^2\). If \(C>n/2\), put \(z=1-C/n<1/2\). Each factor is
\[
1-\frac{S_{ij}-2}{n-2-j}\ge1-\frac32 z\ge (1-z)^6\qquad(0\le j<t).
\]
The first inequality uses \(t\le n/4\) and large \(n\); the second follows, for instance, from \(-\log(1-3z/2)\le6z\) on this interval. In both cases use \(m\ge6t\). This includes \(t=0\).

The probability of the unordered classes \(i,j\) on this fixed pair is exactly \(w_{ij}/\binom n2\). Sum (3)-(4) over the low-degree nonedges. By Section 3.1 each pair on the indicated event is literally required in round two, so
\[
\mathbb E[Q_2\mid G]\ge c\sum_{i\le j:C\ge4a}w_{ij}(C/n)^m\tag{5}
\]
for an absolute \(c>0\). This calculation does not assume the graph's structure or the actual arrangement is known to the algorithm.

The omitted terms of \(\Phi_s(m)\) sum to at most \(\binom n2(4a/n)^m\le8a^2=O(n)\): use \(4a/n\le1\), \(m\ge2\), and \(a=O(\sqrt n)\). Also \(nm=O(n+T)\). Combining with (5) and the total-connectivity lower bound,
\[
F(s)\le nm+\Phi_s(m)\le C_0\mathbb E[Q_1+Q_2\mid G]
\]
with a universal constant. This holds for every fixed graph/coin outcome. Averaging over the coins and taking the worst profile input proves the lower half of Theorem A.

### 3.3 Unknown order of multiplicities

For the unordered profile set \(B=\max_\pi F(s_\pi)\). The ordered lower bound gives \(\Omega(B)\). For each order a minimizing integer \(m_\pi\) satisfies \(nm_\pi\le B\) and \(\Phi_{s_\pi}(m_\pi)\le B\). Therefore the **same** sample count \(m^*=\lceil B/n\rceil\) works for every order: monotonicity of \(\Phi\) gives \(nm^*+\Phi_{s_\pi}(m^*)\le2B+n\le3B\). This proves the unordered claim, not just an oracle whose choice of sampling rate sees the hidden rank order.

## 4. Evaluating the frontier: arbitrary profiles and rare classes

Let \(\lambda=m/n\). For any ordered profile,
\[
\begin{split}
\Phi_s(m)
&\le\sum_i\frac{s_i^2}{2}e^{-\lambda s_i}
 +\sum_i\sum_{j>i}s_i s_j e^{-\lambda S_{ij}}\\
&\le\sum_i s_i e^{-\lambda s_i}\left(\frac{s_i}{2}+\frac1\lambda\right)
\le C_1\min\{q/\lambda^2,n/\lambda\}.
\end{split}\tag{6}
\]
For the middle inequality, write \(U_j=\sum_{k=i+1}^j s_k\) and use \(s_j e^{-\lambda U_j}\le\int_{U_{j-1}}^{U_j} e^{-\lambda x}\,dx\), so the sum over \(j>i\) is at most \(1/\lambda\). The last inequality follows by bounding \(x e^{-x}(x/2+1)\) and \(e^{-x}(x/2+1)\) on \(x\ge0\).

Choosing \(m\) on the order of \(\min\{\sqrt n,(qn)^{1/3}\}\) gives the upper bound (1) uniformly over all multiplicity profiles, including unknown ordering. For \(q=1\), one pivot identifies the lone class, giving \(\Theta(n)\).

For \(2\le q\le\sqrt n\), put \(p=q-1\), take \(p\) classes of size \(s=\lfloor (n^2/p)^{1/3}/4\rfloor\), and one class of size \(n-ps\). For all sufficiently large \(n\), \(s\ge2\), \(ps\le n/4\), and \(p s^3=\Theta(n^2)\). The same-class terms alone give
\[
\Phi_s(m)\ge p\binom{s}{2}(1-s/n)^m .
\]
If \(m\ge n/s\) the term \(nm\) is already \(\Omega(n^2/s)\). Otherwise the displayed bound is \(\Omega(ps^2)=\Omega(n^2/s)\), using \((1-s/n)^{n/s}\ge e^{-2}\). Thus this actual profile costs \(\Omega(n^{4/3}q^{1/3})\) by the profile theorem.

For \(q\ge\sqrt n\), choose the balanced profile, sizes \(\lfloor n/q\rfloor\) or \(\lceil n/q\rceil\), in any order. Partition the consecutive classes greedily into blocks of mass at least \(\sqrt n\), each mass at most \(3\sqrt n\), with possibly one residual lower-mass block. The number of record pairs within completed blocks is \(\Omega(n\sqrt n)\). For all these pairs \(S_{ij}\le3\sqrt n\). If \(m\le\sqrt n\), then \((1-S_{ij}/n)^m\) is bounded below by an absolute positive constant for sufficiently large \(n\). If \(m>\sqrt n\), use \(nm\). The lower bound \(\Omega(n^{3/2})\) follows, completing (1).

For uniform multiplicities and \(2\le q\le\sqrt n\), write \(s=n/q\ge2\), \(z=n/q^2\ge1\). Same-class terms give
\[
nm+\Phi_s(m)\ge c_2 nq\left[\frac mq+z e^{-2m/q}\right].
\]
Its minimum is \(\Omega(nq\log(2+z))\): if \(m/q\ge\frac14\log(2+z)\) use the first term, otherwise use \(z/(2+z)^{1/2}\ge c\log(2+z)\). Conversely, with \(m=\lceil 2q\log(2+z)\rceil\), sum the geometric bound
\[
\Phi_s(m)\le q s^2\sum_{h\ge1}e^{-mh/q}
=qs^2\frac{e^{-m/q}}{1-e^{-m/q}}
=O(nq).
\]
The stated uniform exact asymptotics follow. The balanced proof above covers the large-\(q\) uniform regime as well.

## 5. All fixed round counts: uniform-multiplicity exponent

We give the new lower bound with a nested rank-block exposure argument. The classical distinct-key exponent is not new. It is the simultaneous dependence on the repeated-class count and rounds that is asserted.

### 5.1 Upper bound

Assume all \(q\) actual classes have the same size. In each of the first \(r-1\) rounds, for every current unresolved strict gap, draw \(m=\lceil 2C q^{1/(r-1)}\log(2n)\rceil\) pivots independently with replacement within that gap, compare them to the entire gap, remove discovered pivot classes, and split into new strict gaps. The algorithm can be tailored to \(q\) but remains correct on all inputs, since in the last round it compares every pair in each unresolved block. Its first \(r-1\) rounds use at most \((r-1)nm\) comparisons.

On the target profile, conditional on any gap of \(u\) classes, the sampled classes are uniform on the \(u\) classes. The probability of missing a specified consecutive \(h\) classes is \((1-h/u)^m\le e^{-mh/u}\). With conditional probability at least \(1-n^{1-C}\), every resulting unresolved gap has at most \(Cu\log(2n)/m\) classes: union over possible start positions for \(h=\lfloor Cu\log(2n)/m\rfloor+1\) whenever it is at most \(u\). This interpretation includes thresholds below 1, in which case every class is hit. Union over at most \(n(r-1)\) gaps, with \(C\) sufficiently large depending on fixed \(r\). On the resulting event, after \(r-1\) refinements the number of classes in any gap is at most \(q(C\log(2n)/m)^{r-1}<1\), so none survive. The expected last-round work on failure is \(O(1)\). This proves the second option in the upper bound of (2).

The other option is the classical \(O_r(n^{1+1/r})\) sample-sort upper bound, applicable without any multiplicity advice. For completeness use \(m=\Theta(n^{1/r})\) random pivots and recurse in the remaining \(r-1\) rounds on unresolved blocks. Analyze the pivot positions in an arbitrary total order refining the actual weak order; removing whole pivot classes can only shrink the strict gaps. For a fixed record the size of its remaining gap has tail at most \(2e^{-cmt/n}\) at threshold \(t\), since absence of pivots from a contiguous rank interval of size \(t/2\) on one side is necessary (use sampling without replacement or independent repeated draws). Its moment of order \(1/(r-1)\) is \(O_r((n/m)^{1/(r-1)})\). Summing this moment over records bounds the expected sum of the \((1+1/(r-1))\)-powers of block sizes. Induction proves the stated work bound with exactly the permitted rounds. Equality classes are known from ternary pivot comparisons and the final all-pairs gaps; no physical tie rearrangement is needed.

### 5.2 Nested class-aligned rank blocks

Fix \(r\) and use the same uniform random assignment of strict hidden slots as in Section 3. Let \(W\) be the expected total cost of an arbitrary always-correct \(r\)-round algorithm, over that input and its coins. Infinite \(W\) is trivial. Write \(d=\max(1,W/n)\), choose \(\delta=1/(8r)\), a sufficiently large integer \(K_r\ge64/\delta\), and \(B=\lceil K_r d\rceil\). Let \(M=B^{r-1}\).

If \(M>q\), then \(d\ge q^{1/(r-1)}/(K_r+1)\); connectivity (\(W\ge n-1\)) ensures \(W\ge nd/2\), so the desired lower follows. If \(M>n/8\), the same reasoning gives \(d=\Omega_r(n^{1/(r-1)})\), stronger than the claimed minimum. Otherwise partition the \(q\) consecutive class identities into \(M\) nonempty consecutive groups, with numbers of classes differing by at most one. These are final rank blocks; construct a nested hierarchy grouping \(B\) consecutive blocks at each higher level. Class sizes are equal, so every child rank block has mass at most \(2/B\) of its parent. In particular no equality class is ever cut.

For analysis only, maintain at each level an exposed bank: some record identities have their exact hidden strict slots revealed, and each other record has its current block revealed. The unrevealed slots are still assigned uniformly within each current block. The algorithm need not receive any of the extra analysis reveals. Fix its coins; each next batch is determined by the actual previous transcripts.

Before the comparisons of each of the first \(r-1\) rounds, discard (reveal the exact slots of) the unresolved records of any current block with fewer than \(\delta\) times its mass unresolved records. This discards at most \(\delta n\) vertices per round. For every other block let its unresolved count be \(b\) and its mass be \(A\), so \(b\ge\delta A\).

Reveal the next finer rank-block memberships of all still-unresolved records, after the actual round's comparison set is fixed. Mark every unresolved endpoint of a queried pair whose two records occupy the same finer block, and reveal the exact slots of all marked records. The remaining records are still unresolved. Conditional on the old exposes, any single comparison and unresolved endpoint has probability at most \(4/(\delta B)\) of being marked: for another endpoint already known in the same old block the chance is at most \((2A/B)/b\); for two unresolved endpoints in that block, condition on one slot and use \((2A/B)/(b-1)\) when \(b\ge2\). Different old blocks have probability zero. One comparison has at most two such endpoints.

The uniformity invariant is exact. Conditional on newly revealed memberships, the set of marked identities is a function only of memberships and the fixed comparison set. Revealing their exact strict slots preserves uniform bijections of all surviving identities onto remaining slots within each finer block. Any same-block comparison involving a previously unresolved endpoint has revealed that endpoint; all cross-block comparison outcomes are already fixed by the class-aligned block order. Thus the actual answers supply no extra restrictions on surviving within-block permutations.

By linearity and conditional probability, the expected total number marked in these rounds is at most \(8W/(\delta B)\le n/8\). The sparse-block discards cost at most \((r-1)\delta n\le n/8\). Consequently the final number \(U\) of unresolved records has \(\mathbb E U\ge3n/4\).

### 5.3 Final-round mandatory pairs

Any surviving record has **no previous comparison to any vertex in its final rank block**, whether that other vertex survived or was previously exposed. Such a comparison would already have been in the same smaller block in its round, marking the survivor. For any two surviving records in a final block, choose two distinct adjacent real key values within that block's interval, avoiding every other fixed value, and assign the two identities to them. Assign the other survivors values in their own block intervals, away from these two. Earlier comparisons involving survivors were all with other final blocks, so every earlier answer is preserved. Swapping the chosen adjacent values is indistinguishable by any last-round comparison set omitting the literal pair. This uses all-input correctness, not a promise of the given multiplicities; the free reveals were only for analysis.

Let \(U_i\) be the surviving count in final block \(i\). Necessarily
\[
Q_r\ge\sum_{i=1}^{M}\binom{U_i}{2}
\ge\frac{U^2}{2M}-\frac U2.
\]
With \(M\le n/8\) and \(\mathbb E U\ge3n/4\), this implies
\[
W\ge c_3 n^2/M\ge\Omega_r(n^2/d^{r-1}).
\]
Since \(W\le nd\), one has \(d=\Omega_r(n^{1/r})\). Together with the two preliminary cases this proves the lower bound in (2). All constants are allowed to depend on the fixed number of rounds, explicitly so; no uniform variable-round constant is asserted.

## 6. The sharp two-round universal price

Theorem A lets us use \(F(s)\) as the benchmark up to absolute constants. A universal algorithm does not know \(s\) or \(q\). We first prove the lower bound in (2a), and then a matching rate for a single oblivious pivot count. This is a different task from deciding whether a collision exists: the output is the entire weak order, the adaptivity budget is exactly two rounds, and the algorithm must be correct off profile.

### 6.1 Universal lower bound

Let \(D=\mathbb E Q_1/n\) denote the average first-round comparison budget of the algorithm; it is independent of the actual profile because no comparisons have been answered when round one is committed. The all-equal profile has \(F=n\). Thus a universal ratio \(R\) (against \(F\), equivalently up to constants against the true oracle) must satisfy \(R\ge D\), and by Theorem A it is at least an absolute positive constant.

If \(D\ge c\sqrt n\) for a sufficiently small fixed constant \(c>0\), this is already stronger than (2a). Otherwise choose a balanced multiplicity profile with \(q=\lceil C(D+1)\rceil\) classes, for a sufficiently large absolute \(C\), of sizes \(\lfloor n/q\rfloor\) or \(\lceil n/q\rceil\). Choose \(c\) small enough that \(q\le\sqrt n\) for large \(n\). With probability at least \(1/2\) over the algorithm's coins, \(T=Q_1\le2nD\). Conditional on this event and on its fixed first graph, we have \(a=O(D+1)\), \(m=12a+2=O(D+1)\) in the proof of (5). For every same-class term the complement is at least \(n/2\) (up to integer rounding) and hence exceeds \(4a\). Its survival factor is bounded below by an absolute positive constant, since \(s_i/n\le 2/q\) and \(m=O(q)\). Therefore the mandatory-pair lower bound (5) gives
\[
\mathbb E Q_2\ge\Omega\left(\sum_i\binom{s_i}{2}\right)
=\Omega(n^2/q)=\Omega(n^2/(D+1)).
\tag{11}
\]
The average over the random assignment implies the worst-input lower bound on this balanced profile.

For this profile, \(F(s)=O(nq\log(2+n/q^2))=O(n(D+1)\log(2n))\). The upper bound follows directly from (6) or from the geometric calculation at the end of Section 4 with the rounded-class estimates \(S_{ij}/n\ge(j-i+1)/(2q)\), \(w_{ij}\le(2n/q)^2\), and \(m'=\lceil4q\log(2+n/q^2)\rceil\). In particular it holds for every order of these multiplicities, so the unordered profile oracle also obeys it. Combining (11) gives
\[
R\ge\Omega\left(\frac{n}{(D+1)^2\log(2n)}\right).
\]
Since \(D\le R\) and \(R\) is bounded away from zero, \(D+1=O(R)\). Consequently \(R^3\ge\Omega(n/\log(2n))\). No distribution over input profiles depending on the algorithm's individual coin realization was used: the one balanced hard profile depends only on its expected first work.

### 6.2 Matching oblivious sample count

Run Section 2's two-round algorithm with the same count
\[
m=\left\lceil(n/\log(2n))^{1/3}\right\rceil
\]
on every profile. We prove \(nm+\Phi_s(m)\le O(m)F(s)\).

The first term is at most \(mF(s)\), since \(F(s)\ge n\). Write \(P=\Phi_s(m)\); if it is zero there is nothing to prove. Let \(k\) minimize the profile-tailored objective and set \(R_s=P/F(s)\). If \(R_s\le2m\) we are done, so assume \(R_s>2m\) and \(n\) sufficiently large. Then \(\Phi_s(k)\le F(s)<P\), hence \(k>m\). Also define
\[
u=Pm/n^2.
\]
By (6), \(u\le C_1\), and the assumption \(P>2mF(s)\ge2mn\) implies \(u>2m^2/n\).

For \(x\ge0\), let \(A(x)=\sum_{i\le j:S_{ij}/n\le x}w_{ij}\). In a hypothetical strict-slot arrangement of the multiset, every counted pair has strict-slot gap smaller than \(S_{ij}\le nx\). There are at most \(n^2x\) such unordered pairs, so
\[
A(x)\le n^2x.\tag{12}
\]
Partition normalized masses \(S_{ij}/n\) by the intervals \([j/m,(j+1)/m)\). Because \((1-z)^m\le e^{-mz}\le2^{-mz}\), for any positive integer \(L\) the tail of \(\Phi_s(m)\) above normalized mass \(L/m\) is at most
\[
\frac{n^2}{m}\sum_{j\ge L}(j+1)2^{-j}
=\frac{n^2}{m}2^{1-L}(L+2).
\tag{13}
\]
Choose \(L=O(1+\log_+(C_1/u))\) large enough for \(2^{1-L}(L+2)\le u/2\); for instance a suitably large absolute multiple of the displayed logarithm, rounded up, works. Then \(uL=O(1)\) and at least \(P/2\) comes from masses at most \(L/m\). Because \(u>2m^2/n\), we have \(L=O(\log n)\), which is at most \(m/2\) for sufficiently large \(n\).

On the retained terms, multiplying the original contribution by \((1-S_{ij}/n)^{k-m}\) gives the contribution to \(\Phi_s(k)\). Using \(1-S_{ij}/n\ge1-L/m\) and \(-\log(1-y)\le2y\) for \(0\le y\le1/2\), we get
\[
\Phi_s(k)\ge\frac P2(1-L/m)^{k-m}
\ge\frac P2 e^{-2kL/m}.
\]
Since \(\Phi_s(k)\le F(s)=P/R_s\), this forces \(k\ge(m/(2L))\log(R_s/2)\). The linear term of the profile oracle therefore gives
\[
R_s=\frac{P}{F(s)}\le\frac{P}{nk}
\le\frac{2uL n}{m^2\log(R_s/2)}
\le C_2\frac{n}{m^2\log(R_s/2)}.
\tag{14}
\]
But \(R_s>2m\) gives \(\log(R_s/2)\ge\log m=\Omega(\log n)\) for our chosen \(m\). The right-hand side of (14) is \(O(m)\). This proves the matching upper, uniformly over every ordered profile without knowing it. Taking the maximum over orders and using the unordered benchmark in Theorem A gives the same upper for unordered profiles. Fixed smaller \(n\) are covered by absolute constants.

## 7. Reproduction

Run `bash reproduce.sh` to check the pinned manifest and reproduce the finite evidence in evidence.json. The guards exercise exact hypergeometric pair probabilities and the literal mandatory-pair completion, exact sample-pivot second batches and all-input weak-order recovery, proxy minimization and both rare/balanced extremal profiles, plus actual nested class-aligned reveal transcripts with conditional slot-count checks and survivor swaps. The universal price guards additionally check exact interval-mass censuses, dyadic tail bounds, truncated-proxy transfer inequalities, and the oblivious/optimal ratio using exact integer arithmetic. Mathematical proof, rather than finite empirical evidence, establishes the asymptotic statements. No measured latency, memory, or GPU claim is made.


### Release verification

Conservative significance assessment: **8.5/10**. The principal advances are the sharp two-round multiplicity-profile formula, sharp worst-case complexity for a given number of distinct keys, and sharp universal price of unknown multiplicities. The fixed-round homogeneous theorem matches the polynomial exponents, not every logarithmic factor. This is an opaque-key comparison decision model, not an actual GPU sorting benchmark, record movement bound, payload stability result, or integer sorting algorithm.

Original source manifest SHA-256: `28817e5df29a7800cfac53920217eac45de36514f9039552455c8d14d85aedf4`. The source and its earlier sibling remain unchanged. The independent coordinator checked the proof and current primary comparators and obtained byte-identical verifier output. The verifier, evidence and reproduction script here are literal source bytes; bibliographic correction and this scope note are editorial only. On systems without GNU sha256sum, use `shasum -a 256 -c SHA256SUMS` followed by `python3 -B verify.py | cmp - evidence.json` with pipeline error checking. Finite exact controls support, but do not replace, the mathematical proof.
