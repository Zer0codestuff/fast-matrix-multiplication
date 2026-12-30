# Exact randomized competitive ratio 4/3 for online two-item bin packing

Research manuscript, 2026-12-29. Pure online combinatorial optimization. No hardware-performance or general unconstrained-bin-packing claim.

## 1. Statement and model

A finite sequence \(\sigma=(x_1,\ldots,x_n)\) of positive real sizes in \((0,1]\) arrives in arbitrary order. A unit-capacity bin may contain **at most two items**, with sum of sizes at most one. Every arrival is assigned irrevocably, before seeing the next item. There is no information about the length or future sizes, no buffer, no advice, no migration, no resource augmentation. A randomized algorithm may use private randomness. An oblivious adversary chooses the entire sequence without observing that randomness. Competitive ratio here is the asymptotic ratio, equivalently a bound of the form \(\mathbb E[\mathrm{ALG}(\sigma)]\le R\,\mathrm{OPT}(\sigma)+O(1)\), with a uniform additive constant.

**Theorem.** The optimal randomized asymptotic competitive ratio for this problem is exactly \(4/3\). A single initial biased binary choice, with probabilities \(2/3,1/3\), between two deterministic online policies suffices. For every fixed finite sequence,
\[
\mathbb E[\mathrm{ALG}(\sigma)]\le \frac43\,\mathrm{OPT}(\sigma)+\frac13.
\]
There are two distinct pairs of policies that achieve this bound. One is the pair of known directional policies ABF and CBF of Angelopoulos–Dürr–Kamali–Renault–Rosén (WADS 2015), for which we give a sharp new analysis. The second uses ordinary Best Fit and a bidirectional cross-only Best Fit; its proof uses an augmenting-path shortcut and arrival-time certificate. In either case both policies determine complete irrevocable packings; no virtual movement of already placed items is needed.

This separates randomization from determinism in the ordinary unknown-horizon model: the prior deterministic asymptotic lower bound is \(10/7>4/3\). The deterministic optimum itself is **not** resolved here. It also implies the two-parallel-solutions upper bound \(4/3\), or equivalently that one offline advice bit suffices for that asymptotic upper bound. No claim is made that \(4/3\) is the optimal one-bit-advice ratio.

This problem is equivalent to ordinary online bin packing restricted to item sizes strictly larger than \(1/3\). Indeed, mapping \(x\mapsto(x+2)/5\) sends every size to \((2/5,3/5]\), preserves exactly which pairs fit, and excludes triples. Conversely, inputs with every size \(>1/3\) have no feasible triple. This equivalence and the matching viewpoint are explicitly prior (Balogh et al., TCS 2026).

## 2. Optimal offline count and directional matching

Call items with size \(\le1/2\) small and the others large. Write \(s,\ell\) for the respective counts, including every large item even if it is too large to be paired. A cross edge joins a small and a large item with sum \(\le1\). Let \(m\) be the maximum cardinality of a cross matching in the entire sequence, ignoring time. Two smalls always fit, two larges never fit. In any feasible packing with \(u\) cross pairs, the number of bins is at least \(\ell+\lceil(s-u)/2\rceil\). A maximum cross matching may be completed by pairing the remaining smalls arbitrarily, so
\[
 O=\mathrm{OPT}=\ell+\left\lceil\frac{s-m}{2}\right\rceil. \tag{1}
\]
All counts refer to individual item identities, not merely distinct sizes.

Consider a collection of earlier-arriving eligible supplies of some one type. At each arrival of the other type, a demand may consume one unused earlier supply, if their sum is at most one. The rule "match to the largest compatible available supply, if one exists" attains the maximum cardinality among **all** matchings whose edges are directed from supply type arriving earlier to demand type arriving later.

Proof: fix an arbitrary maximum matching of that directed graph and process demands chronologically. Maintain a maximum matching agreeing with every prior greedy demand decision. At a demand of size \(d\), any earlier supply used by a previous demand is fixed and hence unavailable in both descriptions. If the greedy rule has no eligible supply, the maximum matching cannot use one for this demand. Otherwise, let \(g\) be its chosen supply. If the maximum matching agrees, do nothing. If it leaves the demand unmatched, either \(g\) is unmatched (contradicting maximal cardinality) or \(g\) was assigned to a later demand; move that edge to the current demand. If it uses a different supply \(f\), then \(f\le g\) in size. If \(g\) was unmatched, replace \(f\) with \(g\). If \(g\) was assigned to a later demand \(d'\), replace \((f,d),(g,d')\) by \((g,d),(f,d')\). The last edge is feasible because \(f+d'\le g+d'\le1\), and causal because \(f\) arrived before the current demand. Every transformation preserves cardinality and all previously fixed edges. Induction proves the claim. Equal-size ties are arbitrary but deterministic.

Define two policies:
* **F (forward)**: each new large item opens a singleton bin. A new small matches the largest compatible singleton large item whenever possible. Otherwise it pairs with a waiting singleton small if any, or opens a singleton small.
* **R (reverse)**: each new small opens a singleton bin. A new large matches the largest compatible singleton small item whenever possible; otherwise it opens a singleton large.

These are precisely the two directional rules ABF and CBF described in the WADS 2015 paper, with the explicit two-item-capacity constraint. Let their numbers of cross pairs be \(f,r\). The forward rule uses each earlier large supply according to the proved maximum causal matching rule; its additional small-small pairing never removes a large supply and never changes the availability of an incoming small demand. The reverse rule similarly maximizes the number of cross matches in the reverse chronological type direction.

Take any maximum cross matching of size \(m\) for the full input. Partition its edges by which endpoint arrives earlier. Each part is a feasible matching of the corresponding directional graph. Therefore
\[
 f+r\ge m. \tag{2}
\]
This direction partition is on an offline comparison matching; neither online policy reconstructs or sees that matching. The two policies are not required to use disjoint edges from one another.

F has at most one unmatched small at termination, and R never pairs smalls. Consequently
\[
 F=\ell+\left\lceil\frac{s-f}{2}\right\rceil,\qquad
 R=\ell+s-r. \tag{3}
\]

## 3. Stronger bidirectional complementarity

The following proof establishes the same inequality for a different pair of online policies, including ordinary Best Fit.

* **A**: on any arrival, match to the largest compatible singleton of the opposite type, if possible. If no such match exists and the new item is small, pair with a waiting singleton small if any. In all other cases open a new singleton bin. This is ordinary Best Fit under the two-item constraint: when the incoming item is small, a compatible large bin is always fuller than a singleton small bin.
* **B**: on any arrival, match to the largest compatible singleton of the opposite type, if possible; otherwise open a singleton. Never pair two smalls.

Let \(a,b\) denote their respective cross-pair counts. Use a single total tie order (e.g. compare size first and then item identity) on available singleton items.

### Lemma 3.1: \(a\ge f\)

Couple A and F on the same input without changing either's physical placements. At any time, the set of singleton large identities in A is a subset of that in F. On a large arrival, F opens a new singleton, while A either does the same or immediately pairs it with an earlier small. On a small arrival both rules prefer a compatible large singleton of largest size. If F chooses a large identity that is also available in A, then A chooses that same identity, since A's candidate set is a subset and the tie order is common. If the identity chosen by F is not available in A, the removal in F cannot violate inclusion; A may remove another large or none. When no compatible large exists in F, neither policy can remove one. Small-small packing has no effect on the large singleton sets. This proves inclusion by induction.

Every arrival of a large contributes exactly one large item. Each large is either a singleton or in one cross pair. Taking cardinalities at termination establishes \(a\ge f\).

### Lemma 3.2: \(f+b\ge m\)

Let \(M_B\) be B's cross matching, and \(M_*\) a maximum cross matching of size \(m\). The matching \(M_B\) is maximal: if two final unmatched opposite-type items fit, the earlier one was still available when the later one arrived, so the latter could not remain unmatched under B. In the symmetric difference \(M_B\triangle M_*\), alternating path and cycle components are vertex-disjoint. There are at least \(m-b\) paths having one more \(M_*\)-edge than \(M_B\)-edge: every cycle has equal counts, and each path's difference is \(0,+1,-1\). Such paths are augmenting for \(M_B\). Each starts at an unmatched large and ends at an unmatched small (possibly reversing the path). In the case \(m=b\) the claimed inequality is immediate.

Write one such path
\[
 L_0,S_1,L_1,S_2,\ldots,L_k,S_{k+1}
\]
where \(L_i\) are distinct large identities, \(S_i\) distinct small identities, edges \(L_{i-1}S_i\) for \(i=1,\ldots,k+1\) are nonmatching path edges, and \(S_iL_i\) for \(i=1,\ldots,k\) belong to \(M_B\).

If \(S_i\) has size at least that of \(S_{i+1}\) for some \(1\le i\le k\), then \(L_{i-1}S_{i+1}\) is feasible: the original \(L_{i-1}S_i\) is feasible and eligibility is monotone in the small size. Delete the two vertices \(S_i,L_i\) and use that shortcut edge. This edge is not an edge of \(M_B\) because the matching partner of \(L_{i-1}\), if it exists, lies strictly earlier on the path (an unmatched endpoint has no partner). The shorter path is still an augmenting alternating path. Repeating leaves strictly increasing small sizes. Deleting vertices cannot destroy disjointness between paths. The shortened path has \(k\ge1\): a path of a single feasible cross edge with both endpoints unmatched would contradict maximality of \(M_B\).

Now focus on the last three vertices \(S_k,L_k,S_{k+1}\). Abbreviate them \(p,h,q\). The edge \(ph\) belongs to \(M_B\); \(q\) is final unmatched; the edge \(hq\) is feasible; and the size of \(q\) strictly exceeds the size of \(p\).

**Arrival certificate:** \(q\) arrived after *both* \(p\) and \(h\).
If \(h\) arrived after \(p\), B matched the arriving \(h\) to \(p\). Had \(q\) already arrived, it would have been an available larger compatible small at that time, contrary to B's largest-compatible rule. If \(p\) arrived after \(h\), then \(h\) remained a singleton up to \(p\)'s arrival. If \(q\) arrived before \(h\), B would have matched \(h\) to some small immediately upon arrival. If \(q\) arrived after \(h\) but before \(p\), B would have matched the arriving \(q\) to some large, as \(h\) was still available; this contradicts its final unmatched status. These exhaust all orders since item identities have distinct arrival times.

Thus each shortened path gives a forward-causal edge \(hq\) (large before small). The surviving endpoints are disjoint between paths. We have constructed a feasible forward-causal matching containing at least \(m-b\) edges. By Section 2's maximum causal matching property, \(f\ge m-b\), proving the lemma.

Combining lemmas gives
\[
 a+b\ge f+b\ge m. \tag{4}
\]
A maintains at most one singleton small, while B never pairs two smalls. Therefore \(A=\ell+\lceil(s-a)/2\rceil\) and \(B=\ell+s-b\). Note that mere maximality would give only \(b\ge m/2\); the increasing-small shortcut and arrival certificate are what recover the deficit using a disjoint causal matching. Neither proof assumes the two policies' chosen physical edges have a large union.

## 4. Sharp expectation and the no-advice lower bound

In either (F,R), (F,B), or (A,B), write \(P=\ell+\lceil(s-u)/2\rceil\) for the small-pairing policy and \(Q=\ell+s-v\) for the non-small-pairing policy. We proved \(u+v\ge m\). Choose \(P\) with probability \(2/3\) and \(Q\) with probability \(1/3\), once before the input. This choice can be sampled exactly using an expected constant number of fair bits (rejection from four equally likely outcomes); it is not asserted to require one fair bit.

Let \(H=\ell-m\), the number of large singletons left by a maximum cross matching. Then
\[
\begin{aligned}
 \mathbb E[\mathrm{ALG}] &= (2P+Q)/3\\
 &\le \ell+2s/3-(u+v)/3+1/3\\
 &\le \ell+2s/3-m/3+1/3\\
 &=H+\tfrac23(s+m)+1/3\\
 &\le H+\tfrac43(O-H)+1/3\\
 &\le \tfrac43 O+1/3.
\end{aligned}
\]
The strengthened bound with coefficient one on \(H\) is useful when comparing to the prior one-bit-advice guarantee. The additive \(1/3\) allows the one possible unpaired small in \(P\). The claim is asymptotic, not an absolute ratio on every tiny instance. Each branch is deterministic and online, and its choices can be realized using ordered multisets of eligible singletons, with \(O(\log(n+1))\) comparisons per arrival and \(O(n)\) words. No performance experiment is implied.

**Lower bound:** this is the classical Yao two-batch prefix construction, stated here explicitly for arbitrary randomized algorithms against an oblivious adversary. Let \(n\) be a positive even integer. Consider two fixed inputs (unknown to the algorithm): \(\sigma_0\) consists of \(n\) items of size \(2/5\); \(\sigma_1\) is that exact prefix followed by \(n\) items of size \(3/5\). Both sequences use only sizes \(>1/3\). Let \(p\) be the expectation of the number of full two-small bins formed by the algorithm during their common prefix. This expectation is identical on the two inputs since the horizon is not announced. On \(\sigma_0\) at least \(n-p\) bins are used in expectation, whereas \(\mathrm{OPT}_0=n/2\). On \(\sigma_1\), every large requires its own bin, distinct from every full small-small bin, so the expectation is at least \(n+p\), while \(\mathrm{OPT}_1=n\). Thus the larger of the two expected-cost ratios is at least
\[
 \max(2-2p/n,\,1+p/n)\ \ge\ 4/3,
\]
because the two affine expressions meet at \(p/n=1/3\). The adversary does not condition the input on any realized random choice. For every algorithm and even \(n\) one of these two fixed sequences witnesses the inequality. Sending \(n\) to infinity rules out any smaller ratio, with any uniform additive constant. This proves sharpness.

The two policies also achieve equality in expectation on both sequences for even \(n\): the small-pairing policy pairs all smalls, while the other pairs none until large arrivals. No improvement in the initial mixture probability alone can avoid the lower bound. This statement concerns the unknown-length no-advice model.

Finally \(\min(P,Q)\le (2P+Q)/3\) on every sequence. This proves the claimed two-copy upper bound and one-bit-advice upper bound, not a lower bound for either of those models.

## 5. Strongest prior comparators, scope and novelty

Direct primary sources checked through 2026-12-29:
* Balogh, Békési, Dósa, Epstein, Levin, *More on online cardinality constrained bin packing with small cardinality bounds*, TCS 1068 (2026) 115774, [DOI](https://doi.org/10.1016/j.tcs.2026.115774), [publisher full text](https://www.sciencedirect.com/science/article/pii/S0304397526000332). Section 1 states the known \(k=2\) matching equivalence, deterministic upper \(1+1/\sqrt5\approx1.44721\) (Babel et al. 2004), and deterministic lower approximately \(1.42857\); its improved lower-bound constructions are for \(k\ge3\).
* Balogh et al., *Online bin packing with cardinality constraints resolved*, JCSS 2020, [DOI](https://doi.org/10.1016/j.jcss.2020.03.002), [author-accessible preliminary manuscript](https://publicatio.bibl.u-szeged.hu/28441/1/cardinality.pdf), Theorem 7 and §5.3: \(10/7\) lower for deterministic \(k=2\). This uses adaptive marking and is not a randomized lower bound against an oblivious adversary. The strict separation follows by comparing that prior theorem with the sharp randomized result here.
* Angelopoulos, Dürr, Kamali, Renault, Rosén, *Online Bin Packing with Advice of Small Size*, WADS 2015, [author PDF](https://www.irif.fr/~adiro/publ/ADKRR.pdf), §3.1, Theorem 2 and Corollary 1: the two directional policies ABF and CBF, with one advice bit and upper \((7+\sqrt{17})/8\) (rounded up to 1.3904), even charging coefficient one on unmatched large items. Their Lemma 5 is the already-known directional exchange technique, credited above. We do not present either policy or that elementary exchange as new. The sharp weighted guarantee and the bidirectional alternating-path certificate are the contributions under consideration. The later 2018 journal version [DOI](https://doi.org/10.1007/s00224-018-9862-5), HAL hal-02074062v1, was identified but its full text could not be inspected (publisher and HAL unavailable during this check); its accessible abstract concerns advice, not unrestricted randomized competitive analysis. Accordingly the advice comparison here is only to the explicitly inspected WADS theorem, not an assertion that the unavailable version has no better result.
* Epstein and Levin, *Semi-online models for cardinality constrained bin packing*, J. Scheduling 29 (2026) 51–66, [open publisher article](https://link.springer.com/article/10.1007/s10951-025-00854-z). Section 1/Table 1 gives the deterministic \(k=2\) bounds, §3 uses a reordering buffer (size one upper \(17/12\)), §4 Proposition 17 credits Yao's same two-batch prefix lower construction, and §5 explicitly raises improving the two-parallel-solutions model for \(k=2\). We credit the classical lower construction; the new theorem concerns the strictly online randomization upper matching it, with no buffer.
* Gehnen and Usdenski (2025), *Online Bin Packing with Item Size Estimates*, [arXiv:2505.09321v1](https://arxiv.org/html/2505.09321v1), §4 Algorithm 3 and Theorem 12 give \(4/3\) in the estimates setting; Algorithm 3 explicitly knows the number of announced items \(n\) before processing them. This is not the unknown-horizon no-advice adversarial-stream model.
* Albers, Khan, Ladewig, *Best Fit Bin Packing with Random Order Revisited*, Algorithmica 2021, [DOI](https://doi.org/10.1007/s00453-021-00844-5), studies a random permutation of input items, not private-randomness algorithms against arbitrary fixed order. Do not compare its random-order ratios as if they were adversarial-order randomized ratios.

Targeted arXiv, contemporary 2025–26 paper searches, public GitHub and general bibliographic searches for randomized/adversarial-order cap-two packing, exact \(4/3\), and one-bit/two-copy bounds did not reveal an equal-scope randomized result. This is a checked literature boundary, not a proof of historical priority. The unavailable advice-journal full text is disclosed above. The theorem is independent of every comparator, except the already-established deterministic lower used for the strict separation.

The contribution is limited to \(k=2\), equivalently the large-item-only ordinary BP restriction. It gives no new general ordinary bin packing ratio, no new \(k\ge3\) algorithm, no deterministic exact ratio, no random-order or known-length lower bound, no measured allocation/hardware/LLM improvement.

## 6. Reproduction

The included deterministic Python 3 verifier uses integer sizes with unit capacity represented by 10. It literally constructs four packings, verifies per-bin feasibility and item identities, computes a maximum offline cross matching, independently recomputes maximum unrestricted and time-directional cross matchings by exact subset recursion on short instances, extracts alternating paths and validates every actual shortcut and forward-causal edge, and tests weighted competitive counts. It enumerates all sequences of lengths 0–6 over six size values (including below-\(1/3\) sizes and equality at \(1/2\)), and 1,800 seeded sequences over all ten values at lengths 1–120. It also verifies the lower-bound ratio using exact Fractions on 151,600 cells and both physical equality families through 200 items in the common prefix. These finite checks complement, rather than replace, the all-real proof.

Run `bash replay.sh` (without the backslashes in the command). The script compares a fresh deterministic result to the recorded JSON.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The asymptotic randomized optimum is for the unknown-horizon cardinality-at-most-two model with an oblivious fixed input. No optimum deterministic ratio, unrestricted bin-packing claim, or strongest one-bit-advice assertion against the unavailable 2018 journal version is made. The exact bank includes 57,787 sequences, 231,148 actual packs, and 520,083 expectation guards.
