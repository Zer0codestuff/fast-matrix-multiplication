# Optimal sorting for every persistent independent comparison-error probability

**Candidate theorem and reproducible finite controls.** This is an abstract noisy-comparison model on an unknown total order of distinct opaque objects. No physical movement, hardware, learned-ranking, adversarial-corruption or performance measurement claims.

## 1. Statement and prior frontier

Fix any known constant \(p\in[0,1/2)\). Each unordered pair has an independent Bernoulli(\(p\)) error bit: a comparison returns the wrong orientation iff that bit is one, and repetitions return the same answer. The input order is arbitrary. There is a randomized algorithm using \(O_p(N\log(2N))\) worst-case work and noisy comparisons whose output has
\[
  \max_x|\operatorname{pos}(x)-\operatorname{rank}(x)|\le C_p\log(2N),
  \qquad
  \sum_x|\operatorname{pos}(x)-\operatorname{rank}(x)|^4\le C'_p N
\]
with probability at least \(1-O_p(N^{-2})\). Thus total absolute dislocation is \(O_p(N)\) on that event and in expectation. Probability is over comparison bits and independently randomized partitions. For fixed rational \(p\), all the new score calculations below use \(O_p(\log(2N))\)-bit words, with exact comparisons (integer cross multiplication, constant denominator). Equivalently a fixed known real \(p\) can be used in the ordinary real-arithmetic model; no uniform bit claim for an arbitrary real oracle parameter. Constants are not intended to be small or uniform as \(p\uparrow1/2\).

Direct primary comparator: B. Geissmann, S. Leucci, C.-H. Liu, P. Penna, *An Optimal Sorting Algorithm for Persistent Random Comparison Faults*, arXiv:2508.19785v1, https://arxiv.org/html/2508.19785v1, §1.1 Question 1 and paragraph after its asymptotic optimum explicitly leave all constant probabilities below \(1/2\) open for \(O(N\log N)\) time. Their Theorem 3.5 gives the optimum up to \(p<1/4\) for the homogeneous model. Their §4 NoisySearch already works for every fixed \(p<1/2\); their §5 BasketSort is the restricted-probability bottleneck. We use §4 as a black box, not as our contribution. Their §6 proves matching asymptotic max-dislocation and total-dislocation lower bounds and explains the comparison lower bound.

For general fixed \(p<1/2\), Braverman and Mossel, *Noisy sorting without resampling*, arXiv:0707.1051, https://arxiv.org/abs/0707.1051, achieve optimal accuracy by computing a maximum likelihood order in polynomial time with an exponent depending on the error probability. The 2025 paper states the resulting large polynomial-time comparator explicitly. The new mechanism below avoids maximum likelihood global ordering, BasketSort, repeated-query independence assumptions, and large polynomial work. It also avoids recursing on two halves and paying an additional log factor: all four banks in a growth stage are obtained from one old approximate order and the newly arriving objects. Current 2025–26 arXiv/GitHub searches found no equal-scope answer; related 2026 approximate minimum selection is not approximate full sorting. The proof concerns the homogeneous \(p\) model only, not unknown heterogeneous pair-specific error rates.

## 2. Three elementary deterministic and random tools

Ranks and positions are 1-based unless a **count** (number of smaller elements) is explicitly used. Sorting deterministic integer/rational scores is ordinary exact internal computation; only comparisons of opaque objects are noisy.

**Score sorting.** For any \(s\) distinct objects with true ranks \(1,\ldots,s\), let \(z_x\) be scalar estimates of their ranks. Sorting by these estimates (any ties) gives
\[
 \|\operatorname{pos}_{z}-\operatorname{rank}\|_q
 \le 2\|z-\operatorname{rank}\|_q
 \quad(1\le q\le\infty).
 \tag{1}
\]
The sorted pairing of two ordered scalar lists minimizes the sum of any convex increasing function of absolute difference (uncross an inverted pair); the minimum-max version follows from the same crossing inequality. The new position assignment therefore costs no more against the estimates than the true-rank assignment; apply the triangle inequality. Likewise, if the true labels are any increasing real sequence \(F(1),\ldots,F(s)\), sorting estimates of those labels gives \(\ell_q\) distance to \(F\) no greater than their original \(\ell_q\) error.

**Subsequence restriction.** If the dislocation vector \(\delta_i=|\pi(i)-i|\) of a permutation of true ranks has \(\max\delta_i\le d\), then any restriction to an arbitrary subset of objects, in the inherited order, has maximum dislocation at most \(4d\) and sum of fourth powers at most \(C\sum\delta_i^4\). To see the latter, let \(J_i\) be the number of inversions incident to the object of true rank \(i\). Restriction changes positions relative to ranks by at most \(J_i\). An inversion \(i,j\) has \(|i-j|<\delta_i+\delta_j\), so
\[
 J_i\le 4\delta_i+\sum_{j:\delta_j>0}\mathbf1_{\{|i-j|\le2\delta_j\}}.
 \tag{2}
\]
Also \(J_i\le4d\). Write \(C_i\) for the sum in (2). For any nonnegative sequence \(f\), extending by zero outside the finite rank list,
\[
 \sum_i C_i f_i\le 5\sum_j \delta_j\,\mathcal M f(j).
\]
Here \(\mathcal M\) is the centered discrete Hardy–Littlewood maximal average over integer intervals. The classical one-dimensional strong \(\ell_t\) bound for \(1<t<\infty\) follows from the interval-covering weak-(1,1) bound and distribution-function integration: decompose \(f=f\mathbf1_{\{f>\lambda/2\}}+f\mathbf1_{\{f\le\lambda/2\}}\), apply weak-(1,1) to the first part at level \(\lambda/2\), and integrate \(t\lambda^{t-1}\). The weak bound follows by greedy disjoint interval selection in decreasing length with their threefold dilations covering the union. Applying Hölder with \(4,4/3\), then this maximal bound at \(4/3\), proves \(\|C\|_4\le C\|\delta\|_4\), hence the assertion.

**Random gaps.** In a uniformly random balanced partition of \(m\) ordered ranks into four banks, a single bank \(G\) has size \(s\) between \(m/5\) and \(m/3\) for the large sizes used below. Let \(g_0,\ldots,g_s\) count all non-\(G\) objects between successive \(G\)-ranks, including both end gaps. Fix a sufficiently large numerical constant \(K\) and put
\[
 Z_j=\sup_{\ell\ge0}\left[\sum_{h:\,0\le h\le s,\ |h-j|\le\ell}g_h-K(2\ell+1)\right]_+ .
 \tag{3}
\]
The following events hold jointly for all four banks, with failure probability \(O(N^{-10})\), for large \(N\ge m\):
* \(\max_j(g_j+Z_j)=O(\log(2N))\);
* if \(m\ge(\log(2N))^{24}\), \(\sum_j(1+g_j+Z_j)^6=O(m)\).

Proof: the gap vector is a uniform weak composition of \(m-s\) into \(s+1\) places. It is the distribution of iid geometric random variables on the nonnegative integers with parameter \((s+1)/(m+1)\in[1/5,1/2]\) conditioned on that sum. The conditioning probability is at least \(c/\sqrt m\) by the binomial mass formula and Stirling's bounds. A fixed sufficiently small positive exponential-moment parameter yields, uniformly over these geometric laws, \(\Pr(Z_j>u)\le C e^{-cu}\) and \(\Pr(g_j>u)\le C e^{-cu}\): apply Chernoff to each interval radius and sum the decaying geometric series, choosing \(K\) large. A union bound also shows that no radius exceeding \(L=C_0\log(2N)\) contributes positive excess, except with \(O(N^{-12})\) probability after conditioning, by enlarging \(C_0\). For the second assertion before conditioning, truncate the radius to \(L\) and clip both gap and excess at \(L\); the sixth-power summands have bounded expectations from exponential tails, are bounded by \(O(L^6)\), and depend on at most \(2L+1\) neighboring iid gaps. On each residue class modulo \(2L+1\), Hoeffding bounds its sum by a constant times its size except with probability \(\exp(-\Omega(m/L^{13}))\). Each class has size \(\Theta(m/L)\) in the stated large regime. Union bound, conditioning, and removal of truncations on the first event give the claimed bound.

These are marginal partition events, not conditional on computed noisy ranks. We use them only deterministically afterwards. In particular if \(F(j)\) is the true global rank of the \(j\)-th reference object of \(G\), \(F(0)=0\), then
\[
 |F(j')-F(j)|\le K_0|j'-j|+Z_j
 \quad(j,j'\in[0,s]),
 \tag{4}
\]
where \(K_0=3K+1\) suffices (the intervening gaps are in the centered interval of radius \(|j'-j|\); for zero radius the bound is trivial). An object outside \(G\) whose true count in \(G\) is \(j\) has global rank within \(g_j\) of \(F(j)\). The same inequalities hold if \(F(j)\) instead counts a specified non-\(G\) bank before the \(j\)-th member of \(G\), with error at most \(g_j+1\) when counting its own 1-based rank. We apply (4) even at adaptively selected indices; it does not assert stochastic independence there.

## 3. An adaptive rank estimator on a fixed independent reference order

Let the reference permutation \(T=(t_1,\ldots,t_s)\) be independent of all comparison errors between it and a queried external object \(x\) (for concentration later, of the entire corresponding row bank). Write \(r\in[0,s]\) for the true count in \(T\), \(y_i=\mathbf1[t_i<x]\), and \(Y_i\) for its persistent noisy observation. Define
\[
 M_r=\sum_{i:\,y_i\ne \mathbf1[i\le r]} \max(1,|i-r|)^3 .
\]
This is an analysis quantity, never supplied. For each cut \(r\), the number of anomalies on either side is \(O((1+M_r)^{1/4})\): positive integer distances on a side are distinct except for the harmless duplicate distance one at the boundary, and sums of cubes grow quartically. If the true reference permutation has dislocations \(\delta_i\), then exactly
\[
 \sum_{r=0}^{s}M_r\le\sum_{i=1}^{s}\delta_i^4. \tag{5}
\]
Indeed, for position \(i\) with true rank \(i'\), the mismatching cuts are those between \(i\) and \(i'\), in number \(|i-i'|\), each contributing at most \(|i-i'|^3\).

We are supplied an integer \(D\ge \max\{\operatorname{disl}(T),\lceil2\log N\rceil,1\}\) with \(D=O_p(\log(2N))\). In the case \(N\ge2\), obtain a coarse count \(c\) with error at most \(A_pD\) except with probability \(O(N^{-12})\), using \(O_p(\log N)\) work and comparisons. This is precisely Geissmann et al. 2025 §4 NoisySearch: its two lazy noisy binary trees use outward pointers to unused proxies and work for every fixed \(p<1/2\); their final theorem gives probability \(1-2m^{-6}\) and error \(O_p(d)\). To use global confidence for a smaller bank, pad with virtual distinct ordered sentinels larger than all actual objects and the query to a length between \(N^2\) and a constant multiple of \(N^2\), of the form \(2cd\,2^h\) in their construction, choosing \(d=\max(D,\lceil\log(2N^2)\rceil)\). The log and width change by constants; the padded maximum displacement is unchanged, and sentinel comparisons are exact. Their §4 explicitly uses sentinel padding and lazy tree construction; indices and trees can be represented implicitly here. Adjust insertion-rank convention by one and clip the reported count to \([0,s]\). If \(s=O_p(D)\), simply query the whole reference and take the whole interval below, avoiding a tree. This also handles small sizes. This black box is the sole preceding noisy-search algorithm used.

Set \(a=\max(0,c-\lceil(A_p+2)D\rceil)\), \(b=\min(s,c+\lceil(A_p+2)D\rceil)\). On the good coarse event \(r\in[a,b]\) and every anomaly is in the index interval \((a,b]\), since outside a \(D\)-neighborhood of the true cut the stated maximum-dislocation premise certifies the true comparison sign. Query every \(Y_i\) in this interval. A comparison previously queried by the search gives its identical bit; the proof never treats it as fresh.

Put \(Z_i=(Y_i-p)/(1-2p)\). For every fixed interval conditional on the reference order, these random variables are independent, bounded by constants depending only on \(p\), and have mean \(y_i\). Use prefix sums to compute:
1. \(k_0\in[a,b]\) maximizing \(\sum_{i=a+1}^{k}(2Y_i-1)\) over \(k\in[a,b]\), ties arbitrary.
2. At every dyadic radius \(v=1,2,4,\ldots,V\), with \(V\) the first power of two not less than \(b-a+1\), put \(l_v=\max(a,k_0-v)\), \(u_v=\min(b,k_0+v)\) and
\[
 R_v=l_v+\sum_{i=l_v+1}^{u_v} Z_i.
\]
Let \(H(v)=\lceil\sqrt{v(2+\lfloor\log_2 v\rfloor)}\rceil\).
3. Choose the smallest dyadic \(v\le V\) with \(|R_v-R_{v'}|\le K_p H(v')\) for all dyadic \(v'\in[v,V]\). It exists (\(V\) always qualifies). Output the nearest integer to \(R_v\), clipped to \([a,b]\).

The computation uses only \(O_p(D+\log^2(2D))=O_p(\log(2N))\) work; a trivial scan tests all pairs of scales. Thresholds \(H\) can be precomputed for the \(O(\log N)\)-sized radius bound; for rational \(p\) there is no precision issue. The following two estimates hold, with a large enough fixed \(K_p\):

* On the good coarse event, \(|\hat r-r|\le C_p\sqrt{D\log(2N)}\) except on an event of probability \(O(N^{-12})\).
* For \(q=4,5\), with \(\bar e=\min(|\hat r-r|,C_pD)\) (cap chosen to cover all outputs on good coarse events),
\[
 \mathbb E[\bar e^q\mid T]\le C_p(1+M_r)^{3/4}. \tag{6}
\]

Here is the proof, important because the chosen intervals are adaptive. For the maximum bound, the largest scale covers \((a,b]\); on good coarse events its noiseless total count is exactly \(r\). Union-bound over *all* fixed intervals of length \(O_p(D)\) in the reference, at most \(O(N^2)\), with Hoeffding threshold \(C_p\sqrt{D\log(2N)}\). The selected estimator differs from this largest-scale estimator by at most \(K_pH(V)\). This proves the first assertion without any condition on the revealed row bits.

For the moment bound take any dyadic \(w\ge C_p(1+M_r^{2/7})\). On the good coarse event, compare the preliminary threshold score at \(k\) to that at \(r\). For \(k>r\) with distance at least four times the number of anomalies, the expected difference of the interval signed sum is at most \(-\tfrac12(1-2p)(k-r)\); the left case is symmetric. Each fixed such interval has probability \(\exp(-c_p|k-r|)\) of the wrong score ordering. Since the anomaly count is \(O((1+M_r)^{1/4})\), summing both tails proves that \(|k_0-r|\le w/4\) on the good coarse event except with probability \(C_p e^{-c_pw}\), for sufficiently large constant in the cutoff on \(w\).

When \(|k_0-r|\le w/4\), all window radii \(v\ge w\) contain \(r\). If a mismatching true bit is omitted, its distance from \(r\) is at least \(3v/4\) (clipping to a coarse endpoint cannot omit any additional anomaly). Thus the absolute **noiseless** count bias is bounded by \(C M_r/v^3\le C\sqrt v\). Window endpoints are within \(r\pm 2v\). For a fixed \(v\), sum Hoeffding probabilities over all \(O(v^2)\) possible such integer intervals, controlling their centered sums by \(C_p H(v)\) except with probability \(C_p v^{-A}\) for any desired fixed \(A\), by choice of constants. Sum over dyadic \(v\ge w\). This establishes simultaneously \(|R_v-r|\le C_pH(v)\) for every \(v\ge w\), and hence their mutual consistency for \(K_p\ge2C_p\). If \(w\le V\), the selected radius is at most \(w\) and comparison to \(R_w\) bounds output error by \(C_pH(w)\). If \(w>V\), the same assertion follows directly from consistency with \(R_V\) and Hoeffding for its full window: it has length at most \(V<w\), and its endpoints are within distance \(w\) of \(r\); union-bound over all such endpoints with threshold \(C_pH(w)\). Consequently on good coarse events
\[
 \Pr\{|\hat r-r|>C_p H(w),\ \text{good coarse}\mid T\}
 \le C_p w^{-A},\qquad w\ge C_p(1+M_r^{2/7}), \tag{7}
\]
for dyadic \(w\). Every probabilistic argument here was on fixed intervals before the algorithm chooses them. Summing dyadic tail (7) for \(A>10\) bounds the good-coarse contribution to the \(q\)-th moment by
\(C_p(1+M_r^{q/7})(1+\log(2+M_r))^{q/2}\).
For \(q\le5\) this is at most \(C_p(1+M_r)^{3/4}\). Bad coarse events contribute at most \(O_p(D^qN^{-12})\) to the capped moment. This proves (6).

**Bank estimate.** Suppose a candidate bank \(I\) and a reference bank \(G\) both have sizes \(\Theta(m)\), the reference permutation is independent of every error on pairs \(I\times G\), and its mean fourth-power dislocation is \(\Phi_G\). On the partition moment events in §2, condition on the full true partition and reference order. For an external object whose true count in \(G\) is \(j\), inequality (6) applies with the same \(M_j\). There are at most \(g_j\) candidate objects with that count. By (5) and Hölder with exponents \(4,4/3\),
\[
 \frac1{|I|}\sum_{x\in I}\mathbb E[\bar e_x^q\mid\text{partition and reference}]
 \le \frac{C_p}{|I|}\sum_j g_j(1+M_j)^{3/4}
 \le C_p(1+\Phi_G^{3/4}) .\tag{8}
\]
Rows for different \(x\in I\) in this particular bank are independent once those data are fixed. Use Hoeffding on the capped moments, each at most \(O_p(\log^q(2N))\), at additive mean tolerance one. For \(m\ge(\log(2N))^{24}\) the failure probability is \(\exp(-\Omega_p(m/\log^{10}(2N)))=O_p(N^{-12})\). On all good coarse events the cap never acts. Thus the actual mean error moments \(q=4,5\) obey (8), up to a constant, with the advertised probability. The maximum bound above holds for all sizes by union bound. Distinct directional banks may share edges; we do **not** condition one bank's result on another bank's queried errors. Each bound individually conditions only on its independent reference and true partition, and we intersect their success events afterwards.

## 4. A Lipschitz coordinate reconstruction from noisy global rank labels

For a balanced reference bank \(G\), suppose each object has an estimated global rank; let \(z_1\le\ldots\le z_s\) be those estimates sorted and clipped to \([0,m+1]\), and put \(z_0=0\). Let \(F(j)\) denote actual global ranks in increasing order with \(F(0)=0\). By the sorted-label part of (1), the \(\ell_q\) errors of \(z-F\) are no larger than the original label errors, for \(q\ge1\) and also \(q=\infty\). Form the explicit one-sided Lipschitz envelope in one scan:
\[
 \widehat F(0)=0,\qquad
 \widehat F(j)=\min(z_j,\widehat F(j-1)+2K_0).
 \tag{9}
\]
It is nondecreasing and \(2K_0\)-Lipschitz. We claim
\[
 \|\widehat F-F\|_5\le C(\|z-F\|_5+\|Z\|_5),
 \qquad
 \|\widehat F-F\|_\infty\le C(\|z-F\|_\infty+\|Z\|_\infty).
 \tag{10}
\]
Let \(F^*(j)=\min_{0\le i\le j}(F(i)+K_0(j-i))\). By (4), \(0\le F(j)-F^*(j)\le Z_j\); \(F^*\) is nondecreasing, \(K_0\)-Lipschitz, with \(F^*(0)=0\). Expand (9) as a minimum over \(i\le j\). Its positive error against \(F^*\) is bounded by \((z_j-F^*(j))_+\). A positive negative-error \(F^*(j)-\widehat F(j)\) has a minimizing \(i\le j\) with
\[
 F^*(j)-\widehat F(j)\le e_i-K_0(j-i),\quad e_i=(F^*(i)-z_i)_+ .
\]
Thus \(j-i<e_i/K_0\) and also \(e_i\le K_0 i\) (since \(z_i\ge0\)). On at least \(1+\lfloor e_i/(2K_0)\rfloor\) consecutive indices ending at \(i\), \(e_h\ge e_i/2\), by monotonicity of \(z\) and the \(K_0\)-Lipschitz bound on \(F^*\). These indices exist because \(e_i\le K_0 i\). Their distance to \(j\) is at most \(3e_i/(2K_0)+1\). Averaging over a centered interval around \(j\) of that radius proves \(e_i\le C\mathcal M(e)(j)\), also for \(e_i<2K_0\) (then only a constant radius is needed). By the maximal inequality of §2 at exponent 5, and triangle inequality with \(F-F^*\), this proves the first bound of (10). For the sup bound use the same inequalities directly with \(\max_i e_i\) instead of the maximal operator. Neither (9) nor its analysis assumes that computed label errors are independent of any later row errors.

## 5. The four-bank growth algorithm

Pick a uniformly random order of all \(N\) object identities, independent of all comparison errors. Choose successive prefix sizes so that each prefix consists of its preceding prefix \(A\) and a new set \(B\) whose sizes differ by at most one (obtain sizes backwards by halving, stopping at an initial size \(O(\log(2N))\)). Initially order that first prefix arbitrarily. At a growth from size \(a\) to size \(m\), let \(B\) be the added objects. Randomly divide \(A\) into balanced halves \(A_1,A_2\), and \(B\) into balanced halves \(B_1,B_2\), using fresh independent random partitions. Each of the four marginal reference banks is a uniform subset of the full current prefix of the required size, unconditionally; the gaps of §2 apply. Use the inherited old order for \(A_1,A_2\). All internal scores below use counts (0 through reference size), except when adding 1-based self positions.

1. Estimate each \(x\in B_i\)'s count in \(A_i\) by §3. Form \(B_i\)'s order by sorting these estimates **and these estimates only**. All edges used so far to form that new order are between \(B_i\) and \(A_i\); older computations use only old objects.
2. For every new object, estimate counts in the other old bank and the opposite new bank by §3 (reuse the estimate in its own old bank). Give \(x\in B_i\) a global rank label equal to the sum of its three cross-bank count estimates and its 1-based position in the newly constructed \(B_i\) order.
3. For each \(B_i\) use the sorted global rank labels from step 2 in (9). For \(x\in A_1\) estimate its count in the reference order \(B_2\) by §3, and give it the global label \(\widehat F_{B_2}(\hat r)\); for \(x\in A_2\) do the same against \(B_1\). **The reference orders in these queries are the step 1 orders, not orders obtained from step 2 global labels.** The coordinate envelope is used solely after computing the row estimate. 
4. Sort all \(m\) objects by the resulting global labels.

For every call bank just listed, the reference order is independent of **all** error variables on its candidate-reference pairs. For old references no new pair has previously influenced the reference order. \(B_1\)'s order uses only \(A_1\times B_1\), and \(B_2\)'s only \(A_2\times B_2\); therefore the opposite new bank or the opposite old bank can use it as an independent reference. Step 3 reuses edges used in step 2 but never asserts independence conditional on that earlier bank's results. The conditional bank lemma is proved for each reference order separately, before intersecting events. All partitions are independent of noise. This is the reason for the four-bank separation rather than an adaptively re-sorted single basket.

Write \(d_0=D_0\log(2N)\) with \(D_0\) a sufficiently large constant depending on \(p\), and let \(\Phi_A\) be the old mean fourth-power dislocation. Initially the maximum is at most \(d_0\) by choice of prefix size. Assume the old maximum is at most \(d_0\). By (2) both restricted old references have max at most \(4d_0\). Supply these deterministic upper bounds (raised to the logarithmic minimum) to §3; reference maxima need not be known exactly. New rank estimates against old references have maximum error \(e=O_p(\sqrt{d_0\log(2N)})\) except with very small failure probabilities. For step 1, if \(x\in B_i\) has count \(j\) in \(A_i\), its true rank in \(B_i\) differs from the number of \(B_i\) objects preceding the \(j\)-th member of \(A_i\) by at most \(g_j+1\). Map its estimated count through this true nondecreasing count function purely for the analysis; its output order is still a sorted-score order, by monotonicity. Using (4), the score error to the true \(B_i\) rank is at most \(K_0|\hat j-j|+Z_j+g_j+1\). Equation (1) therefore gives maximum dislocation \(O_p(e+\log(2N))\) for \(B_i\). For sufficiently large \(D_0\), this is at most \(d_0\). This justifies §3 in all remaining banks of the stage. Step 2's global rank labels have max error \(O_p(e+\log(2N))\) by the rank-count identity. Step 3 has maximum error at most \(2K_0|\hat r-r|+|\widehat F(r)-F(r)|+g_r\), bounded by the same order using (10). Final ordering satisfies, by (1),
\[
 d_{\mathrm{new}}\le C_p(\sqrt{d_0\log(2N)}+\log(2N))\le d_0
 \tag{11}
\]
on the joint event, choosing \(D_0\) after all constants. This inductive choice is not circular: the step 1 output bound has sublinear dependence on \(D_0\), so the supplied upper bound \(d_0\) for the new references is valid on the otherwise identical event. There are \(O(N)\) row calls over growth stages; gap and row failure probabilities at each step are \(O_p(N^{-10})\) or smaller with adjusted constants. Union bound yields (11) throughout with probability \(1-O_p(N^{-8})\). For small deterministic \(N\) constants can cover arbitrary orders.

Next work at a stage with \(m\ge(\log(2N))^{24}\) where the partition moment events and all capped row moment bounds of §3 hold as well. By (2) and the constant bank proportions, \(\Phi_{A_i}\le C\Phi_A\). The mean fifth-power errors in step 1 are \(O_p(1+\Phi_A^{3/4})\) by (8). Under the true count map used in the preceding paragraph, the fifth-power error remains bounded in mean by that quantity: its pointwise bound uses \(K_0|\hat j-j|+Z_j+g_j+1\), and \(\sum_{x\in B_i}(1+g_{j_x}+Z_{j_x})^5\le\sum_j(1+g_j+Z_j)^6=O(m)\). Applying (1) at \(q=5\), the two new reference orders have mean fifth-power dislocation \(O_p(1+\Phi_A^{3/4})\), so their fourth-power means satisfy the same upper bound. Each remaining bank in steps 2 and 3 satisfies (8) using either an old reference fourth-power mean or this new reference bound. In particular the mean fifth-power errors of all the step 2 global rank labels in each \(B_i\) are at most \(C_p(1+\Phi_A^{3/4})\). Step 1 position errors have the same fifth-power bound; sums of four errors cost only a fixed norm factor.

Equation (10) at \(q=5\) bounds the mean fifth-power error of the coordinate envelope in step 3 by \(C_p(1+\Phi_A^{3/4})\). Crucially, a candidate old object may map to a bad label adaptively, so use the slope bound and evaluate the envelope error at its **true** count \(r\), not at the estimate:
\[
 |\widehat F(\hat r)-\operatorname{rank}(x)|
 \le 2K_0|\hat r-r|+|\widehat F(r)-F(r)|+g_r .
\]
Summing across the old bank, and using Hölder rather than independence,
\[
 \sum_j g_j|\widehat F(j)-F(j)|^4
 \le(\sum_j g_j^5)^{1/5}(\sum_j|\widehat F(j)-F(j)|^5)^{4/5}.
\]
Remaining terms are controlled by (8) and the sixth-moment partition event. Thus all old labels have mean fourth-power error at most \(C_p(1+\Phi_A^{3/4})\) (the sharper exponent \(3/5\) from this envelope term is not needed). The same bound for the new labels follows from their fifth-power moment. The last score sort (1) proves
\[
 \Phi_{\rm new}\le C_p(1+\Phi_A^{3/4}). \tag{12}
\]
No average-error amplification across reused banks was assumed away. The subunit power in (12), originating in the local anomaly mass and Lepski bank, is what controls cumulative growth.

Start the moment induction at the first size at least \((\log(2N))^{24}\), using only (11) for earlier sizes. If the threshold is not reached for bounded \(N\), increase the fixed \(p\)-dependent constant in the theorem. At that first size the mean fourth power is at most \(d_0^4=O_p(\log^4(2N))\). The first threshold-crossing size is at most twice the threshold. For large \(N\) there are \(\Omega(\log N)\) further growth stages. Iterating (12), after \(O_p(\log\log\log(2N)+1)\) stages the mean is bounded by a fixed constant: for \(u\ge1\), \(\log(C_p(1+u^{3/4}))\le\log(2\max(C_p,1))+\tfrac34\log u\), and the geometric sum converges; use \(u=1+\Phi\) if necessary. Later stages preserve a larger fixed constant. Bank concentration statements are applied conditional on each independent reference and full partition, with the input bounds checked algebraically after events are intersected. For a random reference that does not happen to obey its stated maximum premise, no success there is asserted; the max induction and union bound restrict to premises actually satisfied. Total additional failure probability over large stages, including sixth-moment gap events, is \(O_p(N^{-8})\) after weakening the exponent if necessary. This proves the claimed fourth-power guarantee and total absolute bound by Hölder.

## 6. Work, reproducibility, and scope

Each growth uses a constant number of directional banks across disjoint identity sets, with a constant number of \(O_p(\log(2N))\)-time rank estimates per object. All comparisons within the finite windows, including repeat visits, count toward this bound even if cached. It uses a constant number of ordinary \(O(m\log(2m))\)-time scalar-score sorts, and linear-time scans/envelopes/partitions. A uniform random permutation and balanced partitions can be sampled by Fisher–Yates in \(O(N)\) unit random-integer word operations; as usual one may use unbiased bounded-integer draws (expected \(O(1)\) random words, or cap each rejection loop at \(O(\log N)\) trials and on any failure return an arbitrary output, with \(O(N^{-10})\) extra failure by union bound). The comparison/arithmetic work bound is deterministic; a capped source of random words likewise gives a worst-case bound. Since stage sizes double up to a one-element discrepancy, \(\sum m=O(N)\), hence total work is \(O_p(N\log(2N))\), not \(O(N\log^2N)\). Repeated computation of score prefix sums or dyadic consistency tests is within each rank-estimation work budget; nothing scans a full long reference per query. A fixed known real error probability is used solely in scalar arithmetic; fixed rational \(p\) gives the finite-word statement in §1. With small \(N\) or p-dependent constants causing the reference to be shorter than the window budget, a full reference scan is legitimate and costs \(O_p(\log(2N))\).

The attached deterministic exact verifier uses small finite references for which the whole-reference coarse branch is valid, exact rational scores and integer thresholds, literal persistent fault tapes, all-order/gap controls, floor/ceiling boundaries and the actual four-bank dependency diagram. It separately checks algebraic local inequalities, sorting and rank-map envelopes; the asymptotic probability conclusions are mathematical, not inferred from simulations. The previous NoisySearch theorem is a cited black box, not reimplemented or experimentally benchmarked. No wall-clock speedup, query constant advantage, real hardware, error model beyond independent persistent homogeneous faults, or exact order recovery is claimed. Fourth-power mean control is stronger than needed for the advertised total absolute dislocation.
