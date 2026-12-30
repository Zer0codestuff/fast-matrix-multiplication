# A polylogarithmic competitive algorithm for prophet online sorting

**Status:** local proof candidate, not an external release. Exact guards accompany the proof. The claim is about the abstract irrevocable placement problem with known input laws, not an implementation of a memory allocator, GPU kernel, actual hardware performance, or dynamic sorting with recourse.

## 1. The question and result

The input consists of independent real-valued random variables \(X_1,\ldots,X_n\), with arbitrary known probability laws \(D_1,\ldots,D_n\). The stream arrives in the fixed time order; the realization of \(X_t\) becomes known only at time \(t\). An algorithm must place it immediately and irrevocably into one of exactly \(n\) initially empty array positions. The objective is the total variation of the completed array, \(\sum_{j=1}^{n-1}|A_{j+1}-A_j|\). The offline optimum is the realized range \(\max_t X_t-\min_t X_t\), including zero on constant inputs. Full knowledge of the laws means that their interval probabilities and aggregate medians can be used; no computational or encoding cost for arbitrary laws is claimed.

**Theorem.** There is a deterministic prophet online sorting algorithm with
\[
\Pr\left[\operatorname{cost}(A)\le C(1+\log n)^4
(\max_t X_t-\min_t X_t)\right]\ge 1-n^{-4}
\]
for an absolute constant \(C\), for every independent sequence of known laws on the real line. The expected competitive ratio is also \(O((1+\log n)^4)\), with the ratio defined as 1 on zero-range instances. The ratio-of-expectations guarantee also holds whenever the expected range is finite. Exactly \(n\) positions are used, every placement is irrevocable, and the algorithm is legal for every realization. No bounded support, i.i.d. assumption, temporal symmetry, resource augmentation, or recourse is required.

This gives an affirmative answer to the explicit open polylogarithmic-competitiveness question in Hermansen, Platanos and Tolias, *Random-Order Online Metric TSP*, arXiv:2607.17289v2, December 8, 2026, Section 6, which asks the question already for Online Sorting. It does not settle the optimal logarithmic power or the general-metric prophet problem.

Primary prior-art gate, checked December 29, 2026:

* [Hermansen, Platanos, Tolias, arXiv:2607.17289v2, Section 6](https://arxiv.org/html/2607.17289v2#S6): the prophet model and explicit polynomial-logarithmic open question, despite their new logarithmic expected result in the random-order model.
* [Fan, Kang, arXiv:2610.15438](https://arxiv.org/abs/2610.15438), October 2026: optimal logarithmic high-probability bounds for random order and arbitrary unknown i.i.d. laws, not independent nonidentical laws in fixed order.
* [Hermansen, ESA 2026](https://doi.org/10.4230/LIPIcs.ESA.2026.142): optimal logarithmic expectation under identical uniform laws. The paper has bucket placement, reusing unfilled positions, and hierarchical overflow; those ideas are credited. Its temporal phase balance uses the common distribution.
* [Azar et al., arXiv:2611.20473](https://arxiv.org/abs/2611.20473), November 2026: polylogarithmic improvements with recourse, which is forbidden here.
* [Bercea et al., ESA 2026](https://doi.org/10.4230/LIPIcs.ESA.2026.78), and [Building on Learning-Augmented Online Sorting, arXiv:2610.39105](https://arxiv.org/abs/2610.39105): learning-augmented predictions and consistency/robustness, not exact advance knowledge of independent laws.

The current searches for prophet online sorting, known nonidentical independent distributions, and December 2026 updates returned no equal-scope affirmative result; the December 8 primary version still explicitly states it open. The new mechanism below is a confidence-compatible, append-only interval partition, not sample-based quantiles or a recourse scheme.

## 2. A value tree and one good event

The cases \(n\le1\) are trivial. Write \(L=1+\lceil\log_2 n\rceil\), and let \(k=\lceil 6\sqrt L\rceil\). Let the aggregate measure be \(D=\sum_{t=1}^nD_t\) of mass \(n\).

Build a deterministic ordered ternary tree of intervals. Its root is the entire line. A node of aggregate mass at most 1, or a singleton, is a leaf. Otherwise take a median \(m\) of the measure restricted to its interval, and split into the portions strictly below \(m\), the singleton \(\{m\}\), and strictly above \(m\); these are its ordered children. Empty portions can be omitted. Even zero-mass nonempty portions can be retained as leaves. Both nonsingleton continuing portions have mass at most half the parent mass. Hence the tree has depth \(H\le L\), at most \(O(n)\) nodes (at most \(2^d\) internal nodes at depth \(d\)), and every leaf either has mass at most 1 or is a singleton. This construction handles large atoms without any auxiliary random tie-breaking.

For a node \(v\), define
\[
s_v(t)=\#\{i\le t:X_i\in I_v\},\quad
R_v(t)=\#\{i>t:X_i\in I_v\},\quad
\mu_v(t)=\sum_{i>t}D_i(I_v),\quad
N_v=s_v(t)+R_v(t).
\]
The algorithm knows \(s_v(t)\) and the deterministic \(\mu_v(t)\). It does not know \(R_v(t)\) or \(N_v\). The latter are used only for analysis.

On the good event \(\mathcal E\), simultaneously for every node and all times \(0\le t\le n\),
\[
|\sqrt{R_v(t)}-\sqrt{\mu_v(t)}|\le k.\tag{1}
\]
A sum \(R\) of independent Bernoulli indicators with mean \(\mu\) obeys \(\Pr(|\sqrt R-\sqrt\mu|>k)\le2e^{-k^2/2}\). Indeed, for an upper deviation \(u=(\sqrt\mu+k)^2-\mu\), the usual upper Chernoff bound \(\exp[-u^2/(2(\mu+u))]\) is at most \(e^{-k^2/2}\), since \(u/\sqrt{\mu+u}\ge k\). For a lower deviation, if \(\sqrt\mu\le k\) the event is impossible; otherwise \(u=\mu-(\sqrt\mu-k)^2\ge k\sqrt\mu\), and the lower-tail Chernoff bound gives the same estimate. The number of node-time pairs is at most \(12n(n+1)\), and the specified \(k\) makes the union failure probability at most \(n^{-4}\) (with ample room, using \(L\ge\log_2(2n)\)). No identical-distribution or conditional temporal sampling assertion is used.

## 3. Confidence-compatible reservation counts

For \(c\ge0\), set
\[
g_c(r)=r-(\max(0,\sqrt r-c))^2
=\begin{cases}r&r\le c^2,\\ 2c\sqrt r-c^2&r>c^2.\end{cases}\tag{2}
\]
This is increasing, concave, nonnegative, vanishes at zero and is subadditive: \(\sum_i g_c(r_i)\ge g_c(\sum_i r_i)\). It is also increasing in \(c\).

For a nonroot node of depth \(d\), choose
\[
a_d= (4d+2)k+2d,
\qquad
F_v(t)=s_v(t)+\left\lfloor (\max(0,\sqrt{\mu_v(t)}-a_d))^2\right\rfloor .\tag{3}
\]
This is its proposed total number of positions, not a forecast of the actual total. On \(\mathcal E\),
\[
g_{a_d-k}(R_v(t))\le N_v-F_v(t)\le
g_{a_d+k+1}(R_v(t)),\qquad F_v(t)\le N_v.\tag{4}
\]
To see this, put \(r=R_v(t)\). By (1), the unrounded square in (3) lies between \((\sqrt r-a_d-k)_+^2\) and \((\sqrt r-a_d+k)_+^2\). Flooring preserves the upper and gives the lower \((\sqrt r-a_d-k-1)_+^2\), using \(\lfloor z^2\rfloor\ge(z-1)_+^2\) for \(z\ge0\). Subtraction from \(r\) proves (4). In particular, a previously accepted forecast \(F_v(u)\), \(u\le t\), has deficit at least \(g_{a_d-k}(R_v(t))\) by monotonicity of the actual remaining count.

The actual reserved total \(A_v\) will always be zero or a forecast accepted at some past time; root \(A_\mathrm{root}=n\). Consequently, on \(\mathcal E\), the reservations of the (at most three) children of any nonroot internal node \(v\) of depth \(d\), even from different times, satisfy
\[
N_v-\sum_{u\text{ child of }v}A_u
=\sum_{u}(N_u-A_u)
\ge\sum_u g_{a_{d+1}-k}(R_u(t))
\ge g_{a_{d+1}-k}(R_v(t)).\tag{5}
\]
An unreserved child has deficit \(N_u\ge R_u(t)\ge g_{a_{d+1}-k}(R_u(t))\), so zero reservations cause no exception. The inequality includes a child just proposing its current forecast.

Crucially,
\[
a_{d+1}-k=(a_d+k+1)+(2k+1)>a_d+k+1.\tag{6}
\]
Thus combining (4) and (5) gives \(\sum_uA_u\le F_v(t)\). The root needs no such forecast: \(\sum_uA_u\le\sum_uN_u=n\) on the good event. This compatibility is what permits arbitrarily heterogeneous time schedules: forecasts made at different times can safely coexist without transferring filled positions or overcommitting the total array.

## 4. Literal online placement using append-only virtual sequences

Each node has a virtual sequence of distinct physical array positions. The root has the entire sequence \(1,2,\ldots,n\) permanently. Every other node initially has an empty sequence. A child's sequence is built by appending positions transferred from its parent, never reordering earlier positions. A position in a node is either still available in that node or has been transferred to exactly one child; at a leaf it is either available or already filled by an actual arrival. Available positions in an internal node always form a suffix of its virtual sequence: new positions append to the end and transfers take the first available positions. This is purely a mathematical assignment of the original fixed positions.

On observing \(X_t\), determine its root-to-leaf path, and update the observed counts on that path. The current arrival is included in \(s_v(t)\); it is excluded from \(R_v(t)\).

* If the leaf has an available position, write the item there.
* Otherwise, ask to extend the leaf's sequence to \(F_v(t)\), which is at least \(s_v(t)\) and therefore strictly larger than its old length.
* If the increase requested by a child exceeds the available suffix in its parent, ask to extend that parent's sequence to its own current forecast \(F_v(t)\), unless the parent is the root. Continue toward the root as necessary.
* Check that each proposed increase is sufficient for its immediate request and that the root has enough available positions. If any check fails, permanently switch to the fallback of placing each current/future item into an arbitrary still-empty physical position. The requests can be checked before modifying any sequences.
* Otherwise execute successful transfers top down. A transfer takes the first \(b\) available virtual positions in the parent, in their current order, marks them transferred there, and appends exactly this sequence of \(b\) positions to the chosen child. Then fill the current arrival in an available leaf position.

Every transfer is a single contiguous interval of the parent's virtual indices (not necessarily a contiguous interval of actual array indices). The transferred sequence remains contiguous in the receiving child's virtual indices. No already-filled physical position ever moves or transfers. The procedure, including fallback, assigns exactly one unused position per arrival, and is legal on every realization. This rule does not require the future counts.

On \(\mathcal E\), fallback is never used. Indeed, the requested increase at a leaf is sufficient and safe by (4). At an internal node the requested new sum of child lengths is at most its current forecast by (4)–(6). At the root the child lengths never sum above \(n\). The resulting nonroot length is zero or an accepted forecast, so the hypotheses of (5) persist inductively. On the good event this holds for every time, including the last arrival.

## 5. Only polylogarithmically many extensions per node

We prove a deterministic bound on the number of positive extensions of any nonroot node on \(\mathcal E\). Fix its depth \(d\); put
\[
c=a_d+k+1,\qquad \Delta=2k+1,\qquad
\eta=\frac{\Delta}{4(c+\Delta)}.\tag{7}
\]
Let \(t_0\) be the time of its preceding extension, when its length was set to \(F_v(t_0)\); write \(r_0=R_v(t_0)\) and \(r=R_v(t)\) at the next extension. For internal nodes an extension is requested only if the new sum of child lengths would exceed the old length. Equations (4)–(6) then give
\[
g_{c+\Delta}(r)<N_v-A_v\le g_c(r_0).\tag{8}
\]
For a leaf an extension occurs only if \(s_v(t)>A_v\), so \(N_v-A_v>R_v(t)\ge g_{c+\Delta}(r)\); hence the identical strict inequality (8) holds. The first extension need not meet this condition.

If \(r_0\ge4(c+\Delta)^2\), (8) forces \(\sqrt r<(1-\eta)\sqrt{r_0}\). Otherwise, put \(x_0=\sqrt{r_0}\) and suppose \(\sqrt r\ge(1-\eta)x_0\). Both arguments are in the square-root part of (2). The difference
\[
g_{c+\Delta}(r)-g_c(r_0)
\ge 2\big[(c+\Delta)(1-\eta)-c\big]x_0-[(c+\Delta)^2-c^2]
=\tfrac32\Delta x_0-2c\Delta-\Delta^2>0,
\]
contradicting (8). This uses \(x_0\ge2(c+\Delta)\), and \(0<\eta<1/4\).

The number of extensions while the preceding actual remainder is at least \(4(c+\Delta)^2\) is therefore \(O((d+1)\log(2n))\), since \(\eta=\Omega(1/(d+1))\) and \(r_0\le n\). Once the remainder at a preceding extension is smaller than the threshold, the number of subsequent positive integral extensions is at most its remaining deficit, bounded by that remainder via (4). Every accepted length is at most \(N_v\). Counting the first extension, the possible threshold-crossing extension, and the small-remainder part, a valid bound is
\[
E_v\le 2+\left\lceil\frac{\log n}{-2\log(1-\eta)}\right\rceil+4(c+\Delta)^2
=O\big((d+1)\log(2n)+k^2(d+1)^2\big)
=O(L^3).\tag{9}
\]
The root has zero extensions after initialization. This reasoning does not use a fixed schedule of epochs, nor equal means for distinct children.

## 6. Every scalar threshold has few crossings

Consider the final values in each node's virtual index order. On \(\mathcal E\) every allocated physical position is eventually filled: there are exactly \(n\) actual arrivals and exactly \(n\) root positions. Thus in an internal node the transfer intervals to its children form a partition into contiguous intervals of the whole virtual sequence. Every such interval remains contiguous, with the same order, in the designated child's virtual sequence. The number of transfer intervals is at most \(\sum_{u\text{ child}}E_u=O(L^3)\), because each positive extension of a child corresponds to exactly one transfer from its parent.

Fix an arbitrary real threshold \(z\), and count crossings of the two sets of values \(\{x:x\le z\}\) and \(\{x:x>z\}\) between successive virtual positions. The ordered interval tree implies at most one child of any node can contain values on both sides of this threshold. All crossings within transfer intervals of other children are zero. Within transfer intervals of the possible mixed child, the total is at most the crossing count in that child's full virtual sequence, since the transfer intervals are disjoint contiguous pieces of it. Crossings between transfer intervals are at most their number minus one. Recurse only into the possible mixed child. The selected path has length at most \(H\le L\).

A singleton leaf contributes zero. Any other leaf has \(\mu_v(0)\le1\), and hence by (1) its entire actual length is \(N_v=R_v(0)\le(1+k)^2\). It can contribute at most \((1+k)^2\) crossings. Thus simultaneously for every real threshold \(z\), the completed physical array has
\[
C_A(z)=\#\{j: \min(A_j,A_{j+1})\le z<\max(A_j,A_{j+1})\}
=O(L^4).\tag{10}
\]
The bound does not require discretizing the threshold. In particular it holds for thresholds arbitrarily close to realized values and for arbitrary atoms.

The exact identity
\[
\sum_j|A_{j+1}-A_j|=\int_{\mathbb R} C_A(z)\,dz
\]
now gives cost at most \(O(L^4)\) times the realized range on \(\mathcal E\). This is a relative guarantee, including tiny or random ranges, not just an absolute bound on \([0,1]\). On every realization, even under fallback, cost is at most \((n-1)\) times the range. Taking expectations of the ratio and using \(\Pr(\mathcal E^c)\le n^{-4}\) proves the stated expected bound. No moments of the original real-valued laws are needed for that ratio.

The stronger ratio-of-expectations statement is not simply inferred from a rare failure event on potentially unbounded values. Conditional on the exact realizations of any two fixed variables, remove their at most two indicators from every remaining-count sum. Its independent remainder satisfies the same square-root Chernoff inequality. Restoring those indicators and their original unconditional means changes the square-root bound by at most \(2\sqrt2\). Our chosen \(k\) leaves \(k-2\sqrt2\ge4\sqrt L\) for \(n\ge2\), so the same node-time union bound gives conditional failure probability at most \(n^{-4}\), uniformly in those realizations (almost surely). The range is at most \(\sum_{i=2}^n|X_i-X_1|\). Therefore
\[
\mathbb E[\operatorname{range}(X)\mathbf1_{\mathcal E^c}]
\le n^{-4}\sum_{i=2}^n\mathbb E|X_i-X_1|
\le n^{-3}\mathbb E[\operatorname{range}(X)].
\]
With the universal \(n-1\) competitive bound on failure and the pathwise polylogarithmic bound on success, this implies \(\mathbb E[\operatorname{cost}(A)]\le O(L^4)\mathbb E[\operatorname{range}(X)]\) whenever the latter expectation is finite. Thus the proof covers both customary stochastic benchmark conventions.

## 7. Exact reproduction and limitations

Run `bash reproduce.sh` in this directory to reproduce the exact finite guards and compare the emitted JSON to evidence.json. The proof above establishes the general result; checks exercise the square-root forecast inequalities via rational arithmetic, the concavity/subadditivity comparison, the strict residual shrink guard, and full physical irrevocable assignments with integral/rational finite distribution tables and adversarial temporal heterogeneity. They are not timing tests or evidence of GPU speed.

The known-distribution model itself supplies interval probabilities and aggregate medians; no general oracle-cost claim is made for computing these from arbitrary probability laws. A finite rational support can be handled directly by exact arithmetic. The theorem solves the open existence question for polylogarithmic competitiveness; it does not claim optimal constants, optimal logarithmic power, a general metric result, or hardware acceleration. The lower bound \(\Omega(\log n)\) for the i.i.d. uniform subclass is known from Hu (SODA 2026), so the logarithmic-power gap remains.

## Independent reproduction and scope note

The original manifest was checked and an independent default Python replay reproduced the recorded evidence byte-for-byte, with 11,158 actual finite instances and 545,221 safe-forecast controls. These finite checks supplement the proof. The exact scope is independent known possibly nonidentical laws on the real line, deterministic irrevocable assignment to exactly n positions, and an O(log⁴ n) relative variation guarantee with high probability and in expectation. No unknown-laws, extra samples, general metric, routing, physical allocation, or computational-cost assertion for arbitrary distribution-law oracles is made.
